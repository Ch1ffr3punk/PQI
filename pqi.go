package main

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"encoding/binary"
	"encoding/pem"
	"errors"
	"fmt"
	"image"
	"image/color"
	"image/png"
	"io"
	"math"
	"net/url"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"sync"
	"sync/atomic"
	"time"
	"unsafe"

	"filippo.io/mlkem768"
	"fyne.io/fyne/v2"
	"fyne.io/fyne/v2/app"
	"fyne.io/fyne/v2/canvas"
	"fyne.io/fyne/v2/container"
	"fyne.io/fyne/v2/dialog"
	"fyne.io/fyne/v2/layout"
	"fyne.io/fyne/v2/theme"
	"fyne.io/fyne/v2/widget"
	"github.com/awnumar/memguard"
	"golang.org/x/crypto/argon2"
	"golang.org/x/sys/windows"
)

const paddingBlockSize = 4096

const (
	argon2Time    = 4
	argon2Memory  = 128 * 1024
	argon2Threads = 4
	argon2KeyLen  = 32
	saltLen       = 16
)

const minPassphraseLen = 15

const (
	maxDecryptAttempts = 5
	rateLimitDuration  = time.Minute
)

const (
	autoLockDuration      = 15 * time.Minute
	clipboardClearDelay   = 45 * time.Second
	autoLockCheckInterval = 5 * time.Second
)

const vaultFile = "vault.enc"
const portableMarker = ".PQI-portable"
const vaultMagic = "PQI v1\n"
const vaultHeaderLen = len(vaultMagic) + 4 + 8 + saltLen

const pngSizeAlign = 64

var (
	user32                         = windows.NewLazySystemDLL("user32.dll")
	kernel32                       = windows.NewLazySystemDLL("kernel32.dll")
	procOpenClipboard              = user32.NewProc("OpenClipboard")
	procCloseClipboard             = user32.NewProc("CloseClipboard")
	procEmptyClipboard             = user32.NewProc("EmptyClipboard")
	procSetClipboardData           = user32.NewProc("SetClipboardData")
	procGetClipboardData           = user32.NewProc("GetClipboardData")
	procIsClipboardFormatAvailable = user32.NewProc("IsClipboardFormatAvailable")
	procGlobalAlloc                = kernel32.NewProc("GlobalAlloc")
	procGlobalLock                 = kernel32.NewProc("GlobalLock")
	procGlobalUnlock               = kernel32.NewProc("GlobalUnlock")
	procGlobalFree                 = kernel32.NewProc("GlobalFree")
)

const (
	cfDIB        = 8
	gmemMoveable = 0x0002
)

func setClipboardPNG(pngData []byte) error {
	img, err := png.Decode(bytes.NewReader(pngData))
	if err != nil {
		return err
	}
	return setClipboardImage(img)
}

func setClipboardImage(img image.Image) error {
	dib, err := imageToDIB(img)
	if err != nil {
		return err
	}

	r, _, _ := procOpenClipboard.Call(0)
	if r == 0 {
		return errors.New("OpenClipboard failed")
	}
	defer procCloseClipboard.Call()

	r, _, _ = procEmptyClipboard.Call()
	if r == 0 {
		return errors.New("EmptyClipboard failed")
	}

	hMem, _, _ := procGlobalAlloc.Call(gmemMoveable, uintptr(len(dib)))
	if hMem == 0 {
		return errors.New("GlobalAlloc failed")
	}

	ptr, _, _ := procGlobalLock.Call(hMem)
	if ptr == 0 {
		procGlobalFree.Call(hMem)
		return errors.New("GlobalLock failed")
	}
	copy(unsafe.Slice((*byte)(unsafe.Pointer(ptr)), len(dib)), dib)
	procGlobalUnlock.Call(hMem)

	r, _, _ = procSetClipboardData.Call(cfDIB, hMem)
	if r == 0 {
		procGlobalFree.Call(hMem)
		return errors.New("SetClipboardData failed")
	}
	return nil
}

func getClipboardPNG() ([]byte, error) {
	r, _, _ := procOpenClipboard.Call(0)
	if r == 0 {
		return nil, errors.New("OpenClipboard failed")
	}
	defer procCloseClipboard.Call()

	avail, _, _ := procIsClipboardFormatAvailable.Call(cfDIB)
	if avail == 0 {
		return nil, errors.New("no DIB image on clipboard")
	}

	hMem, _, _ := procGetClipboardData.Call(cfDIB)
	if hMem == 0 {
		return nil, errors.New("GetClipboardData failed")
	}
	ptr, _, _ := procGlobalLock.Call(hMem)
	if ptr == 0 {
		return nil, errors.New("GlobalLock failed")
	}
	defer procGlobalUnlock.Call(hMem)

	hdr := unsafe.Slice((*byte)(unsafe.Pointer(ptr)), 40)
	biSize := uint32(hdr[0]) | uint32(hdr[1])<<8 | uint32(hdr[2])<<16 | uint32(hdr[3])<<24
	if biSize < 40 {
		return nil, errors.New("invalid DIB header")
	}

	biWidth := int(int32(uint32(hdr[4]) | uint32(hdr[5])<<8 | uint32(hdr[6])<<16 | uint32(hdr[7])<<24))
	biHeight := int(int32(uint32(hdr[8]) | uint32(hdr[9])<<8 | uint32(hdr[10])<<16 | uint32(hdr[11])<<24))
	biBitCount := int(uint16(hdr[14]) | uint16(hdr[15])<<8)

	if biBitCount != 32 && biBitCount != 24 {
		return nil, errors.New("unsupported DIB bit depth")
	}

	absHeight := biHeight
	if absHeight < 0 {
		absHeight = -absHeight
	}
	rowSize := ((biWidth*biBitCount + 31) / 32) * 4
	totalSize := int(biSize) + rowSize*absHeight

	dib := unsafe.Slice((*byte)(unsafe.Pointer(ptr)), totalSize)
	dibCopy := make([]byte, totalSize)
	copy(dibCopy, dib)

	img, err := dibToImage(dibCopy)
	if err != nil {
		return nil, err
	}

	var buf bytes.Buffer
	if err := png.Encode(&buf, img); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

func imageToDIB(img image.Image) ([]byte, error) {
	bounds := img.Bounds()
	w := bounds.Dx()
	h := bounds.Dy()
	if w == 0 || h == 0 {
		return nil, errors.New("empty image")
	}

	rowSize := w * 4
	pixelDataSize := rowSize * h
	dib := make([]byte, 40+pixelDataSize)

	putU32 := func(offset int, val uint32) {
		dib[offset] = byte(val)
		dib[offset+1] = byte(val >> 8)
		dib[offset+2] = byte(val >> 16)
		dib[offset+3] = byte(val >> 24)
	}
	putU32(0, 40)
	putU32(4, uint32(w))
	putU32(8, uint32(h))
	dib[12] = 1
	dib[14] = 32
	putU32(16, 0)
	putU32(20, uint32(pixelDataSize))

	for y := 0; y < h; y++ {
		srcY := bounds.Max.Y - 1 - y
		rowOffset := 40 + y*rowSize
		for x := 0; x < w; x++ {
			srcX := bounds.Min.X + x
			r, g, b, a := img.At(srcX, srcY).RGBA()
			dib[rowOffset+x*4] = byte(b >> 8)
			dib[rowOffset+x*4+1] = byte(g >> 8)
			dib[rowOffset+x*4+2] = byte(r >> 8)
			dib[rowOffset+x*4+3] = byte(a >> 8)
		}
	}
	return dib, nil
}

func dibToImage(dib []byte) (image.Image, error) {
	if len(dib) < 40 {
		return nil, errors.New("DIB too short")
	}
	biSize := uint32(dib[0]) | uint32(dib[1])<<8 | uint32(dib[2])<<16 | uint32(dib[3])<<24
	if biSize < 40 {
		return nil, errors.New("invalid DIB header size")
	}
	w := int(int32(uint32(dib[4]) | uint32(dib[5])<<8 | uint32(dib[6])<<16 | uint32(dib[7])<<24))
	h := int(int32(uint32(dib[8]) | uint32(dib[9])<<8 | uint32(dib[10])<<16 | uint32(dib[11])<<24))
	bitCount := int(uint16(dib[14]) | uint16(dib[15])<<8)
	compression := uint32(dib[16]) | uint32(dib[17])<<8 | uint32(dib[18])<<16 | uint32(dib[19])<<24

	if compression != 0 {
		return nil, errors.New("compressed DIB not supported")
	}
	topDown := false
	if h < 0 {
		topDown = true
		h = -h
	}
	if w <= 0 || h <= 0 {
		return nil, errors.New("invalid DIB dimensions")
	}

	rowSize := ((w*bitCount + 31) / 32) * 4
	img := image.NewRGBA(image.Rect(0, 0, w, h))

	for y := 0; y < h; y++ {
		dstY := y
		if !topDown {
			dstY = h - 1 - y
		}
		rowOffset := int(biSize) + y*rowSize
		if rowOffset+rowSize > len(dib) {
			return nil, errors.New("DIB truncated")
		}
		for x := 0; x < w; x++ {
			switch bitCount {
			case 32:
				b := dib[rowOffset+x*4]
				g := dib[rowOffset+x*4+1]
				r := dib[rowOffset+x*4+2]
				a := dib[rowOffset+x*4+3]
				if a == 0 {
					a = 255
				}
				img.SetRGBA(x, dstY, color.RGBA{r, g, b, a})
			case 24:
				b := dib[rowOffset+x*3]
				g := dib[rowOffset+x*3+1]
				r := dib[rowOffset+x*3+2]
				img.SetRGBA(x, dstY, color.RGBA{r, g, b, 255})
			}
		}
	}
	return img, nil
}

func encodeToPNG(data []byte) ([]byte, error) {
	fileSize := len(data)
	paddedSize := fileSize
	if rem := paddedSize % pngSizeAlign; rem != 0 {
		paddedSize += pngSizeAlign - rem
	}

	streamLen := 8 + paddedSize
	pixelCount := (streamLen + 2) / 3
	dimension := int(math.Ceil(math.Sqrt(float64(pixelCount))))
	if dimension < 1 {
		dimension = 1
	}
	if (dimension*dimension)*3 < streamLen {
		dimension++
	}

	img := image.NewRGBA(image.Rect(0, 0, dimension, dimension))

	sizeBuf := make([]byte, 8)
	binary.LittleEndian.PutUint64(sizeBuf, uint64(fileSize))

	stream := make([]byte, 0, dimension*dimension*3)
	stream = append(stream, sizeBuf...)
	stream = append(stream, data...)
	for len(stream) < dimension*dimension*3 {
		stream = append(stream, 0)
	}

	x, y := 0, 0
	for i := 0; i < len(stream); i += 3 {
		img.Set(x, y, color.RGBA{R: stream[i], G: stream[i+1], B: stream[i+2], A: 255})
		x++
		if x >= dimension {
			x = 0
			y++
		}
	}

	var buf bytes.Buffer
	if err := png.Encode(&buf, img); err != nil {
		return nil, err
	}
	return buf.Bytes(), nil
}

func decodeFromPNG(pngData []byte) ([]byte, error) {
	img, err := png.Decode(bytes.NewReader(pngData))
	if err != nil {
		return nil, err
	}
	return decodeFromImage(img)
}

func decodeFromImage(img image.Image) ([]byte, error) {
	bounds := img.Bounds()
	width, height := bounds.Max.X, bounds.Max.Y
	if width == 0 || height == 0 {
		return nil, errors.New("empty image")
	}

	stream := make([]byte, 0, width*height*3)
	for y := 0; y < height; y++ {
		for x := 0; x < width; x++ {
			r, g, b, _ := img.At(x, y).RGBA()
			stream = append(stream, byte(r), byte(g), byte(b))
		}
	}

	if len(stream) < 8 {
		return nil, errors.New("image too small for header")
	}

	fileSize := binary.LittleEndian.Uint64(stream[:8])
	if fileSize > 1<<30 {
		return nil, errors.New("decoded size too large")
	}

	if int(fileSize) > len(stream)-8 {
		return nil, errors.New("image does not contain enough data")
	}

	return stream[8 : 8+fileSize], nil
}

func securePadMessage(data []byte) []byte {
	paddingNeeded := paddingBlockSize - (len(data) % paddingBlockSize)
	if paddingNeeded == paddingBlockSize {
		return data
	}
	paddedData := make([]byte, len(data)+paddingNeeded)
	copy(paddedData, data)
	paddedData[len(data)] = 0x80
	return paddedData
}

func secureUnpadMessage(data []byte) ([]byte, error) {
	if len(data) == 0 {
		return nil, errors.New("cannot unpad empty data")
	}
	if len(data)%paddingBlockSize != 0 {
		return nil, errors.New("invalid block size for unpadding")
	}
	lastIndex := -1
	for i := len(data) - 1; i >= 0; i-- {
		if data[i] == 0x80 {
			lastIndex = i
			break
		}
		if data[i] != 0x00 {
			return nil, errors.New("invalid padding format: unexpected non-zero byte")
		}
	}
	if lastIndex == -1 {
		return nil, errors.New("no padding marker found")
	}
	return data[:lastIndex], nil
}

type entity struct {
	pub  []byte
	sec  []byte
	name string
}

func (e *entity) isIdentity() bool { return len(e.pub) > 0 && len(e.sec) > 0 }
func (e *entity) isPeer() bool     { return len(e.pub) > 0 && len(e.sec) == 0 }

var nameRegex = regexp.MustCompile(`^[a-zA-Z0-9-_]+$`)

type redTheme struct {
	base fyne.Theme
}

func (p *redTheme) Font(s fyne.TextStyle) fyne.Resource {
	return theme.DefaultTheme().Font(s)
}

func (p *redTheme) Color(name fyne.ThemeColorName, variant fyne.ThemeVariant) color.Color {
	switch name {
	case theme.ColorNamePrimary:
		return color.NRGBA{R: 237, G: 28, B: 40, A: 255}
	case theme.ColorNameForegroundOnPrimary:
		return color.White
	case theme.ColorNameHyperlink:
		return color.NRGBA{R: 237, G: 28, B: 40, A: 255}
	default:
		return p.base.Color(name, variant)
	}
}

func (p *redTheme) Icon(name fyne.ThemeIconName) fyne.Resource { return p.base.Icon(name) }
func (p *redTheme) Size(name fyne.ThemeSizeName) float32      { return p.base.Size(name) }

type ScrollableEntry struct {
	widget.BaseWidget
	internal *widget.Entry
}

func NewScrollableEntry() *ScrollableEntry {
	se := &ScrollableEntry{}
	se.internal = widget.NewMultiLineEntry()
	se.internal.Wrapping = fyne.TextWrapOff
	se.internal.TextStyle = fyne.TextStyle{Monospace: true}
	se.ExtendBaseWidget(se)
	return se
}

func (se *ScrollableEntry) SetText(text string)          { se.internal.SetText(text) }
func (se *ScrollableEntry) GetText() string              { return se.internal.Text }
func (se *ScrollableEntry) SetPlaceHolder(text string)   { se.internal.SetPlaceHolder(text) }
func (se *ScrollableEntry) SetOnChanged(fn func(string)) { se.internal.OnChanged = fn }
func (se *ScrollableEntry) Entry() *widget.Entry         { return se.internal }

func (se *ScrollableEntry) CreateRenderer() fyne.WidgetRenderer {
	return &scrollableEntryRenderer{se: se}
}

type scrollableEntryRenderer struct{ se *ScrollableEntry }

func (r *scrollableEntryRenderer) Layout(size fyne.Size) { r.se.internal.Resize(size) }
func (r *scrollableEntryRenderer) MinSize() fyne.Size    { return r.se.internal.MinSize() }
func (r *scrollableEntryRenderer) Refresh()              { r.se.internal.Refresh() }
func (r *scrollableEntryRenderer) Objects() []fyne.CanvasObject {
	return []fyne.CanvasObject{r.se.internal}
}
func (r *scrollableEntryRenderer) Destroy() {}

func vaultDir() string {
	if d := os.Getenv("PQIDIR"); d != "" {
		return d
	}
	if dir, ok := portableDir(); ok {
		return dir
	}
	root := fyne.CurrentApp().Storage().RootURI()
	if root == nil {
		home, _ := os.UserHomeDir()
		return filepath.Join(home, ".PQI")
	}
	return root.Path()
}

func portableDir() (string, bool) {
	exePath, err := os.Executable()
	if err != nil {
		return "", false
	}
	exeDir := filepath.Dir(exePath)
	marker := filepath.Join(exeDir, portableMarker)
	if _, err := os.Stat(marker); err == nil {
		return filepath.Join(exeDir, ".PQI"), true
	}
	return "", false
}

func setPortableMode() error {
	exePath, err := os.Executable()
	if err != nil {
		return err
	}
	marker := filepath.Join(filepath.Dir(exePath), portableMarker)
	return os.WriteFile(marker, []byte("portable"), 0600)
}

func vaultPath() string { return filepath.Join(vaultDir(), vaultFile) }

func vaultExists() bool {
	_, err := os.Stat(vaultPath())
	return err == nil
}

func aesGCMEncrypt(key, plaintext []byte) ([]byte, error) {
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	gcm, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}
	nonce := make([]byte, gcm.NonceSize())
	if _, err := io.ReadFull(rand.Reader, nonce); err != nil {
		return nil, err
	}
	return gcm.Seal(nonce, nonce, plaintext, nil), nil
}

func aesGCMDecrypt(key, ciphertext []byte) ([]byte, error) {
	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	gcm, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}
	if len(ciphertext) < gcm.NonceSize() {
		return nil, fmt.Errorf("ciphertext too short")
	}
	nonce, ct := ciphertext[:gcm.NonceSize()], ciphertext[gcm.NonceSize():]
	return gcm.Open(nil, nonce, ct, nil)
}

func deriveKey(passphrase, salt []byte) []byte {
	return argon2.IDKey(passphrase, salt, argon2Time, argon2Memory, argon2Threads, argon2KeyLen)
}

func packMap(entries map[string][]byte) []byte {
	names := make([]string, 0, len(entries))
	for n := range entries {
		names = append(names, n)
	}
	sort.Strings(names)
	var buf []byte
	for _, name := range names {
		content := entries[name]
		lenBuf := make([]byte, 4)
		binary.LittleEndian.PutUint32(lenBuf, uint32(len(name)))
		buf = append(buf, lenBuf...)
		buf = append(buf, []byte(name)...)
		binary.LittleEndian.PutUint32(lenBuf, uint32(len(content)))
		buf = append(buf, lenBuf...)
		buf = append(buf, content...)
	}
	return buf
}

func unpackMap(data []byte) (map[string][]byte, error) {
	result := make(map[string][]byte)
	offset := 0
	for offset < len(data) {
		if offset+4 > len(data) {
			return nil, errors.New("corrupted vault data")
		}
		nameLen := int(binary.LittleEndian.Uint32(data[offset:]))
		offset += 4
		if offset+nameLen > len(data) {
			return nil, errors.New("corrupted vault data")
		}
		name := string(data[offset : offset+nameLen])
		offset += nameLen
		if offset+4 > len(data) {
			return nil, errors.New("corrupted vault data")
		}
		contentLen := int(binary.LittleEndian.Uint32(data[offset:]))
		offset += 4
		if offset+contentLen > len(data) {
			return nil, errors.New("corrupted vault data")
		}
		content := data[offset : offset+contentLen]
		offset += contentLen
		result[name] = append([]byte(nil), content...)
	}
	return result, nil
}

func parseVaultBlob(data []byte) (attempts uint32, lastAttempt int64, salt []byte, encrypted []byte, err error) {
	if len(data) < vaultHeaderLen {
		return 0, 0, nil, nil, errors.New("vault blob too short")
	}
	if string(data[:len(vaultMagic)]) != vaultMagic {
		return 0, 0, nil, nil, errors.New("invalid vault format: missing version header")
	}
	offset := len(vaultMagic)
	attempts = binary.LittleEndian.Uint32(data[offset:])
	offset += 4
	lastAttempt = int64(binary.LittleEndian.Uint64(data[offset:]))
	offset += 8
	salt = make([]byte, saltLen)
	copy(salt, data[offset:offset+saltLen])
	offset += saltLen
	encrypted = make([]byte, len(data)-offset)
	copy(encrypted, data[offset:])
	return attempts, lastAttempt, salt, encrypted, nil
}

func buildVaultBlob(salt, encrypted []byte, attempts uint32, lastAttempt int64) []byte {
	buf := make([]byte, 0, vaultHeaderLen+len(encrypted))
	buf = append(buf, []byte(vaultMagic)...)
	a := make([]byte, 4)
	binary.LittleEndian.PutUint32(a, attempts)
	buf = append(buf, a...)
	la := make([]byte, 8)
	binary.LittleEndian.PutUint64(la, uint64(lastAttempt))
	buf = append(buf, la...)
	buf = append(buf, salt...)
	buf = append(buf, encrypted...)
	return buf
}

func encryptVault(entries map[string][]byte, passphrase *memguard.LockedBuffer) (salt, encrypted []byte, err error) {
	salt = make([]byte, saltLen)
	if _, err := rand.Read(salt); err != nil {
		return nil, nil, err
	}
	rawKey := deriveKey(passphrase.Bytes(), salt)
	keyBuf := memguard.NewBufferFromBytes(rawKey)
	defer keyBuf.Destroy()

	packed := packMap(entries)
	packedBuf := memguard.NewBufferFromBytes(packed)
	defer packedBuf.Destroy()

	encrypted, err = aesGCMEncrypt(keyBuf.Bytes(), packedBuf.Bytes())
	if err != nil {
		return nil, nil, err
	}
	return salt, encrypted, nil
}

func decryptVault(salt, encrypted []byte, passphrase *memguard.LockedBuffer) (map[string][]byte, error) {
	rawKey := deriveKey(passphrase.Bytes(), salt)
	keyBuf := memguard.NewBufferFromBytes(rawKey)
	defer keyBuf.Destroy()

	plaintext, err := aesGCMDecrypt(keyBuf.Bytes(), encrypted)
	if err != nil {
		return nil, errors.New("authentication failed: incorrect passphrase or corrupted vault")
	}
	plainBuf := memguard.NewBufferFromBytes(plaintext)
	defer plainBuf.Destroy()
	return unpackMap(plainBuf.Bytes())
}

func saveVault(entries map[string][]byte, passphrase *memguard.LockedBuffer, attempts uint32, lastAttempt int64) error {
	salt, encrypted, err := encryptVault(entries, passphrase)
	if err != nil {
		return err
	}
	blob := buildVaultBlob(salt, encrypted, attempts, lastAttempt)
	if err := os.MkdirAll(vaultDir(), 0700); err != nil {
		return err
	}
	return os.WriteFile(vaultPath(), blob, 0600)
}

func loadVault(passphrase *memguard.LockedBuffer) (map[string][]byte, uint32, int64, error) {
	data, err := os.ReadFile(vaultPath())
	if err != nil {
		return nil, 0, 0, err
	}
	attempts, lastAttempt, salt, encrypted, err := parseVaultBlob(data)
	if err != nil {
		return nil, 0, 0, err
	}
	entries, err := decryptVault(salt, encrypted, passphrase)
	if err != nil {
		return nil, 0, 0, err
	}
	return entries, attempts, lastAttempt, nil
}

func loadVaultLockout() (uint32, int64, error) {
	data, err := os.ReadFile(vaultPath())
	if err != nil {
		return 0, 0, err
	}
	attempts, lastAttempt, _, _, err := parseVaultBlob(data)
	if err != nil {
		return 0, 0, err
	}
	return attempts, lastAttempt, nil
}

type imageDisplay struct {
	widget.BaseWidget
	img image.Image
}

func newImageDisplay() *imageDisplay {
	d := &imageDisplay{}
	d.ExtendBaseWidget(d)
	return d
}

func (d *imageDisplay) SetImage(img image.Image) {
	d.img = img
	d.Refresh()
}

func (d *imageDisplay) CreateRenderer() fyne.WidgetRenderer {
	r := &imageDisplayRenderer{display: d}
	r.build()
	return r
}

type imageDisplayRenderer struct {
	display *imageDisplay
	canvas  *canvas.Image
}

func (r *imageDisplayRenderer) build() {
	if r.display.img != nil {
		r.canvas = canvas.NewImageFromImage(r.display.img)
		r.canvas.FillMode = canvas.ImageFillContain
		r.canvas.ScaleMode = canvas.ImageScaleSmooth
	}
}

func (r *imageDisplayRenderer) Layout(size fyne.Size) {
	if r.canvas != nil {
		r.canvas.Resize(size)
	}
}
func (r *imageDisplayRenderer) MinSize() fyne.Size { return fyne.NewSize(100, 100) }
func (r *imageDisplayRenderer) Refresh() {
	if r.display.img != nil {
		if r.canvas == nil {
			r.build()
		} else {
			r.canvas.Image = r.display.img
			r.canvas.Refresh()
		}
	}
}
func (r *imageDisplayRenderer) Objects() []fyne.CanvasObject {
	if r.canvas == nil {
		return nil
	}
	return []fyne.CanvasObject{r.canvas}
}
func (r *imageDisplayRenderer) Destroy() {}

type PQIApp struct {
	app             fyne.App
	window          fyne.Window
	textArea        *ScrollableEntry
	statusLabel     *widget.Label
	isDarkTheme     bool
	themeSwitch     *widget.Button
	infoBtn         *widget.Button
	clearBtn        *widget.Button
	deleteBtn       *widget.Button
	importBtn       *widget.Button
	exportBtn       *widget.Button
	mu              sync.Mutex
	decryptAttempts int
	lastAttempt     time.Time
	vaultMu         sync.RWMutex
	vaultEntries    map[string][]byte
	vaultPass       *memguard.LockedBuffer
	vaultUnlocked   bool
	lastActivity    atomic.Int64
	clipboardMu     sync.Mutex
	clipboardValue  string

	imageCanvas *imageDisplay
	imageStatus *widget.Label
	lastPNG     []byte
	imageMu     sync.Mutex
}

func (a *PQIApp) touchActivity() {
	a.lastActivity.Store(time.Now().UnixNano())
}

func (a *PQIApp) secureCopy(text string) {
	a.window.Clipboard().SetContent(text)
	a.clipboardMu.Lock()
	a.clipboardValue = text
	a.clipboardMu.Unlock()
	go func() {
		time.Sleep(clipboardClearDelay)
		a.clipboardMu.Lock()
		expected := a.clipboardValue
		a.clipboardMu.Unlock()
		if expected == "" {
			return
		}
		if a.window != nil && a.window.Clipboard() != nil {
			if a.window.Clipboard().Content() == expected {
				a.window.Clipboard().SetContent("")
			}
		}
		a.clipboardMu.Lock()
		if a.clipboardValue == expected {
			a.clipboardValue = ""
		}
		a.clipboardMu.Unlock()
	}()
}

func (a *PQIApp) saveVaultLockout() {
	data, err := os.ReadFile(vaultPath())
	if err != nil {
		return
	}
	_, _, salt, encrypted, err := parseVaultBlob(data)
	if err != nil {
		return
	}
	a.mu.Lock()
	attempts := uint32(a.decryptAttempts)
	lastAttempt := a.lastAttempt.Unix()
	a.mu.Unlock()
	blob := buildVaultBlob(salt, encrypted, attempts, lastAttempt)
	_ = os.WriteFile(vaultPath(), blob, 0600)
}

func (a *PQIApp) listIdentities() []string {
	a.vaultMu.RLock()
	defer a.vaultMu.RUnlock()
	var out []string
	for name, content := range a.vaultEntries {
		e := parseEntityFromPEM(name, content)
		if e != nil && e.isIdentity() {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

func (a *PQIApp) listPeers() []string {
	a.vaultMu.RLock()
	defer a.vaultMu.RUnlock()
	var out []string
	for name, content := range a.vaultEntries {
		e := parseEntityFromPEM(name, content)
		if e != nil && e.isPeer() {
			out = append(out, name)
		}
	}
	sort.Strings(out)
	return out
}

func (a *PQIApp) getEntity(name string) *entity {
	a.vaultMu.RLock()
	defer a.vaultMu.RUnlock()
	content, ok := a.vaultEntries[name]
	if !ok {
		return nil
	}
	return parseEntityFromPEM(name, content)
}

func (a *PQIApp) putEntity(name string, pemData []byte) {
	a.vaultMu.Lock()
	defer a.vaultMu.Unlock()
	a.vaultEntries[name] = append([]byte(nil), pemData...)
}

func (a *PQIApp) deleteEntity(name string) {
	a.vaultMu.Lock()
	defer a.vaultMu.Unlock()
	delete(a.vaultEntries, name)
}

func parseEntityFromPEM(name string, data []byte) *entity {
	e := &entity{name: name}
	rest := data
	for {
		block, remainder := pem.Decode(rest)
		if block == nil {
			break
		}
		switch block.Type {
		case "ML-KEM-768 PRIVATE KEY":
			e.sec = append([]byte(nil), block.Bytes...)
		case "ML-KEM-768 PUBLIC KEY":
			e.pub = append([]byte(nil), block.Bytes...)
		}
		rest = remainder
	}
	if len(e.pub) == 0 && len(e.sec) == 0 {
		return nil
	}
	return e
}

func (a *PQIApp) askPassphrase(title, okLabel string, callback func(*memguard.LockedBuffer)) {
	passEntry := widget.NewPasswordEntry()
	passEntry.Validator = func(s string) error {
		if len([]rune(s)) < minPassphraseLen {
			return fmt.Errorf("passphrase must be at least %d characters", minPassphraseLen)
		}
		return nil
	}
	items := []*widget.FormItem{widget.NewFormItem("Passphrase", passEntry)}
	dialog.ShowForm(title, okLabel, "Cancel", items, func(confirmed bool) {
		if !confirmed {
			return
		}
		if err := passEntry.Validate(); err != nil {
			dialog.ShowError(err, a.window)
			return
		}
		buf := memguard.NewBufferFromBytes([]byte(passEntry.Text))
		passEntry.SetText("")
		passEntry.Refresh()
		a.touchActivity()
		callback(buf)
	}, a.window)
}

func (a *PQIApp) askPassphraseConfirm(title string, callback func(*memguard.LockedBuffer)) {
	passEntry := widget.NewPasswordEntry()
	passEntry.Validator = func(s string) error {
		if len([]rune(s)) < minPassphraseLen {
			return fmt.Errorf("passphrase must be at least %d characters", minPassphraseLen)
		}
		return nil
	}
	confirmEntry := widget.NewPasswordEntry()
	items := []*widget.FormItem{
		widget.NewFormItem("Passphrase", passEntry),
		widget.NewFormItem("Confirm", confirmEntry),
	}
	dialog.ShowForm(title, "OK", "Cancel", items, func(confirmed bool) {
		if !confirmed {
			return
		}
		if err := passEntry.Validate(); err != nil {
			dialog.ShowError(err, a.window)
			return
		}
		if passEntry.Text != confirmEntry.Text {
			dialog.ShowError(errors.New("passphrases do not match"), a.window)
			return
		}
		buf := memguard.NewBufferFromBytes([]byte(passEntry.Text))
		passEntry.SetText("")
		confirmEntry.SetText("")
		a.touchActivity()
		callback(buf)
	}, a.window)
}

func (a *PQIApp) ensureVaultUnlocked(callback func()) {
	a.vaultMu.RLock()
	unlocked := a.vaultUnlocked
	a.vaultMu.RUnlock()
	if unlocked {
		a.touchActivity()
		callback()
		return
	}
	if !vaultExists() {
		a.askVaultLocation(func() {
			a.createNewVault(callback)
		})
		return
	}
	a.askPassphrase("Unlock Vault", "Unlock", func(pass *memguard.LockedBuffer) {
		a.mu.Lock()
		now := time.Now()
		if now.Sub(a.lastAttempt) > rateLimitDuration {
			a.decryptAttempts = 0
		}
		a.lastAttempt = now
		if a.decryptAttempts >= maxDecryptAttempts {
			a.mu.Unlock()
			pass.Destroy()
			dialog.ShowError(errors.New("rate limited: too many failed passphrase attempts"), a.window)
			return
		}
		a.mu.Unlock()

		entries, attempts, lastAttempt, err := loadVault(pass)
		if err != nil {
			pass.Destroy()
			a.mu.Lock()
			a.decryptAttempts++
			a.lastAttempt = time.Now()
			a.mu.Unlock()
			a.saveVaultLockout()
			dialog.ShowError(err, a.window)
			return
		}
		a.mu.Lock()
		a.decryptAttempts = int(attempts)
		a.lastAttempt = time.Unix(lastAttempt, 0)
		a.mu.Unlock()
		a.vaultMu.Lock()
		a.vaultEntries = entries
		a.vaultPass = pass
		a.vaultUnlocked = true
		a.vaultMu.Unlock()
		a.saveVaultLockout()
		a.touchActivity()
		a.statusLabel.SetText("Vault unlocked: " + vaultPath())
		callback()
	})
}

func (a *PQIApp) askVaultLocation(callback func()) {
	exePath, err := os.Executable()
	if err != nil {
		callback()
		return
	}
	exeDir := filepath.Dir(exePath)
	marker := filepath.Join(exeDir, portableMarker)
	if _, err := os.Stat(marker); err == nil {
		callback()
		return
	}
	if _, err := os.Stat(filepath.Join(exeDir, ".PQI", vaultFile)); err == nil {
		callback()
		return
	}
	dialog.ShowConfirm(
		"Vault Location",
		"Store the vault next to the executable (portable mode)?\n\n"+
			"Yes  → Portable (USB stick friendly)\n"+
			"No   → Standard user directory",
		func(portable bool) {
			if portable {
				if err := setPortableMode(); err != nil {
					dialog.ShowError(err, a.window)
				}
			}
			callback()
		},
		a.window,
	)
}

func (a *PQIApp) createNewVault(callback func()) {
	a.askPassphraseConfirm("Create Vault Passphrase", func(pass *memguard.LockedBuffer) {
		a.vaultMu.Lock()
		a.vaultEntries = map[string][]byte{}
		a.vaultPass = pass
		a.vaultUnlocked = true
		a.vaultMu.Unlock()

		a.mu.Lock()
		a.decryptAttempts = 0
		a.lastAttempt = time.Time{}
		a.mu.Unlock()

		if err := saveVault(map[string][]byte{}, pass, 0, 0); err != nil {
			dialog.ShowError(err, a.window)
			a.vaultMu.Lock()
			a.vaultUnlocked = false
			a.vaultMu.Unlock()
			return
		}
		a.touchActivity()
		a.statusLabel.SetText("New vault created: " + vaultPath())
		callback()
	})
}

func (a *PQIApp) persistVault() {
	a.vaultMu.RLock()
	pass := a.vaultPass
	entries := a.vaultEntries
	unlocked := a.vaultUnlocked
	a.vaultMu.RUnlock()
	if !unlocked || pass == nil {
		return
	}
	a.mu.Lock()
	attempts := uint32(a.decryptAttempts)
	lastAttempt := a.lastAttempt.Unix()
	a.mu.Unlock()
	snapshot := make(map[string][]byte, len(entries))
	for k, v := range entries {
		snapshot[k] = v
	}
	if err := saveVault(snapshot, pass, attempts, lastAttempt); err != nil {
		dialog.ShowError(err, a.window)
	}
}

func (a *PQIApp) lockVault() {
	a.vaultMu.Lock()
	if a.vaultPass != nil {
		a.vaultPass.Destroy()
		a.vaultPass = nil
	}
	for k := range a.vaultEntries {
		if content, ok := a.vaultEntries[k]; ok {
			for i := range content {
				content[i] = 0
			}
		}
		delete(a.vaultEntries, k)
	}
	a.vaultEntries = map[string][]byte{}
	a.vaultUnlocked = false
	a.vaultMu.Unlock()
	a.textArea.SetText("")
	a.window.Clipboard().SetContent("")
}

func (a *PQIApp) startAutoLock() {
	a.touchActivity()
	go func() {
		ticker := time.NewTicker(autoLockCheckInterval)
		defer ticker.Stop()
		for range ticker.C {
			a.vaultMu.RLock()
			unlocked := a.vaultUnlocked
			a.vaultMu.RUnlock()
			if !unlocked {
				continue
			}
			last := time.Unix(0, a.lastActivity.Load())
			if time.Since(last) >= autoLockDuration {
				fyne.Do(func() {
					a.lockVault()
					a.statusLabel.SetText("Vault locked (inactivity)")
					dialog.ShowInformation("",
						fmt.Sprintf("Vault locked after %s of inactivity", autoLockDuration),
						a.window)
				})
			}
		}
	}()
}

func (a *PQIApp) clearText() {
	a.touchActivity()
	a.textArea.SetText("")
	a.window.Clipboard().SetContent("")
	a.statusLabel.SetText("Text and clipboard cleared")
}

func (a *PQIApp) toggleTheme() {
	if a.isDarkTheme {
		a.app.Settings().SetTheme(&redTheme{base: theme.LightTheme()})
		a.isDarkTheme = false
		a.themeSwitch.SetText("🌙")
	} else {
		a.app.Settings().SetTheme(&redTheme{base: theme.DarkTheme()})
		a.isDarkTheme = true
		a.themeSwitch.SetText("☀️")
	}
}

func (a *PQIApp) showInfoPopup() {
	projURL, _ := url.Parse("https://github.com/Ch1ffr3punk/PQI")
	projectLink := widget.NewHyperlink("An Open Source project", projURL)
	okButton := widget.NewButton("OK", func() {
		if overlays := a.window.Canvas().Overlays(); overlays.Top() != nil {
			overlays.Remove(overlays.Top())
		}
	})
	okButton.Importance = widget.HighImportance
	content := container.NewVBox(
		widget.NewLabelWithStyle("Post Quantum Image v0.1.0", fyne.TextAlignCenter, fyne.TextStyle{Bold: true}),
		widget.NewSeparator(),
		container.NewHBox(layout.NewSpacer(), projectLink, layout.NewSpacer()),
		widget.NewLabelWithStyle("released under the Apache 2.0 license", fyne.TextAlignCenter, fyne.TextStyle{}),
		widget.NewLabelWithStyle("© 2026 Ch1ffr3punk", fyne.TextAlignCenter, fyne.TextStyle{}),
		container.NewHBox(layout.NewSpacer(), okButton, layout.NewSpacer()),
	)
	dialog.ShowCustomWithoutButtons("", content, a.window)
}

func (a *PQIApp) cmdInit() {
	a.ensureVaultUnlocked(func() {
		dialog.ShowEntryDialog("Enter identity name", "self", func(name string) {
			if name == "" {
				return
			}
			if !nameRegex.MatchString(name) {
				dialog.ShowError(fmt.Errorf("invalid name: %s", name), a.window)
				return
			}
			if a.getEntity(name) != nil {
				dialog.ShowError(fmt.Errorf("identity '%s' already exists", name), a.window)
				return
			}

			dk, err := mlkem768.GenerateKey()
			if err != nil {
				dialog.ShowError(fmt.Errorf("ML-KEM key generation failed: %w", err), a.window)
				return
			}

			var pemBuf strings.Builder
			for _, b := range []*pem.Block{
				{Type: "ML-KEM-768 PRIVATE KEY", Bytes: dk.Bytes()},
				{Type: "ML-KEM-768 PUBLIC KEY", Bytes: dk.EncapsulationKey()},
			} {
				if err := pem.Encode(&pemBuf, b); err != nil {
					dialog.ShowError(err, a.window)
					return
				}
			}
			a.putEntity(name, []byte(pemBuf.String()))
			a.persistVault()
			a.touchActivity()

			pubPEM := pem.EncodeToMemory(&pem.Block{
				Type:  "ML-KEM-768 PUBLIC KEY",
				Bytes: dk.EncapsulationKey(),
			})
			pemEntry := widget.NewMultiLineEntry()
			pemEntry.SetText(string(pubPEM))
			pemEntry.Wrapping = fyne.TextWrapOff
			pemEntry.TextStyle = fyne.TextStyle{Monospace: true}
			pemScroll := container.NewScroll(pemEntry)
			pemScroll.SetMinSize(fyne.NewSize(480, 140))
			copyBtn := widget.NewButton("Copy to Clipboard", func() {
				a.secureCopy(string(pubPEM))
				a.statusLabel.SetText(fmt.Sprintf("Public key copied (auto-clears in %s)", clipboardClearDelay))
			})
			copyBtn.Importance = widget.HighImportance
			okBtn := widget.NewButton("OK", func() {
				for _, o := range a.window.Canvas().Overlays().List() {
					a.window.Canvas().Overlays().Remove(o)
				}
			})
			dialogContent := container.NewVBox(
				widget.NewLabelWithStyle(
					fmt.Sprintf("Identity '%s' created successfully", name),
					fyne.TextAlignCenter,
					fyne.TextStyle{Bold: true},
				),
				widget.NewSeparator(),
				widget.NewLabelWithStyle("Share this public key with your peers:", fyne.TextAlignCenter, fyne.TextStyle{}),
				pemScroll,
				container.NewHBox(layout.NewSpacer(), copyBtn, layout.NewSpacer(), okBtn, layout.NewSpacer()),
			)
			popup := widget.NewModalPopUp(dialogContent, a.window.Canvas())
			popup.Resize(fyne.NewSize(540, 320))
			popup.Show()
			a.statusLabel.SetText(fmt.Sprintf("Identity '%s' created", name))
		}, a.window)
	})
}

func (a *PQIApp) cmdAdd() {
	a.ensureVaultUnlocked(func() {
		nameEntry := widget.NewEntry()
		nameEntry.SetPlaceHolder("peer name")
		pemEntry := widget.NewMultiLineEntry()
		pemEntry.SetPlaceHolder("-----BEGIN ML-KEM-768 PUBLIC KEY-----\n...\n-----END ML-KEM-768 PUBLIC KEY-----")
		pemEntry.Wrapping = fyne.TextWrapOff
		pemEntry.TextStyle = fyne.TextStyle{Monospace: true}
		pemScroll := container.NewScroll(pemEntry)
		pemScroll.SetMinSize(fyne.NewSize(480, 160))

		pasteBtn := widget.NewButton("Paste from Clipboard", func() {
			clip := a.window.Clipboard().Content()
			if clip == "" {
				dialog.ShowError(fmt.Errorf("clipboard is empty"), a.window)
				return
			}
			pemEntry.SetText(clip)
			a.touchActivity()
			a.statusLabel.SetText("Pasted from clipboard")
		})
		pasteBtn.Importance = widget.HighImportance
		items := []*widget.FormItem{
			{Text: "Name", Widget: nameEntry},
			{Text: "Paste Key", Widget: pasteBtn},
			{Text: "", Widget: pemScroll},
		}
		dialog.ShowForm("Add Peer", "Add", "Cancel", items, func(confirmed bool) {
			if !confirmed {
				return
			}
			name := strings.TrimSpace(nameEntry.Text)
			if name == "" || !nameRegex.MatchString(name) {
				dialog.ShowError(fmt.Errorf("invalid name"), a.window)
				return
			}
			block, _ := pem.Decode([]byte(pemEntry.Text))
			if block == nil {
				dialog.ShowError(fmt.Errorf("no PEM block found in input"), a.window)
				return
			}
			if block.Type != "ML-KEM-768 PUBLIC KEY" {
				dialog.ShowError(fmt.Errorf("unexpected PEM block type: %q", block.Type), a.window)
				return
			}
			if a.getEntity(name) != nil {
				dialog.ShowError(fmt.Errorf("'%s' already exists", name), a.window)
				return
			}
			var pemBuf strings.Builder
			if err := pem.Encode(&pemBuf, &pem.Block{Type: "ML-KEM-768 PUBLIC KEY", Bytes: block.Bytes}); err != nil {
				dialog.ShowError(err, a.window)
				return
			}
			a.putEntity(name, []byte(pemBuf.String()))
			a.persistVault()
			a.touchActivity()
			a.statusLabel.SetText(fmt.Sprintf("Peer '%s' added", name))
		}, a.window)
	})
}

func (a *PQIApp) cmdImportIdentity() {
	a.ensureVaultUnlocked(func() {
		pemEntry := widget.NewMultiLineEntry()
		pemEntry.SetPlaceHolder("Paste the complete identity PEM here\n(both PRIVATE KEY and PUBLIC KEY blocks)")
		pemEntry.Wrapping = fyne.TextWrapOff
		pemEntry.TextStyle = fyne.TextStyle{Monospace: true}
		pemScroll := container.NewScroll(pemEntry)
		pemScroll.SetMinSize(fyne.NewSize(480, 200))

		pasteBtn := widget.NewButton("Paste from Clipboard", func() {
			clip := a.window.Clipboard().Content()
			if clip == "" {
				dialog.ShowError(fmt.Errorf("clipboard is empty"), a.window)
				return
			}
			pemEntry.SetText(clip)
			a.touchActivity()
			a.statusLabel.SetText("Pasted from clipboard")
		})
		pasteBtn.Importance = widget.HighImportance
		items := []*widget.FormItem{
			{Text: "Paste", Widget: pasteBtn},
			{Text: "", Widget: pemScroll},
		}
		dialog.ShowForm("Import Identity", "Import", "Cancel", items, func(confirmed bool) {
			if !confirmed {
				return
			}
			var sec, pub []byte
			rest := []byte(pemEntry.Text)
			for {
				block, remainder := pem.Decode(rest)
				if block == nil {
					break
				}
				switch block.Type {
				case "ML-KEM-768 PRIVATE KEY":
					sec = append([]byte(nil), block.Bytes...)
				case "ML-KEM-768 PUBLIC KEY":
					pub = append([]byte(nil), block.Bytes...)
				}
				rest = remainder
			}
			if len(sec) == 0 || len(pub) == 0 {
				dialog.ShowError(fmt.Errorf("identity must contain both PRIVATE and PUBLIC key blocks"), a.window)
				return
			}
			dialog.ShowEntryDialog("Enter name for imported identity", "imported", func(name string) {
				if name == "" || !nameRegex.MatchString(name) {
					dialog.ShowError(fmt.Errorf("invalid name"), a.window)
					return
				}
				if a.getEntity(name) != nil {
					dialog.ShowError(fmt.Errorf("'%s' already exists", name), a.window)
					return
				}
				var pemBuf strings.Builder
				for _, b := range []*pem.Block{
					{Type: "ML-KEM-768 PRIVATE KEY", Bytes: sec},
					{Type: "ML-KEM-768 PUBLIC KEY", Bytes: pub},
				} {
					pem.Encode(&pemBuf, b)
				}
				a.putEntity(name, []byte(pemBuf.String()))
				a.persistVault()
				a.touchActivity()
				a.statusLabel.SetText(fmt.Sprintf("Identity '%s' imported", name))
			}, a.window)
		}, a.window)
	})
}

func (a *PQIApp) cmdExportIdentity() {
	a.ensureVaultUnlocked(func() {
		identities := a.listIdentities()
		if len(identities) == 0 {
			dialog.ShowError(fmt.Errorf("no identities to export"), a.window)
			return
		}
		identitySelect := widget.NewSelect(identities, func(selected string) {})
		identitySelect.SetSelected(identities[0])
		items := []*widget.FormItem{{Text: "Identity", Widget: identitySelect}}
		dialog.ShowForm("Export Identity", "Export", "Cancel", items, func(confirmed bool) {
			if !confirmed {
				return
			}
			selected := identitySelect.Selected
			if selected == "" {
				return
			}
			ent := a.getEntity(selected)
			if ent == nil || !ent.isIdentity() {
				dialog.ShowError(fmt.Errorf("invalid identity"), a.window)
				return
			}
			var pemBuf strings.Builder
			for _, b := range []*pem.Block{
				{Type: "ML-KEM-768 PRIVATE KEY", Bytes: ent.sec},
				{Type: "ML-KEM-768 PUBLIC KEY", Bytes: ent.pub},
			} {
				pem.Encode(&pemBuf, b)
			}
			pemText := pemBuf.String()

			pemEntry := widget.NewMultiLineEntry()
			pemEntry.SetText(pemText)
			pemEntry.Wrapping = fyne.TextWrapOff
			pemEntry.TextStyle = fyne.TextStyle{Monospace: true}
			pemScroll := container.NewScroll(pemEntry)
			pemScroll.SetMinSize(fyne.NewSize(400, 140))
			copyBtn := widget.NewButton("Copy to Clipboard", func() {
				a.secureCopy(pemText)
				a.statusLabel.SetText(fmt.Sprintf("Identity '%s' copied (auto-clears in %s)", selected, clipboardClearDelay))
			})
			copyBtn.Importance = widget.HighImportance
			okBtn := widget.NewButton("OK", func() {
				for _, o := range a.window.Canvas().Overlays().List() {
					a.window.Canvas().Overlays().Remove(o)
				}
			})
			content := container.NewVBox(
				widget.NewLabelWithStyle(fmt.Sprintf("Identity '%s' — export PEM", selected), fyne.TextAlignCenter, fyne.TextStyle{Bold: true}),
				widget.NewSeparator(),
				pemScroll,
				container.NewHBox(layout.NewSpacer(), copyBtn, okBtn, layout.NewSpacer()),
			)
			popup := widget.NewModalPopUp(content, a.window.Canvas())
			popup.Resize(fyne.NewSize(400, 140))
			popup.Show()
			a.touchActivity()
		}, a.window)
	})
}

func (a *PQIApp) cmdDelete() {
	a.ensureVaultUnlocked(func() {
		identities := a.listIdentities()
		peers := a.listPeers()
		all := append([]string{}, identities...)
		all = append(all, peers...)
		if len(all) == 0 {
			dialog.ShowInformation("", "No keys to delete", a.window)
			return
		}
		keySelect := widget.NewSelect(all, func(selected string) {})
		keySelect.SetSelected(all[0])
		items := []*widget.FormItem{{Text: "Key", Widget: keySelect}}
		dialog.ShowForm("Delete Key", "Delete", "Cancel", items, func(confirmed bool) {
			if !confirmed {
				return
			}
			selected := keySelect.Selected
			if selected == "" {
				return
			}
			dialog.ShowConfirm("Confirm Delete", fmt.Sprintf("Really delete '%s'?", selected), func(yes bool) {
				if !yes {
					return
				}
				a.deleteEntity(selected)
				a.persistVault()
				a.touchActivity()
				a.statusLabel.SetText(fmt.Sprintf("'%s' deleted", selected))
			}, a.window)
		}, a.window)
	})
}

func (a *PQIApp) cmdEncrypt() {
	a.ensureVaultUnlocked(func() {
		text := a.textArea.GetText()
		if strings.TrimSpace(text) == "" {
			dialog.ShowError(fmt.Errorf("no text to encrypt"), a.window)
			return
		}
		if len(a.listIdentities()) == 0 {
			dialog.ShowError(fmt.Errorf("no identities found. Create one with Init"), a.window)
			return
		}
		peers := a.listPeers()
		if len(peers) == 0 {
			dialog.ShowError(fmt.Errorf("no peers found. Add one with Add"), a.window)
			return
		}
		recipientSelect := widget.NewSelect(peers, func(selected string) {})
		recipientSelect.SetSelected(peers[0])
		items := []*widget.FormItem{{Text: "Recipient", Widget: recipientSelect}}
		dialog.ShowForm("Encrypt", "Encrypt", "Cancel", items, func(confirmed bool) {
			if !confirmed {
				return
			}
			to := recipientSelect.Selected
			recv := a.getEntity(to)
			if recv == nil || len(recv.pub) == 0 {
				dialog.ShowError(fmt.Errorf("invalid recipient public key"), a.window)
				return
			}

			padded := securePadMessage([]byte(text))
			msgBuf := memguard.NewBufferFromBytes(padded)
			defer msgBuf.Destroy()

			kemCT, sharedKey, err := mlkem768.Encapsulate(recv.pub)
			if err != nil {
				dialog.ShowError(fmt.Errorf("encapsulation failed: %w", err), a.window)
				return
			}

			aesCT, err := aesGCMEncrypt(sharedKey, msgBuf.Bytes())
			if err != nil {
				dialog.ShowError(fmt.Errorf("encryption failed: %w", err), a.window)
				return
			}

			ciphertext := make([]byte, 0, len(kemCT)+len(aesCT))
			ciphertext = append(ciphertext, kemCT...)
			ciphertext = append(ciphertext, aesCT...)

			pngData, err := encodeToPNG(ciphertext)
			if err != nil {
				dialog.ShowError(fmt.Errorf("PNG encoding failed: %w", err), a.window)
				return
			}

			a.imageMu.Lock()
			a.lastPNG = pngData
			a.imageMu.Unlock()

			img, err := png.Decode(bytes.NewReader(pngData))
			if err == nil && a.imageCanvas != nil {
				a.imageCanvas.SetImage(img)
				if a.imageStatus != nil {
					a.imageStatus.SetText(fmt.Sprintf("Encrypted: %d×%d PNG, %d bytes",
						img.Bounds().Dx(), img.Bounds().Dy(), len(pngData)))
				}
			}

			a.textArea.SetText(fmt.Sprintf("[Encrypted for '%s' — %d bytes PNG]", to, len(pngData)))
			a.touchActivity()
			a.statusLabel.SetText(fmt.Sprintf("Encrypted for '%s' → PNG", to))
		}, a.window)
	})
}

func (a *PQIApp) cmdDecrypt() {
	a.ensureVaultUnlocked(func() {
		a.imageMu.Lock()
		pngData := a.lastPNG
		a.imageMu.Unlock()
		if len(pngData) == 0 {
			dialog.ShowError(fmt.Errorf("no image available"), a.window)
			return
		}

		ciphertext, err := decodeFromPNG(pngData)
		if err != nil {
			dialog.ShowError(fmt.Errorf("PNG decode failed: %w", err), a.window)
			return
		}

		if len(ciphertext) < mlkem768.CiphertextSize {
			dialog.ShowError(fmt.Errorf("ciphertext too short: %d < %d", len(ciphertext), mlkem768.CiphertextSize), a.window)
			return
		}

		kemCT := ciphertext[:mlkem768.CiphertextSize]
		aesCT := ciphertext[mlkem768.CiphertextSize:]

		identities := a.listIdentities()
		if len(identities) == 0 {
			dialog.ShowError(fmt.Errorf("no identities found"), a.window)
			return
		}

		var paddedPlain []byte
		found := false

		for _, identityName := range identities {
			myIdentity := a.getEntity(identityName)
			if myIdentity == nil || len(myIdentity.sec) == 0 {
				continue
			}

			dk, err := mlkem768.NewKeyFromSeed(myIdentity.sec)
			if err != nil {
				continue
			}
			sharedKey, err := mlkem768.Decapsulate(dk, kemCT)
			if err != nil {
				continue
			}

			plaintext, err := aesGCMDecrypt(sharedKey, aesCT)
			if err != nil {
				continue
			}
			paddedPlain = plaintext
			found = true
			break
		}

		if !found {
			dialog.ShowError(errors.New("decryption failed: unknown key pair or corrupted message"), a.window)
			return
		}

		unpadded, err := secureUnpadMessage(paddedPlain)
		if err != nil {
			dialog.ShowError(fmt.Errorf("unpadding failed: %w", err), a.window)
			return
		}

		msgBuf := memguard.NewBufferFromBytes(unpadded)
		defer msgBuf.Destroy()

		a.textArea.SetText(string(msgBuf.Bytes()))
		a.touchActivity()
		a.statusLabel.SetText("Decryption successful")
	})
}

func (a *PQIApp) copyImageToClipboard() {
	a.imageMu.Lock()
	pngData := a.lastPNG
	a.imageMu.Unlock()
	if len(pngData) == 0 {
		dialog.ShowError(errors.New("no image available"), a.window)
		return
	}
	if err := setClipboardPNG(pngData); err != nil {
		a.fallbackClipboardWithFile(pngData, err)
		return
	}
	if a.imageStatus != nil {
		a.imageStatus.SetText("Image copied to clipboard (CF_DIB)")
	}
}

func (a *PQIApp) fallbackClipboardWithFile(pngData []byte, cause error) {
	tmp := filepath.Join(os.TempDir(), fmt.Sprintf("PQI_%d.png", time.Now().UnixNano()))
	if err := os.WriteFile(tmp, pngData, 0600); err != nil {
		dialog.ShowError(fmt.Errorf("clipboard fallback failed: %w (cause: %v)", err, cause), a.window)
		return
	}
	a.window.Clipboard().SetContent(tmp)
	if a.imageStatus != nil {
		a.imageStatus.SetText("Image saved to file; path in clipboard: " + tmp)
	}
}

func (a *PQIApp) pasteImageFromClipboard() {
	pngData, err := getClipboardPNG()
	if err == nil && len(pngData) > 0 {
		a.loadPNGIntoDisplay(pngData)
		return
	}
	clip := a.window.Clipboard().Content()
	if clip != "" {
		if data, err := os.ReadFile(clip); err == nil {
			a.loadPNGIntoDisplay(data)
			return
		}
	}
	if err != nil {
		dialog.ShowError(fmt.Errorf("reading clipboard image failed: %w", err), a.window)
	}
}

func (a *PQIApp) loadPNGIntoDisplay(pngData []byte) {
	img, err := png.Decode(bytes.NewReader(pngData))
	if err != nil {
		dialog.ShowError(fmt.Errorf("PNG decode failed: %w", err), a.window)
		return
	}
	a.imageMu.Lock()
	a.lastPNG = pngData
	a.imageMu.Unlock()
	if a.imageCanvas != nil {
		a.imageCanvas.SetImage(img)
	}
	if a.imageStatus != nil {
		a.imageStatus.SetText(fmt.Sprintf("Image loaded (%d×%d, %d bytes)",
			img.Bounds().Dx(), img.Bounds().Dy(), len(pngData)))
	}
}

func (a *PQIApp) saveImageToFile() {
	a.imageMu.Lock()
	pngData := a.lastPNG
	a.imageMu.Unlock()
	if len(pngData) == 0 {
		dialog.ShowError(errors.New("no image available"), a.window)
		return
	}
	dialog.ShowFileSave(func(writer fyne.URIWriteCloser, err error) {
		if err != nil || writer == nil {
			return
		}
		defer writer.Close()
		writer.Write(pngData)
		if a.imageStatus != nil {
			a.imageStatus.SetText("Image saved: " + writer.URI().Path())
		}
	}, a.window)
}

func (a *PQIApp) loadImageFromFile() {
	dialog.ShowFileOpen(func(reader fyne.URIReadCloser, err error) {
		if err != nil || reader == nil {
			return
		}
		defer reader.Close()
		data, err := io.ReadAll(reader)
		if err != nil {
			dialog.ShowError(err, a.window)
			return
		}
		a.loadPNGIntoDisplay(data)
	}, a.window)
}

func (a *PQIApp) setupUI() {
	a.textArea = NewScrollableEntry()
	a.textArea.SetPlaceHolder("Enter text or paste ciphertext here...")
	a.textArea.SetOnChanged(func(string) { a.touchActivity() })
	a.statusLabel = widget.NewLabel("Ready")
	statusBar := container.NewVBox(
		widget.NewSeparator(),
		container.NewHBox(a.statusLabel),
	)

	a.themeSwitch = widget.NewButton("☀️", a.toggleTheme)
	a.themeSwitch.Importance = widget.LowImportance
	a.infoBtn = widget.NewButtonWithIcon("", theme.InfoIcon(), a.showInfoPopup)
	a.infoBtn.Importance = widget.LowImportance
	a.clearBtn = widget.NewButtonWithIcon("", theme.ContentClearIcon(), a.clearText)
	a.clearBtn.Importance = widget.LowImportance
	a.deleteBtn = widget.NewButtonWithIcon("", theme.DeleteIcon(), a.cmdDelete)
	a.deleteBtn.Importance = widget.LowImportance
	a.importBtn = widget.NewButtonWithIcon("", theme.DownloadIcon(), a.cmdImportIdentity)
	a.importBtn.Importance = widget.LowImportance
	a.exportBtn = widget.NewButtonWithIcon("", theme.UploadIcon(), a.cmdExportIdentity)
	a.exportBtn.Importance = widget.LowImportance

	topBar := container.NewHBox(
		layout.NewSpacer(),
		a.infoBtn, a.importBtn, a.exportBtn, a.deleteBtn, a.clearBtn,
		layout.NewSpacer(),
		a.themeSwitch,
	)

	btnInit := widget.NewButton("Init", a.cmdInit)
	btnAdd := widget.NewButton("Add", a.cmdAdd)
	btnEncrypt := widget.NewButton("Encrypt", a.cmdEncrypt)
	btnDecrypt := widget.NewButton("Decrypt", a.cmdDecrypt)

	for _, btn := range []*widget.Button{btnInit, btnAdd, btnEncrypt, btnDecrypt} {
		btn.Importance = widget.HighImportance
	}

	row1 := container.New(layout.NewGridLayoutWithColumns(2), btnInit, btnAdd)
	row2 := container.New(layout.NewGridLayoutWithColumns(2), btnEncrypt, btnDecrypt)
	buttonContainer := container.NewVBox(row1, row2)

	scrollArea := container.NewScroll(a.textArea)
	scrollArea.SetMinSize(fyne.NewSize(300, 200))

	leftPanel := container.NewBorder(
		container.NewVBox(topBar, widget.NewSeparator(), buttonContainer),
		statusBar,
		nil, nil,
		scrollArea,
	)

	a.imageCanvas = newImageDisplay()
	a.imageStatus = widget.NewLabel("No image")

	copyImgBtn := widget.NewButton("Copy image", a.copyImageToClipboard)
	copyImgBtn.Importance = widget.HighImportance
	pasteImgBtn := widget.NewButton("Paste image", a.pasteImageFromClipboard)
	pasteImgBtn.Importance = widget.HighImportance
	saveImgBtn := widget.NewButton("Save", a.saveImageToFile)
	saveImgBtn.Importance = widget.HighImportance
	loadImgBtn := widget.NewButton("Load", a.loadImageFromFile)
	loadImgBtn.Importance = widget.HighImportance

	imgButtons := container.NewGridWithColumns(2,
		copyImgBtn, pasteImgBtn,
		saveImgBtn, loadImgBtn,
	)

	imgPanel := container.NewBorder(
		container.NewVBox(
			widget.NewLabelWithStyle("Encrypted image", fyne.TextAlignCenter, fyne.TextStyle{Bold: true}),
			widget.NewSeparator(),
			imgButtons,
			widget.NewSeparator(),
		),
		container.NewVBox(widget.NewSeparator(), a.imageStatus),
		nil, nil,
		container.NewScroll(a.imageCanvas),
	)

	split := container.NewHSplit(leftPanel, imgPanel)
	split.Offset = 0.5
	a.window.SetContent(split)
}

func main() {
	defer memguard.Purge()
	memguard.CatchInterrupt()
	myApp := app.NewWithID("oc2mx.net.pqi")
	myApp.Settings().SetTheme(&redTheme{base: theme.DarkTheme()})
	window := myApp.NewWindow("Post Quantum Image")
	window.Resize(fyne.NewSize(1200, 700))
	window.CenterOnScreen()

	appState := &PQIApp{
		app:          myApp,
		window:       window,
		isDarkTheme:  true,
		vaultEntries: map[string][]byte{},
	}
	appState.setupUI()
	appState.startAutoLock()

	go func() {
		time.Sleep(500 * time.Millisecond)
		if vaultExists() {
			if attempts, lastAttempt, err := loadVaultLockout(); err == nil {
				appState.decryptAttempts = int(attempts)
				appState.lastAttempt = time.Unix(lastAttempt, 0)
			}
			fyne.Do(func() {
				appState.ensureVaultUnlocked(func() {})
			})
		}
	}()

	window.SetCloseIntercept(func() {
		appState.persistVault()
		appState.lockVault()
		memguard.Purge()
		window.Close()
	})
	window.ShowAndRun()
}
