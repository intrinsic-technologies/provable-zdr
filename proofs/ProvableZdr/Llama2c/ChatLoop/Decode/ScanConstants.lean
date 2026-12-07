import ProvableZdr.Llama2c.Musl.Fmt.Scan.Table
import ProvableZdr.Mallocng.Launch

namespace ProvableZdr.Llama2c.ChatLoop.Decode.Scan
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio.Formats Musl.Fmt.Scan

abbrev tableBase : BitVec 64 := 0x4148a4
abbrev digits : BitVec 64 := 0x414980

private theorem digitImage : ∀ i : Fin 257, Mallocng.romByte (0x414980+i.val)=scanTable[i.val]! := by decide +kernel
private theorem formatImage : ∀ i : Fin 11, Mallocng.romByte (0x413077+i.val)=(scanFormat++[0]).getD i.val 0 := by decide +kernel

/-- The loader installs the scanf literal, the 257 digit bytes and both jump-table words. -/
theorem constantsOfImage {m : KernelData} (image : Mallocng.RodataAtLaunch m) :
    CString m 0x413077 scanFormat ∧ TableAt m := by
  have data {a : BitVec 64} {n i : Nat} (ptr : a.toNat=n) (off : i<512) (lo : 0x413000≤n) (hi : n+512≤0x415de8) :
      memLoad m (a+BitVec.ofNat 64 i) 8=(Mallocng.romByte (n+i)).toBitVec := by
    have eq := toNat_add_ofNat (n:=512) (a:=a) (by rw [ptr]; change n+512≤2^47; omega) off
    rw [ptr] at eq
    have byte := image.byte (a+BitVec.ofNat 64 i) (by omega) (by omega)
    rw [eq] at byte
    simpa [memLoad] using congrArg UInt8.toBitVec byte
  have jumpX := image.load 0x4148a4 32 (by decide) (by decide)
  have jumpHH := image.load 0x414940 32 (by decide) (by decide)
  refine ⟨⟨by decide +kernel,image.access _ _ (by decide) (by decide +kernel),?_⟩,image.access _ _ (by decide) (by decide),?_,
    image.access _ _ (by decide) (by decide),jumpX.trans (by decide +kernel),
    image.access _ _ (by decide) (by decide),jumpHH.trans (by decide +kernel)⟩
  · intro i bound
    have length : (scanFormat++[0]).length=11 := by decide +kernel
    have off : i<11 := length ▸ bound
    rw [data (n:=0x413077) rfl (by omega) (by decide) (by decide),formatImage ⟨i,off⟩]
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]; rfl
  · intro i hi
    rw [data (n:=0x414980) rfl (by omega) (by decide) (by decide)]
    exact congrArg UInt8.toBitVec (digitImage ⟨i,hi⟩)

theorem constantsAtLaunch {s : KernelState} {tid : Tid} {input : Loader.Input} {launch : Loader.Launch}
    (loaded : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) :
    CString s.external 0x413077 scanFormat ∧ TableAt s.external :=
  constantsOfImage (Mallocng.rodataAtLaunch loaded)

/-- Preserve the two jump words and each digit byte across stores outside their ELF range. -/
theorem tableAfterWrites {m n W} (table : TableAt m) (frame : KeptBytes m n W)
    (away : ∀ r∈W, Apart m tableBase 477 r.1 r.2) : TableAt n := by
  have sub {p : BitVec 64} {len : Nat} (lo : tableBase.toNat≤p.toNat)
      (hi : p.toNat+len≤tableBase.toNat+477) : ∀ r∈W, Apart m p len r.1 r.2 :=
    fun r mem => ((away r mem).symm.sub (by decide) lo hi).symm
  refine ⟨frame.readable table.read,?_,frame.readable table.jumpXRead,
    (frame.load table.jumpXRead.1 (sub (by decide) (by decide))).trans table.jumpX,
    frame.readable table.jumpHHRead,(frame.load table.jumpHHRead.1 (sub (by decide) (by decide))).trans table.jumpHH⟩
  intro i hi
  have pos := toNat_add_ofNat table.read.1 hi
  have addr : (digits+BitVec.ofNat 64 i).toNat=4278656+i := pos
  have value : (4278656#64).toNat=4278656 := rfl
  have start : tableBase.toNat=4278436 := rfl
  have read : Readable m (digits+BitVec.ofNat 64 i) 1 := table.read.sub (by omega) (by omega)
  apply Eq.trans (frame.load read.1 _) (table.bytes i hi)
  apply sub <;> rw [start,pos,value] <;> omega

end ProvableZdr.Llama2c.ChatLoop.Decode.Scan
