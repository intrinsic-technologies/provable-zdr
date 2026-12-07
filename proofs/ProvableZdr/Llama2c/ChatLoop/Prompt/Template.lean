import ProvableZdr.Llama2c.ChatLoop.Prompt.Room
import ProvableZdr.Mallocng.Launch
import LinuxUserProofs.VM.UserMemory

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio.Formats
set_option maxRecDepth 14000

/-- The three aligned rodata vectors used by the compiler's template copies. -/
def literal (i : Fin 3) : BitVec 64 := 0x4136b0+BitVec.ofNat 64 (16*i.val)
noncomputable def chunk (i : Fin 3) := Mallocng.romLoad (literal i).toNat 128

structure Literals (m : KernelData) : Prop where
  read : ∀ i, Readable m (literal i) 16
  value : ∀ i, memLoad m (literal i) 128=chunk i

theorem literalsOfImage {m : KernelData} (ro : Mallocng.RodataAtLaunch m) :
    Literals m := by
  have bounds : ∀ i, 0x413000≤(literal i).toNat ∧ (literal i).toNat+16≤0x415de8 := by decide +kernel
  exact ⟨fun i => ro.access _ _ (bounds i).1 (bounds i).2,fun i => ro.load _ 128 (bounds i).1 (bounds i).2⟩

theorem literalsAtLaunch {s : KernelState} {tid : Tid} {input : Loader.Input} {launch : Loader.Launch}
    (loaded : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) : Literals s.external :=
  literalsOfImage (Mallocng.rodataAtLaunch loaded)

theorem Literals.afterWrites {m n W} (lits : Literals m) (h : KeptBytes m n W)
    (away : ∀ i r, r∈W → Apart m (literal i) 16 r.1 r.2) : Literals n :=
  ⟨fun i => h.readable (lits.read i),fun i => (h.load (lits.read i).1 (away i)).trans (lits.value i)⟩

abbrev atOff (sp : BitVec 64) (i : Nat) := sp+BitVec.ofNat 64 i

def writeByte {width} (off : Nat) (val : BitVec width) (index : Nat) (old : UInt8) :=
  if off≤index ∧ index<off+width/8 then storedByte val (index-off) else old

/-- A byte seen by the decoder of a stack template after one machine store. -/
theorem byteAfterStore {m sp width} (room : Room m sp) (val : BitVec width) (off i : Nat)
    (size : width≤128) (pos : 0<width/8) (fits : off+width/8≤2320) (idx : i<2320) :
    memByte (memStore m (atOff sp off) val) (atOff sp i) =
      writeByte off val i (memByte m (atOff sp i)) := by
  have wr := room.writeAt (1328+off) (width/8) (by omega) pos
  rw [offset] at wr
  have read := room.readAt (1328+i) 1 (by omega) (by decide)
  rw [offset] at read
  unfold writeByte
  split
  · rename_i hit
    have addr : atOff sp off+BitVec.ofNat 64 (i-off)=atOff sp i := by
      unfold atOff; rw [BitVec.add_assoc,← BitVec.ofNat_add,show off+(i-off)=i by omega]
    exact addr ▸ memByte_memStore_kernel Img.code m _ val size wr (i-off) (by omega)
  · rename_i miss
    have sep := room.apartAt (1328+i) 1 (1328+off) (width/8) (by omega) (by omega) (by decide) pos (by omega)
    rw [offset,offset] at sep
    exact memByte_memStore_apart_kernel m val (by unfold atOff; have := read.1; omega) sep

/-- Stores in program order up to the final hardware call's return-address push. -/
noncomputable def filled (site : Site) (sp : BitVec 64) (m : KernelData) : KernelData :=
  match site with
  | .first =>
    let n := memStore m (atOff sp 112) (93 : BitVec 16)
    let n := memStore n (atOff sp 48) (sp+1168)
    let n := memStore n (atOff sp 56) (sp+96)
    memStore n (atOff sp 96) (chunk 2)
  | .repeatUser =>
    memStore (memStore m (atOff sp 112) (93 : BitVec 16)) (atOff sp 96) (chunk 2)
  | .system =>
    let n := memStore m (atOff sp 56) (sp+96)
    let n := memStore n (atOff sp 96) (chunk 0)
    let n := memStore n (atOff sp 112) (chunk 1)
    let n := memStore n (atOff sp 127) (0x5d54534e492f5b : BitVec 64)
    memStore n (atOff sp 48) (sp+1168)

private noncomputable def plainByte (i : Nat) := writeByte 96 (chunk 2) (96+i) (writeByte 112 (93 : BitVec 16) (96+i) 0)
private noncomputable def sysByte (i : Nat) := writeByte 127 (0x5d54534e492f5b : BitVec 64) (96+i)
  (writeByte 112 (chunk 1) (96+i) (writeByte 96 (chunk 0) (96+i) 0))

private theorem plainImage : ∀ i : Fin 18, plainByte i.val=(StringFormat.user.template++[0]).getD i.val 0 := by decide +kernel
private theorem sysImage : ∀ i : Fin 39, sysByte i.val=(StringFormat.system.template++[0]).getD i.val 0 := by decide +kernel

theorem filledSpace (site : Site) (sp : BitVec 64) (m : KernelData) :
    Memory.space (filled site sp m)=Memory.space m := by cases site <;> simp [filled,space_memStore]

/-- The overlapping vector/immediate stores in the system path and the two
    stores in each user path write the full format string and its final NUL. -/
theorem filledString {m sp} (site : Site) (room : Room m sp) :
    CString (filled site sp m) (sp+96) site.format.template := by
  have length : site.format.template.length+1≤40 := by cases site <;> decide +kernel
  have rd := room.readAt (1328+96) (site.format.template.length+1) (by omega) (by omega)
  rw [offset] at rd
  refine ⟨by cases site <;> decide +kernel,⟨rd.1,Accessible.of_space' (filledSpace ..) rd.2⟩,?_⟩
  intro i bound
  have hi : i<site.format.template.length+1 := by simpa using bound
  have num : 96+i<2320 := by omega
  have addr : sp+96+BitVec.ofNat 64 i=atOff sp (96+i) := by
    unfold atOff; rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl
  have loaded {n width} (val : BitVec width) (off : Nat) (same : Memory.space n=Memory.space m)
      (cap : width≤128) (pos : 0<width/8) (fits : off+width/8≤2320) :
      memByte (memStore n (atOff sp off) val) (atOff sp (96+i)) =
        writeByte off val (96+i) (memByte n (atOff sp (96+i))) :=
    byteAfterStore (room.ofSpace same) val off _ cap pos fits num
  rw [addr]
  rw [show ∀ (k : KernelData) p, memLoad k p 8=(memByte k p).toBitVec from fun _ _ => by simp [memLoad]]
  apply congrArg UInt8.toBitVec
  have atIdx := List.getElem?_eq_getElem bound
  have miss48 : ¬(48≤96+i ∧ 96+i<48+64/8) := by omega
  have miss56 : ¬(56≤96+i ∧ 96+i<56+64/8) := by omega
  rw [← show (site.format.template++[0]).getD i 0=(site.format.template++[0])[i] by
    rw [List.getD_eq_getElem?_getD,atIdx]; rfl]
  cases site with
  | first | repeatUser =>
    have count : StringFormat.user.template.length=17 := by decide +kernel
    change i<StringFormat.user.template.length+1 at hi
    have limit : i<18 := by omega
    change memByte _ _=(StringFormat.user.template++[0]).getD i 0
    refine Eq.trans ?_ (plainImage ⟨i,limit⟩)
    simp (disch := first | rfl | simp [space_memStore] | decide) only [filled,loaded]
    simp only [plainByte,writeByte,ite_eq_right miss48,ite_eq_right miss56]
    by_cases head : 96≤96+i ∧ 96+i<96+128/8
    · simp only [ite_eq_left head]
    · have last : 112≤96+i ∧ 96+i<112+16/8 := by omega
      simp only [ite_eq_right head,ite_eq_left last]
  | system =>
    have count : StringFormat.system.template.length=38 := by decide +kernel
    change i<StringFormat.system.template.length+1 at hi
    have limit : i<39 := by omega
    change memByte _ _=(StringFormat.system.template++[0]).getD i 0
    refine Eq.trans ?_ (sysImage ⟨i,limit⟩)
    simp (disch := first | rfl | simp [space_memStore] | decide) only [filled,loaded]
    simp only [sysByte,writeByte,ite_eq_right miss48,ite_eq_right miss56]
    by_cases tail : 127≤96+i ∧ 96+i<127+64/8
    · simp only [ite_eq_left tail]
    · simp only [ite_eq_right tail]
      by_cases mid : 112≤96+i ∧ 96+i<112+128/8
      · simp only [ite_eq_left mid]
      · have head : 96≤96+i ∧ 96+i<96+128/8 := by omega
        simp only [ite_eq_right mid,ite_eq_left head]

end ProvableZdr.Llama2c.ChatLoop.Prompt
