import ProvableZdr.Llama2c.Musl.Fmt.Scan.VssClear
import ProvableZdr.Llama2c.Musl.Fmt.Scan.SscanfLayout

/-! The vsscanf string FILE after clearing and setting its four nonzero fields. -/

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c ProvableZdr.Llama2c.Img

namespace ProvableZdr.Llama2c.Musl.Fmt.Scan

def initFile (m : KernelData) (p src : BitVec 64) : KernelData :=
  memStore (memStore (memStore (memStore (clearFile m p 29) (p+88#64) src) (p+64#64) stringReadAddr)
    (p+140#64) 4294967295#32) (p+152#64) src

attribute [local irreducible] X86Proofs.memStore X86Proofs.CFG.Values.select X86Proofs.Lift.RegMap.args

theorem initFileKept {m : KernelData} {p : BitVec 64} (f : Region m p 232) (src : BitVec 64) :
    KeptBytes m (initFile m p src) [(p,232)] := by
  have hc := clearKept f 29 (by decide)
  unfold initFile
  kept_chain f

theorem initFileLive {m : KernelData} {p : BitVec 64} (f : Region m p 232) (src : BitVec 64) :
    Live (initFile m p src) p src (SF.fresh src) := by
  have hs := (clearKept f 29 (by decide)).space
  have z {a : BitVec 64} (ha : a.toNat < 232 ∧ a.toNat % 8 = 0) :
      memLoad (clearFile m p 29) (p+a) 64 = 0#64 := by
    have e : 8*(a.toNat/8) = a.toNat := by omega
    simpa only [clearAddr, e, ofNat_toNat64] using clearWord f 29 (a.toNat/8) (by decide) (by omega)
  have flag : memLoad (clearFile m p 29) p 32 = 0#32 := by simpa [clearAddr] using clearLow f 0 (by decide)
  have mode : memLoad (clearFile m p 29) (p+136#64) 32 = 0#32 := clearLow f 17 (by decide)
  unfold initFile
  constructor <;> scan_simp [SF.fresh, f.hitL, f.skipL, f.skipA0L, z, flag, mode, stringReadAddr_eq]

theorem ScanSite.afterVf {c : ScanCall} {B : BitVec 64} {m m' : KernelData}
    (l : ScanLayout c B) (h : ScanSite c B m)
    (k : KeptBytes m m' [(B,632),(B+640#64,232),(B+904#64,4),(scanDst c,1)]) :
    KeptBytes c.mem m' (outerFoot c B) ∧ memLoad m' (B+888#64) 64 = memLoad m (B+888#64) 64 := by
  have hs := h.kept.space
  have f := l.stack.ofSpace hs
  have low := l.stack.low
  have e640 := toNat_add_ofNat low (show 640 < 1120 by decide)
  have e904 := toNat_add_ofNat low (show 904 < 1120 by decide)
  refine ⟨?_, k.load ((f.readAt 888 8 (by decide) (by decide)).1) (fun w hw => ?_)⟩
  · have prior : KeptBytes c.mem m (outerFoot c B) := h.kept.widen (fun x hx => by
      rw [List.mem_singleton] at hx; subst x
      exact ⟨(B,1112), by simp [outerFoot], Nat.le_refl _, Nat.le_refl _, by dsimp only; omega⟩)
    apply prior.absorb k
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨(B,1112), by simp [outerFoot], Nat.le_refl _, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(B,1112), by simp [outerFoot], by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(B,1112), by simp [outerFoot], by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨(scanDst c,1), List.mem_cons_self, Nat.le_refl _, Nat.le_refl _, l.dst.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · simpa using f.apartAt 888 8 0 632 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    · exact f.apartAt 888 8 640 232 (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))
    · exact f.apartAt 888 8 904 4 (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    · exact Apart.of_space' hs (l.stack.apartOut l.df 888 8 (by decide) (by decide)).symm

end ProvableZdr.Llama2c.Musl.Fmt.Scan
