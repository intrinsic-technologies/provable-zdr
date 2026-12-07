import ProvableZdr.Llama2c.Musl.Fmt.Scan.Step
import ProvableZdr.Llama2c.Musl.Fn.CString
import ProvableZdr.Llama2c.Img.Evals258
import ProvableZdr.Llama2c.Img.Evals259

/-! # The literal scan shared by the two printf_core passes -/

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan

set_option maxRecDepth 8192 in
theorem lookupCore : image.func "printf_core" = some (Fn.printf_core.ir place_printf_core) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.printf_core.fn, place_printf_core⟩)
    (i := entries.findIdx (fun e => e.fn.name == "printf_core")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData)
    (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"printf_core", b, 0, ⟨v, body place_printf_core, m⟩, []⟩

/-- Registers live across the scan and its two delimiter tests. -/
structure ScanRegs (v w : Regs) : Prop where
  sp : w[4] = v[4]
  bp : w[5] = v[5]
  count : w[8] = v[8]
  limit : w[9] = v[9]
  start : w[14] = v[14]
  df : w[22] = v[22]
  ctrl : savedControls w = savedControls v

theorem ScanRegs.trans {u v w : Regs} (a : ScanRegs u v) (b : ScanRegs v w) : ScanRegs u w :=
  ⟨b.sp.trans a.sp, b.bp.trans a.bp, b.count.trans a.count, b.limit.trans a.limit,
    b.start.trans a.start, b.df.trans a.df, b.ctrl.trans a.ctrl⟩

/-- AL holds the character just fetched. Blocks 3 and 4 test it before
block 2 loads the next character. -/
private theorem advance {v : Regs} {m : KernelData} {p : BitVec 64} {b : BitVec 8}
    (al : (v[0].get 64).setWidth 8 = b) (ptr : word v 12 = p) (nz : b ≠ 0#8) (ordinary : b ≠ 37#8)
    (read : Readable m (p + 1#64) 1) :
    ∃ w, StepsLe image 12 (block 3 Fn.printf_core.b3 v m) (block 3 Fn.printf_core.b3 w m) ∧
      ScanRegs v w ∧ word w 12 = p + 1 ∧ (w[0].get 64).setWidth 8 = memLoad m (p + 1) 8 := by
  unfold word at ptr
  have a : ∃ w, (block 3 Fn.printf_core.b3 v m).blockStep image = .next (block 4 Fn.printf_core.b4 w m) ∧
      ScanRegs v w ∧ w[12] = v[12] ∧ w[0] = v[0] := by
    refine ⟨?_, ?edge, ?_⟩
    case edge =>
      rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b3_eval]
      scan_simp [al, nz, Thread.enter_of_func lookupCore, Fn.printf_core.ir]
      rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl⟩
  obtain ⟨w, a, ka, p₁, al₁⟩ := a
  have d : ∃ z, (block 4 Fn.printf_core.b4 w m).blockStep image = .next (block 2 Fn.printf_core.b2 z m) ∧
      ScanRegs w z ∧ z[12] = w[12] := by
    refine ⟨?_, ?edge, ?_⟩
    case edge =>
      rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b4_eval]
      scan_simp [al₁, al, ordinary, Bool.not_eq_true', beq_eq_false_iff_ne, Thread.enter_of_func lookupCore, Fn.printf_core.ir]
      rfl
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, rfl⟩
  obtain ⟨z, d, kd, p₂⟩ := d
  have e : ∃ u, (block 2 Fn.printf_core.b2 z m).blockStep image = .next (block 3 Fn.printf_core.b3 u m) ∧
      ScanRegs z u ∧ word u 12 = p + 1 ∧ (u[0].get 64).setWidth 8 = memLoad m (p + 1) 8 := by
    refine ⟨?_, ?edge, ?_⟩
    case edge =>
      rw [Thread.blockStep_enter lookupCore, Fn.printf_core.b2_eval]
      scan_simp [p₂, p₁, ptr, read, Thread.enter_of_func lookupCore, Fn.printf_core.ir]
      rfl
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
    · rfl
    · change ((memLoad m (p + 1) 8).setWidth 64).setWidth 8 = _
      simp
  obtain ⟨u,e,ke,pu,au⟩ := e
  refine ⟨u, ?_, (ka.trans kd).trans ke, pu, au⟩
  exact ((StepsLe.blockAt lookupCore a (by decide : max 1 (Fn.printf_core.counts 3).length ≤ 3)).trans
    ((StepsLe.blockAt lookupCore d (by decide : max 1 (Fn.printf_core.counts 4).length ≤ 3)).trans
      (StepsLe.blockAt lookupCore e (by decide : max 1 (Fn.printf_core.counts 2).length ≤ 6))))

/-- Scan a whole ordinary literal. The caller identifies the delimiter by
the next byte, which is already loaded in AL on arrival. -/
theorem literalScan (lit tail : List UInt8) {p : BitVec 64} {v : Regs} {m : KernelData}
    (str : CString m p (lit ++ tail)) (ordinary : 37 ∉ lit)
    (ptr : word v 12 = p) (al : (v[0].get 64).setWidth 8 = ((lit ++ tail).headD 0).toBitVec) :
    ∃ w, StepsLe image (12 * lit.length) (block 3 Fn.printf_core.b3 v m) (block 3 Fn.printf_core.b3 w m) ∧
      ScanRegs v w ∧ word w 12 = p + BitVec.ofNat 64 lit.length ∧
      (w[0].get 64).setWidth 8 = (tail.headD 0).toBitVec := by
  induction lit generalizing v p with
  | nil => exact ⟨v, StepsLe.refl image _, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, by simpa using ptr, al⟩
  | cons b bs ih =>
    change CString m p (b :: (bs ++ tail)) at str
    have next := str.tail
    have step := advance al ptr str.head_nonzero
      (by intro eq; exact ordinary (List.mem_cons.mpr (.inl (UInt8.toBitVec_inj.mp eq).symm))) next.head.1
    obtain ⟨z, step, keep, zp, za⟩ := step
    obtain ⟨w, rest, k, wp, wa⟩ := ih next (fun h => ordinary (List.mem_cons_of_mem _ h)) zp (za.trans next.head.2)
    refine ⟨w, (step.trans rest).mono (by simp; omega), keep.trans k, ?_, wa⟩
    rw [wp, List.length_cons, BitVec.ofNat_add]
    bv_omega

end ProvableZdr.Llama2c.Musl.Fmt.Print
