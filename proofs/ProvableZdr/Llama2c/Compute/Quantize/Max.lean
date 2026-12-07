import ProvableZdr.Llama2c.Musl.Libm.Scratch
import ProvableZdr.Llama2c.Img.Evals17

namespace ProvableZdr.Llama2c.Compute.Quantize.Max
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.Img.Fn.quantize

set_option maxRecDepth 12000

/-- The mask for fabsf in the inlined group-maximum loop. -/
noncomputable def maskAddr (π : Placement) := π.pc code 34 + 7 + (π.rel32 code 1).signExtend 64

/-- Registers needed by the following scale and quantization phases. -/
structure Preserves (v w : Regs) : Prop where
  saved : Keep v w
  groupSize : w[1] = v[1]
  stop : w[2] = v[2]
  scaleOffset : w[9] = v[9]

theorem Preserves.trans {u v w : Regs} (a : Preserves u v) (b : Preserves v w) : Preserves u w :=
  ⟨a.saved.trans b.saved, b.groupSize.trans a.groupSize, b.stop.trans a.stop, b.scaleOffset.trans a.scaleOffset⟩

noncomputable def scan (π : Placement) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"quantize", 5, 0, ⟨v, b5 π, m⟩, []⟩

noncomputable def scale (π : Placement) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"quantize", 6, 0, ⟨v, b6 π, m⟩, []⟩

variable {img : Image KernelData} {π : Placement} (lookup : img.func "quantize" = some (ir π))
include lookup

private theorem step {m : KernelData} (v : Regs) (r : Readable m (word v 0) 4)
    (mask : Readable m (maskAddr π) 16) (aligned : HMod.hMod (maskAddr π).toNat (16 : Nat) = 0)
    (mx : MxcsrMasked v) :
    ∃ w, word w 0 = word v 0 + 4 ∧ Preserves v w ∧
      StepsLe img 7 (scan π v m)
        (if word v 2 = word v 0 + 4 then scale π w m else scan π w m) := by
  unfold maskAddr at mask aligned
  have read : Readable m (Value.get 64 v[0]) 4 := r
  have masks : (Value.get 32 v[39]).extractLsb' 7 6 = 63 := mx
  have branch : ((!(cmpSpec (Value.get 64 v[2]) (Value.get 64 v[0] + 4)).ZF) = true) ↔
      word v 2 ≠ word v 0 + 4 := by
    rw [cmpSpec_ZF, Bool.not_eq_true', beq_eq_false_iff_ne]; rfl
  have run : ∃ w, (scan π v m).blockStep img =
      .next (if word v 2 = word v 0 + 4 then scale π w m else scan π w m) ∧
      word w 0 = word v 0 + 4 ∧ Preserves v w := by
    unfold scan
    rw [Thread.blockStep_enter lookup, b5_eval]
    extract_lets
    simp only [read, mask, aligned, masks, and_self, ↓reduceIte, propext branch]
    by_cases eq : word v 2 = word v 0 + 4
    · simp only [ite_eq_left eq, ite_eq_right (not_not_intro eq), Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_⟩
      case advance => rfl
      · rfl
      · exact ⟨by scalar_keep_regs v, rfl, rfl, rfl⟩
    · simp only [ite_eq_right eq, ite_eq_left eq, Thread.transfer_jump_local, Thread.enter_of_func lookup]
      refine ⟨?_, ?advance, ?_, ?_⟩
      case advance => rfl
      · rfl
      · exact ⟨by scalar_keep_regs v, rfl, rfl, rfl⟩
  obtain ⟨w, advance, ptr, keep⟩ := run
  exact ⟨w,ptr,keep, StepsLe.blockAt (b := 5) lookup advance (by decide : max 1 (counts 5).length ≤ 7)⟩

/-- Exactly one group of 64 binary32 input cells, in the release GS=64 configuration.
The only memory reads are the input cells and the sign mask. -/
theorem group {m : KernelData} (v : Regs) (base : BitVec 64)
    (arg : word v 0 = base) (ending : word v 2 = base + 256)
    (input : Readable m base 256) (mask : Readable m (maskAddr π) 16)
    (aligned : HMod.hMod (maskAddr π).toNat (16 : Nat) = 0) (mx : MxcsrMasked v) :
    ∃ w, word w 0 = base + 256 ∧ Preserves v w ∧ StepsLe img 448 (scan π v m) (scale π w m) := by
  have loop (remaining : Nat) (positive : 0 < remaining) (i : Nat) (sum : i + remaining = 64)
      (u : Regs) (ptr : word u 0 = base + BitVec.ofNat 64 (4*i)) (fin : word u 2 = base + 256)
      (maskedIn : MxcsrMasked u) :
      ∃ w, word w 0 = base + 256 ∧ Preserves u w ∧
        StepsLe img (7*remaining) (scan π u m) (scale π w m) := by
    induction remaining generalizing i u with
    | zero => omega
    | succ k ih =>
      have cur : Readable m (word u 0) 4 := by
        rw [ptr]
        apply input.sub
        all_goals rw [toNat_add_ofNat input.1 (by omega : 4*i < 256)]; omega
      obtain ⟨w, inc, pres, move⟩ := step lookup u cur mask aligned maskedIn
      have adv : word u 0 + 4 = base + BitVec.ofNat 64 (4*(i+1)) := by
        rw [ptr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      cases k with
      | zero =>
        have last : i = 63 := by omega
        subst i
        have eq : word u 2 = word u 0 + 4 := fin.trans adv.symm
        exact ⟨w, (inc.trans eq.symm).trans fin, pres, by simpa only [eq, ↓reduceIte] using move⟩
      | succ k =>
        have neq : word u 2 ≠ word u 0 + 4 := by
          rw [fin, adv]
          intro eq
          have hi : 4*(i+1) < 256 := by omega
          have same : BitVec.ofNat 64 256 = BitVec.ofNat 64 (4*(i+1)) := (BitVec.add_right_inj base).mp eq
          have natural := congrArg BitVec.toNat same
          simp only [BitVec.toNat_ofNat] at natural
          omega
        obtain ⟨out, ptr', more, done⟩ := ih (by omega) (i+1) (by omega) w (inc.trans adv)
          ((congrArg (Value.get 64) pres.stop).trans fin) (MxcsrMasked.of_saved pres.saved.2.2.2.2.2.2.2 maskedIn)
        simp only [neq, ↓reduceIte] at move
        exact ⟨out, ptr', pres.trans more, (move.trans done).mono (by omega)⟩
  exact loop 64 (by decide) 0 rfl v (by simpa using arg) ending mx

end ProvableZdr.Llama2c.Compute.Quantize.Max
