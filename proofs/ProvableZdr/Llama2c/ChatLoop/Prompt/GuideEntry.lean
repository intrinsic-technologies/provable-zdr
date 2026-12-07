import ProvableZdr.Llama2c.ChatLoop.Prompt.GuidePrint
import ProvableZdr.Llama2c.Musl.Stdio.PrintStack

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio

/-- All 28 stack slots of the public printf wrapper lie in the 232-byte
    interval ending at the caller's stack pointer. -/
theorem printFrame {p : Call} {sp : Musl.Stdio.Ptr} (region : Musl.Fmt.Region p.mem (sp-232) 232)
    (rsp : p.rsp=sp-8) (al : word p.args 0=0) (returns : p.Returnable) : Print.Entry p := by
  let off (i : Fin 29) := 224-8*i.val
  have bound (i : Fin 29) : off i+8≤232 := by unfold off; omega
  have pos (i : Fin 29) : sp-232+BitVec.ofNat 64 (off i)=StackWords.slot p i := by
    have hi := i.isLt
    unfold off StackWords.slot
    rw [rsp,←BitVec.ofNat_sub_ofNat_of_le 224 (8*i.val) (by omega) (by omega)]
    bv_omega
  have slots : StackWords.Room 28 p := by
    refine ⟨fun i => pos i ▸ region.readAt (off i) 8 (bound i) (by decide),
      fun i _ => pos i ▸ region.writeAt (off i) 8 (bound i) (by decide),?_⟩
    intro i j neq
    have diff : i.val≠j.val := fun eq => neq (Fin.ext eq)
    have iB := i.isLt
    have jB := j.isLt
    rw [←pos i,←pos j]
    exact region.apartAt (off i) 8 (off j) 8 (bound i) (bound j) (by decide) (by decide) (by unfold off; omega)
  have ap : sp-232+BitVec.ofNat 64 16=Print.ap p := pos (26 : Fin 29)
  have fp : sp-232+BitVec.ofNat 64 20=Print.fpSlot p := by unfold Print.fpSlot; rw [←ap]; bv_omega
  refine ⟨slots,by rw [al]; rfl,returns,?_⟩
  rw [←ap,←fp]
  exact region.apartAt 16 4 20 4 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem printReady {s v m p} (passed : PrintArgs s v m p)
    (caller : Musl.Fmt.Region m (word v 4-232) 232) : Print.Entry p :=
  printFrame (passed.mem ▸ caller.store _ _) passed.rsp passed.al passed.canReturn

end ProvableZdr.Llama2c.ChatLoop.Guide
