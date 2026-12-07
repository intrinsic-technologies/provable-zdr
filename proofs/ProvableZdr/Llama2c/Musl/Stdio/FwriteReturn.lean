import ProvableZdr.Llama2c.Musl.Stdio.FwriteEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwrite
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem epilogue_step {c v m} (frame : Fgets.ExitFrame c m) (sp : word v 4 = c.rsp-56)
    (control : savedControls v = savedControls c.args) :
    ∃ o, (block 6 Fn.fwrite.b6 v m).blockStep image = .done o ∧ c.Returns o ∧ word o.values 0 = word v 3 ∧ o.store = m := by
  rw [Thread.blockStep_enter lookup,Fn.fwrite.b6_eval]
  have loc (i : Fgets.Slot) (n : Nat) (h : n + 8*i.val = 56) :
      Value.get 64 v[4] + BitVec.ofNat 64 n = slot c i := by
    change word v 4 + _ = _; rw [sp]; unfold slot
    have eq := congrArg (BitVec.ofNat 64) h
    rw [BitVec.ofNat_add] at eq; bv_omega
  have a6 : Value.get 64 v[4] + 8 = slot c (6 : Fgets.Slot) := loc 6 8 (by decide)
  have a5 : Value.get 64 v[4] + 16 = slot c (5 : Fgets.Slot) := loc 5 16 (by decide)
  have a4 : Value.get 64 v[4] + 24 = slot c (4 : Fgets.Slot) := loc 4 24 (by decide)
  have a3 : Value.get 64 v[4] + 32 = slot c (3 : Fgets.Slot) := loc 3 32 (by decide)
  have a2 : Value.get 64 v[4] + 40 = slot c (2 : Fgets.Slot) := loc 2 40 (by decide)
  have a1 : Value.get 64 v[4] + 48 = slot c (1 : Fgets.Slot) := loc 1 48 (by decide)
  have a0 : Value.get 64 v[4] + 56 = slot c (0 : Fgets.Slot) := loc 0 56 (by decide)
  have target : memLoad m (slot c (0 : Fgets.Slot)) 64 = c.ret := by
    simpa [Fgets.allSpills,Fgets.spills,readSaved,slot,Call.ret] using frame.saved 0 (by decide)
  simp only [a6,a5,a4,a3,a2,a1,a0,frame.read 6 (by decide),frame.read 5 (by decide),frame.read 4 (by decide),
    frame.read 3 (by decide),frame.read 2 (by decide),frame.read 1 (by decide),frame.read 0 (by decide),target,
    frame.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
  refine ⟨?_,?done,?_⟩
  case done => rfl
  refine ⟨⟨rfl,?_,frame.saved 6 (by decide),frame.saved 5 (by decide),frame.saved 4 (by decide),
    frame.saved 3 (by decide),frame.saved 2 (by decide),frame.saved 1 (by decide),control⟩,rfl,rfl⟩
  change word v 4+64 = c.rsp+8; rw [sp]; bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.Fwrite
