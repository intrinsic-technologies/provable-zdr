import ProvableZdr.Gate.Contracts.CallSetup.AgreementPath
import ProvableZdr.Gate.Contracts.CallSetup.LateFacts

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P03

private def argsPath : InstructionPath :=
  ⟨fun j => BitVec.ofNat 64 (([0x401f1b,0x401f23,0x401f2b,0x401f30] : List Nat).getD j 0),3⟩

private def args : Nat → KernelState → Prop
  | 0, _ => True
  | 1, s => s.regValue .rsi = 0x447bb8
  | 2, s => s.regValue .rsi = 0x447bb8 ∧ s.regValue .rdi = 0x447a50
  | _, s => s.regValue .rsi = 0x447bb8 ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 65

/-- The measured SEC1 copy reads the decoder result immediately after its length
word and writes the first 65 bytes of the ECDH peer buffer. -/
theorem peerCopyArguments (cover : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401f30) :
    s.regValue .rsi = 0x447bb8 ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 65 := by
  have incoming : NoExceptionalIncoming argsPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cover
  refine (field_of_path_steps incoming 0 args (by decide +kernel) ?_ ?_ inv (k := 3)
    (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  · intro j t u view old
    cases j with
    | zero => trivial
    | succ j =>
      cases j with
      | zero => exact (Receive.register_view view .rsi).trans old
      | succ j =>
        cases j with
        | zero => exact ⟨(Receive.register_view view .rsi).trans old.1,(Receive.register_view view .rdi).trans old.2⟩
        | succ j => exact ⟨(Receive.register_view view .rsi).trans old.1,(Receive.register_view view .rdi).trans old.2.1,
            (Receive.register_view view .rdx).trans old.2.2⟩
  · intro j _ hist t v i u es prior active ip prev run
    have m := prior.endpoint.refined.machine
    have stack : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
      (m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl (by
        change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [ip]
        exact (by decide +kernel : ∀ k : Fin argsPath.steps,
          0x4011b1 ≤ (argsPath.pc k.val).toNat ∧ (argsPath.pc k.val).toNat ≤ 0x4057e4) j)))
    match j with
    | ⟨0,_⟩ =>
      obtain ⟨hold,_,ext⟩ := row401f1b.step m active ip run
      have loaded := hold.writes
      change u.regValue .rsi = t.regValue .rsp + 0x1e8 at loaded
      rw [stack] at loaded
      exact ⟨by unfold KernelTables; rw [ext],loaded⟩
    | ⟨1,_⟩ =>
      obtain ⟨hold,_,ext⟩ := row401f23.step m active ip run
      have loaded := hold.writes
      change u.regValue .rdi = t.regValue .rsp + 0x80 at loaded
      rw [stack] at loaded
      have sr : u.regValue .rsi = t.regValue .rsi :=
        hold.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      exact ⟨by unfold KernelTables; rw [ext],sr.trans (prev (by change 0 < 1; decide)),loaded⟩
    | ⟨2,_⟩ =>
      obtain ⟨hold,_,ext⟩ := row401f2b.step m active ip run
      have sr : u.regValue .rsi = t.regValue .rsi :=
        hold.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have ds : u.regValue .rdi = t.regValue .rdi :=
        hold.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have old := prev (by change 0 < 2; decide)
      exact ⟨by unfold KernelTables; rw [ext],sr.trans old.1,ds.trans old.2,hold.writes⟩


theorem peerCopyArguments_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401f30) :
    s.regValue .rsi = 0x447bb8 ∧ s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 65 := by
  refine (field_of_path_steps_on (b := argsPath) transfers (by unfold ProtectedInterior; decide +kernel)
    (by decide +kernel) 0 args (by decide +kernel) ?_ ?_ inv (k := 3)
    (by decide) (by decide) ⟨_,Control.activeContext sel.1 sel.2,pc⟩).2
  · intro j t u view old
    cases j with
    | zero => trivial
    | succ j =>
      cases j with
      | zero => exact (Receive.register_view view .rsi).trans old
      | succ j =>
        cases j with
        | zero => exact ⟨(Receive.register_view view .rsi).trans old.1,(Receive.register_view view .rdi).trans old.2⟩
        | succ j => exact ⟨(Receive.register_view view .rsi).trans old.1,(Receive.register_view view .rdi).trans old.2.1,
            (Receive.register_view view .rdx).trans old.2.2⟩
  · intro j _ hist t v i u es prior active ip prev run
    have m := prior.endpoint.refined.machine
    have stack : t.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
      (m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl (by
        change 0x4011b1 ≤ t.RIP.toNat ∧ t.RIP.toNat ≤ 0x4057e4; rw [ip]
        exact (by decide +kernel : ∀ k : Fin argsPath.steps,
          0x4011b1 ≤ (argsPath.pc k.val).toNat ∧ (argsPath.pc k.val).toNat ≤ 0x4057e4) j)))
    match j with
    | ⟨0,_⟩ =>
      obtain ⟨hold,_,ext⟩ := row401f1b.step m active ip run
      have loaded := hold.writes
      change u.regValue .rsi = t.regValue .rsp + 0x1e8 at loaded
      rw [stack] at loaded
      exact ⟨by unfold KernelTables; rw [ext],loaded⟩
    | ⟨1,_⟩ =>
      obtain ⟨hold,_,ext⟩ := row401f23.step m active ip run
      have loaded := hold.writes
      change u.regValue .rdi = t.regValue .rsp + 0x80 at loaded
      rw [stack] at loaded
      have sr : u.regValue .rsi = t.regValue .rsi :=
        hold.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 7,.rip]; decide) rfl
      exact ⟨by unfold KernelTables; rw [ext],sr.trans (prev (by change 0 < 1; decide)),loaded⟩
    | ⟨2,_⟩ =>
      obtain ⟨hold,_,ext⟩ := row401f2b.step m active ip run
      have sr : u.regValue .rsi = t.regValue .rsi :=
        hold.agrees.agree (.reg 6) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have ds : u.regValue .rdi = t.regValue .rdi :=
        hold.agrees.agree (.reg 7) (by change _ ∉ [Component.reg 2,.rip]; decide) rfl
      have old := prev (by change 0 < 2; decide)
      exact ⟨by unfold KernelTables; rw [ext],sr.trans old.1,ds.trans old.2,hold.writes⟩

end ProvableZdr.Gate.Proof.CallSetup
