import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes

/-! # The KVM entry readers in a walk

`KVM_RUN`'s entry choice reads its guest stores and ioeventfd signals with two private recursive
readers. They only read answers, so every walk relation keeps them (by induction on the count);
they are registered as `hwalk_lemma`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

variable {R : KernelData → KernelData → Prop} [Pre R]

set_option maxHeartbeats 1000000 in
theorem from_readStores {k : KernelData} (count : Nat) :
    From R k ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.Run.EntryChoice.readStores) count) := by
  induction count with
  | zero => exact From.ret (R := R) _
  | succ count ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.Run.EntryChoice.readStores))))
    repeat' first
      | (with_reducible exact ih)
      | hwalk

set_option maxHeartbeats 1000000 in
theorem from_readSignals {k : KernelData} (vm : LinuxUser.Kvm.Vm) (count : Nat) :
    From R k ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.Run.EntryChoice.readSignals) vm count) := by
  induction count with
  | zero => exact From.ret (R := R) _
  | succ count ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.Run.EntryChoice.readSignals))))
    repeat' first
      | (with_reducible exact ih)
      | hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_readStores _
    | with_reducible exact from_readSignals _ _)

/-- `KVM_RUN`'s guest stores write the VM's space: file pages copied, then the backing store. -/
theorem PipesEq.writeSpace {k u : KernelData} {sid : AddressSpaceId} {addr : Nat}
    {bytes : List UInt8}
    (h : (privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeSpace) k sid addr bytes = some u) :
    PipesEq k u := by
  revert h
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Kvm.Ioctl `LinuxUser.Kvm.writeSpace))))
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  rintro ⟨_, _, _, _, rfl⟩
  exact PipesEq.copyFilePages _ _ _ _

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic|
    ((with_reducible show PipesEq _ _); exact PipesEq.writeSpace (by assumption)))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
