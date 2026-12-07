import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.OpenPath

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files

theorem pendingOpenPrepare {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 2)
    {rs : Open.Resources} (space : s.external.space? call.task.space = some rs.space) :
    let a := Engine.syscallArguments call.entry.context
    let req := (Open.Arguments.decode a).toRequest
    ∃ path, Open.prepare s.external rs req = .ready path ∧
      ((path = [47, 46, 122, 100, 114, 45, 101, 105, 102] ∧ a.arg2 = 0x80000) ∨
       (path = [47, 100, 101, 118, 47, 110, 115, 109] ∧ a.arg2 = 0x80002) ∨
       (path = [47,109] ∧ (a.arg2 = 0x800c1 ∨ a.arg2 = 0x80201))) := by
  dsimp only
  have args := pendingOpenArguments src call nr
  have found := (pendingSyscall_lookup call).2.1
  simp only [Sub.Pid1OpenSites.openSites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at args
  rcases args with ⟨ptr,flags⟩ | ⟨ptr,flags⟩ | ⟨ptr,flags⟩ | ⟨ptr,flags⟩
  · have f := BitVec.eq_of_toNat_eq (y := 0x80000#64) flags
    refine ⟨[47, 46, 122, 100, 114, 45, 101, 105, 102],?_,.inl ⟨rfl,f⟩⟩
    let a := Engine.syscallArguments call.entry.context
    let req := (Open.Arguments.decode a).toRequest
    have copied := (privconst% ProvableZdr.Gate.Contracts.Boot.OpenPrepare ProvableZdr.Gate.Proof.Boot.copy_terminated)
      ([47, 46, 122, 100, 114, 45, 101, 105, 102]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.stored_bytes)
        (p := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.OpenPath.marker))
        (addr := 0x4070f2) found space (Boot.literal_at inv.endpoint.refined.machine.images found .markerPath))
    have valid : req.flagsValid = true := by
      change (Open.Arguments.mk a.arg1 a.arg2 a.arg3).toRequest.flagsValid = _
      dsimp only [a]; rw [f]
      change (Open.Arguments.mk 0 0x80000 0).toRequest.flagsValid = _
      decide +kernel
    have modeled : req.hasUnmodeledFlags = false := by
      change (Open.Arguments.mk a.arg1 a.arg2 a.arg3).toRequest.hasUnmodeledFlags = _
      dsimp only [a]; rw [f]
      change (Open.Arguments.mk 0 0x80000 0).toRequest.hasUnmodeledFlags = _
      decide +kernel
    change Open.prepare _ _ req = _
    simp only [Open.prepare,valid,modeled,Bool.not_true,Bool.false_eq_true,ite_false]
    change (match copyPath _ _ (Engine.syscallArguments call.entry.context).arg1.toNat with
      | .copied p => Open.PreparationResult.ready p | .error e => .pathFailure e.toErrno) = _
    rw [ptr,copied]
  · have f := BitVec.eq_of_toNat_eq (y := 0x80002#64) flags
    refine ⟨[47, 100, 101, 118, 47, 110, 115, 109],?_,.inr (.inl ⟨rfl,f⟩)⟩
    let a := Engine.syscallArguments call.entry.context
    let req := (Open.Arguments.decode a).toRequest
    have copied := (privconst% ProvableZdr.Gate.Contracts.Boot.OpenPrepare ProvableZdr.Gate.Proof.Boot.copy_terminated)
      ([47, 100, 101, 118, 47, 110, 115, 109]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.stored_bytes)
        (p := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.OpenPath.nsm))
        (addr := 0x4070fc) found space (Boot.literal_at inv.endpoint.refined.machine.images found .nsmPath))
    have valid : req.flagsValid = true := by
      change (Open.Arguments.mk a.arg1 a.arg2 a.arg3).toRequest.flagsValid = _
      dsimp only [a]; rw [f]
      change (Open.Arguments.mk 0 0x80002 0).toRequest.flagsValid = _
      decide +kernel
    have modeled : req.hasUnmodeledFlags = false := by
      change (Open.Arguments.mk a.arg1 a.arg2 a.arg3).toRequest.hasUnmodeledFlags = _
      dsimp only [a]; rw [f]
      change (Open.Arguments.mk 0 0x80002 0).toRequest.hasUnmodeledFlags = _
      decide +kernel
    change Open.prepare _ _ req = _
    simp only [Open.prepare,valid,modeled,Bool.not_true,Bool.false_eq_true,ite_false]
    change (match copyPath _ _ (Engine.syscallArguments call.entry.context).arg1.toNat with
      | .copied p => Open.PreparationResult.ready p | .error e => .pathFailure e.toErrno) = _
    rw [ptr,copied]
  · have f := BitVec.eq_of_toNat_eq (y := 0x800c1#64) flags
    refine ⟨[47,109],?_,.inr (.inr ⟨rfl,.inl f⟩)⟩
    let a := Engine.syscallArguments call.entry.context
    let req := (Open.Arguments.decode a).toRequest
    have copied := (privconst% ProvableZdr.Gate.Contracts.Boot.OpenPrepare ProvableZdr.Gate.Proof.Boot.copy_terminated)
      ([47,109]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.stored_bytes)
        (p := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.OpenPath.model))
        (addr := 0x4070ef) found space (Cleanup.truncate_path_memory inv.endpoint.refined.machine.images call.present))
    have valid : req.flagsValid = true := by
      change (Open.Arguments.mk a.arg1 a.arg2 a.arg3).toRequest.flagsValid = _
      dsimp only [a]; rw [f]
      change (Open.Arguments.mk 0 0x800c1 0).toRequest.flagsValid = _
      decide +kernel
    have modeled : req.hasUnmodeledFlags = false := by
      change (Open.Arguments.mk a.arg1 a.arg2 a.arg3).toRequest.hasUnmodeledFlags = _
      dsimp only [a]; rw [f]
      change (Open.Arguments.mk 0 0x800c1 0).toRequest.hasUnmodeledFlags = _
      decide +kernel
    change Open.prepare _ _ req = _
    simp only [Open.prepare,valid,modeled,Bool.not_true,Bool.false_eq_true,ite_false]
    change (match copyPath _ _ (Engine.syscallArguments call.entry.context).arg1.toNat with
      | .copied p => Open.PreparationResult.ready p | .error e => .pathFailure e.toErrno) = _
    rw [ptr,copied]
  · have f := BitVec.eq_of_toNat_eq (y := 0x80201#64) flags
    refine ⟨[47,109],?_,.inr (.inr ⟨rfl,.inr f⟩)⟩
    let a := Engine.syscallArguments call.entry.context
    let req := (Open.Arguments.decode a).toRequest
    have copied := (privconst% ProvableZdr.Gate.Contracts.Boot.OpenPrepare ProvableZdr.Gate.Proof.Boot.copy_terminated)
      ([47,109]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      ((privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.stored_bytes)
        (p := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1Cases.Steps ProvableZdr.Gate.Proof.Pid1Cases.OpenPath.model))
        (addr := 0x4070ef) found space (Cleanup.truncate_path_memory inv.endpoint.refined.machine.images call.present))
    have valid : req.flagsValid = true := by
      change (Open.Arguments.mk a.arg1 a.arg2 a.arg3).toRequest.flagsValid = _
      dsimp only [a]; rw [f]
      change (Open.Arguments.mk 0 0x80201 0).toRequest.flagsValid = _
      decide +kernel
    have modeled : req.hasUnmodeledFlags = false := by
      change (Open.Arguments.mk a.arg1 a.arg2 a.arg3).toRequest.hasUnmodeledFlags = _
      dsimp only [a]; rw [f]
      change (Open.Arguments.mk 0 0x80201 0).toRequest.hasUnmodeledFlags = _
      decide +kernel
    change Open.prepare _ _ req = _
    simp only [Open.prepare,valid,modeled,Bool.not_true,Bool.false_eq_true,ite_false]
    change (match copyPath _ _ (Engine.syscallArguments call.entry.context).arg1.toNat with
      | .copied p => Open.PreparationResult.ready p | .error e => .pathFailure e.toErrno) = _
    rw [ptr,copied]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
