import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedStep
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedDevices
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedGroup
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedExec
import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedIO
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ExitGroupSpace
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyFrame

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
open Spec Spec.Gate LinuxUser LinuxUserProofs KfFields.Spaces ChildExec.ReplyFrames KernelFrame

/-- The ownership of the raw handler result is needed before completion. This is the
handler split of KfFields.Spaces.spacesOwned_step using its lower-level proofs. -/
private theorem rawOwners {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : SpacesOwned s.external) (call : KernelData.PendingSyscall s.external tid)
    (fork : Engine.syscallNumber call.entry.context ≠ 57) (pause : Engine.syscallNumber call.entry.context ≠ 34)
    (raw : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : SpacesOwned r.kernel := by
  have listed := KernelFrame.pending_census mi call
  by_cases memory : (Engine.syscallNumber call.entry.context).toNat ∈ [9,10,11,12]
  · exact MapCall.dispatch inv mi old call memory raw
  by_cases admin : (Engine.syscallNumber call.entry.context).toNat ∈ [3,8,33,42,61,117,119,158,218,228,230,302,318]
  · exact OwnedAdmin.dispatch mi old call admin raw
  by_cases devices : (Engine.syscallNumber call.entry.context).toNat ∈ [2,16,41,62,293]
  · exact OwnedDevices.dispatch inv mi old call devices raw
  by_cases io : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20]
  · exact OwnedIO.dispatch mi old call io raw
  have terminal := (show ∀ n ∈ childReplyNumbers, n ∉ [9,10,11,12] → n ∉ [3,8,33,42,61,117,119,158,218,228,230,302,318] →
    n ∉ [2,16,41,62,293] → n ∉ [0,1,19,20] → n ∈ [34,57,59,231] by decide) _ listed memory admin devices io
  simp only [List.mem_cons,List.not_mem_nil,or_false] at terminal
  rcases terminal with n | n | n | n
  · exact (pause (BitVec.eq_of_toNat_eq n)).elim
  · exact (fork (BitVec.eq_of_toNat_eq n)).elim
  · exact OwnedExec.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw
  · exact OwnedGroup.dispatch inv mi old call (BitVec.eq_of_toNat_eq n) raw

theorem owners {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : SpacesOwned s.external := by
  apply SourceFacts.carried (X := fun _ s => SpacesOwned s.external) _ _ inv src
  · exact fun _ loaded => owned_boot loaded
  · exact fun before facts old step => spacesOwned_step_of_handlers before facts.machine old
      (fun call _ => rawOwners before facts.machine old call) step

/-- While the engine is the caller, any retained nonzero space belongs to the
single child. An ordinary engine call keeps that space's executable. -/
theorem engine {h s w sid tid answers r} (old : GateSpace sid s.external) (off : sid ≠ ⟨0⟩)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (image : childExecutable s tid = some 4)
    (raw : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : GateSpace sid r.kernel := by
  have mi := src.machine
  have listed := (mi.childCalls.engine.pending tid other call image).1.allowed
  by_cases group : Engine.syscallNumber call.entry.context = 231
  · exact old.exitGroup mi (src.extra.prefixData mi) call other group raw
  have noneOf (nr : BitVec 64) (out : nr.toNat ∉ Llama2c.allowedNumbers) : Engine.syscallNumber call.entry.context ≠ nr := by
    intro eq
    exact out (eq ▸ listed)
  have owned := rawOwners inv mi (owners inv src) call (noneOf 57 (by decide)) (noneOf 34 (by decide)) raw
  have keep : ExeTasks s.external r.kernel := by
    rcases child_reply_census_split _ (KernelFrame.pending_census mi call) with ordinary | device | special
    · have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      exact .of_replied (Handlers.closed ready mi.sockets (callerTargets mi call) (ioctlSite mi call) ordinary raw).1.replied
    · exact device_exe mi.sockets (devices device raw).1
    · simp only [openReplyNumbers,List.mem_cons,List.not_mem_nil,or_false] at special
      rcases special with n | n | n | n
      · exact open_exe ((BitVec.eq_of_toNat_eq n : Engine.syscallNumber call.entry.context = 2) ▸ raw)
      · exact (noneOf 57 (by decide) (BitVec.eq_of_toNat_eq n)).elim
      · exact (noneOf 59 (by decide) (BitVec.eq_of_toNat_eq n)).elim
      · exact (group (BitVec.eq_of_toNat_eq n)).elim
  intro sp hit gate
  obtain ⟨id,t,child,found,space,_⟩ := (owned sid sp hit).resolve_left off
  obtain ⟨prior,was,same⟩ := keep.tasks id t found
  obtain ⟨_,caller,_⟩ := pendingSyscall_lookup call
  have dom {i t} (ne : i ≠ pid1) (row : s.external.task? i = some t) :=
    (inv.endpoint.refined.lifetime.domain.task i (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some row))).resolve_left ne
  cases Option.some.inj ((dom child was).trans (dom other caller).symm)
  have before : (s.external.space? prior.space).bind (·.executable) = some 4 := by
    simpa only [childExecutable,was,Option.bind_some] using image
  have after := (keep.exe t.space).trans (same ▸ before)
  rw [space,hit,Option.bind_some] at after
  exact (gate after).elim

end ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
