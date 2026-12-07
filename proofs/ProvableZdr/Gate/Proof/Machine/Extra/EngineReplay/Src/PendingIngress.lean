import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ResourceStep
import ProvableZdr.Gate.Proof.Sub.KfChild.QuietReplyChild
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitIngress

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserProofs

def TransferExitWait : Prop :=
  ∀ {h s w tid pipe answers r t work}, Invariant installed h s w → SourceFacts h s →
    EngineInput s tid pipe → ∀ call : KernelData.PendingSyscall s.external tid,
    (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20] →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    r.outcome = .exits → r.kernel.task? tid = some t → t.phase = .exiting work → work.wait = none

private theorem blockedCannotExit {s u : KernelState} {r : Syscalls.Result} {tid es t work}
    (out : r.outcome = .blocked) (empty : r.kernel.pendingExecs.isEmpty = true)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (after : u.external.task? tid = some t) (ph : t.phase = .exiting work) : False := by
  simp only [Engine.completeSyscall, Rseq.guardTransition,out,Std.TreeMap.contains_of_isEmpty (a := tid) empty,
    Bool.false_and,Bool.false_eq_true,ite_false] at done_
  split at done_ <;> try contradiction
  split at done_ <;> try contradiction
  rename_i _ _ _ _ hit
  split at done_ <;> try contradiction
  rename_i guard
  cases done_
  change (r.kernel.modifyTask tid Rseq.scheduleRefresh).task? tid = some t at after
  simp only [task?_modifyTask,ite_true,hit,Option.map_some] at after
  cases after
  change _ = Task.Phase.exiting work at ph
  simp_all [Rseq.scheduleRefresh]

private theorem exitNumber {s tid answers r pipe} (mi : MachineInv s) (input : EngineInput s tid pipe)
    (call : KernelData.PendingSyscall s.external tid)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .exits) (non231 : Engine.syscallNumber call.entry.context ≠ 231) :
    (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20] := by
  have listed := (mi.childCalls.engine.pending tid input.image.1 call input.image.2).1.allowed
  have returning (n : BitVec 64) {body} (which : Syscalls.catalog.lookup n = some (Syscalls.Handler.returning body))
      (nr : Engine.syscallNumber call.entry.context = n) : False := by
    rw [nr] at ran
    obtain ⟨_,_,_,_,_,ret,_⟩ := Files.dispatch_return which ran
    cases out.symm.trans ret
  simp only [Llama2c.allowedNumbers,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with n|n|n|n|n|n|n|n|n|n|n|n|n|n|n
  · rw [n]; decide
  · rw [n]; decide
  · exact (returning 2 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 3 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 8 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 9 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 10 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 11 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 12 rfl (BitVec.eq_of_toNat_eq n)).elim
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    have site := KernelFrame.ioctlSite mi call nr
    rw [nr] at ran
    obtain ⟨mid,body,_,_,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release
      (body := fun a => Syscalls.growingStacks (Syscalls.Ioctl.execute (.decode a))) rfl ran
    obtain ⟨_,v,ret⟩ := Procs.ioctl_body_preserves (S := fun _ => True) _
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) trivial site body
    cases out.symm.trans ret
  · rw [n]; decide
  · rw [n]; decide
  · exact (returning 158 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (returning 218 rfl (BitVec.eq_of_toNat_eq n)).elim
  · exact (non231 (BitVec.eq_of_toNat_eq n)).elim

theorem pendingReplyOfTransferExitWait (wait : TransferExitWait) : PendingReplyResources := by
  intro h s w u tid pipe answers es inv src input current step present
  obtain ⟨t,row,fresh⟩ := present
  cases KernelFrame.reply src.machine step with
  | start _ found ph => exact (src.extra.prefixRest.noStarting _ _ _ _ found ph).elim
  | exit _ sel hit ph =>
    cases Option.some.inj (sel.symm.trans current)
    cases Option.some.inj (row.symm.trans hit)
    simp [Task.exitWork,ph] at fresh
  | syscall call r pending ran done_ _ _ ready noRestore _ common =>
    cases Option.some.inj (call.selected.symm.trans current)
    have allowed := (src.machine.childCalls.engine.pending _ input.image.1 call input.image.2).1.allowed
    cases out : r.outcome with
    | restores ctx fp => exact (noRestore _ _ out).elim
    | executes ip sp =>
      rw [Sub.KfChild.executes_59 src.machine pending ran out] at allowed
      exact ((by decide : 59 ∉ Llama2c.allowedNumbers) allowed).elim
    | returns v =>
      obtain ⟨⟨raw,hit⟩,free⟩ := returnIngress ready out done_
      obtain ⟨_,rawRow,rawPh⟩ := pendingSyscall_lookup raw
      have other : Engine.syscallNumber call.entry.context ≠ 231 := by
        intro group
        obtain ⟨_,facts⟩ := src.machine.procs
        cases out.symm.trans (Procs.ExitGroupCall.dispatchResult src.machine facts call group ran).1
      have kept := input.engineHandler inv src.machine call step pending ran allowed other rawRow (fun _ bad => by rw [rawPh] at bad; contradiction)
      refine ⟨fun _ after _ => kept.complete ready noRestore done_ after,?_⟩
      intro b work after ph _
      have saved := kept.complete ready noRestore done_ after
      exact ⟨saved.image,saved.stdin,by simpa only [ph,WaitFreePhase] using free b after⟩
    | blocked =>
      have member := Sub.KfChild.engine_blocked_number src.machine input.image.1 call input.image.2 ran out
      refine ⟨?_,fun _ _ after ph _ => (blockedCannotExit out (Sub.KfFields.TaskPhases.blocked_empty src.machine call ran common out) done_ after ph).elim⟩
      intro b after _
      obtain ⟨raw,hit,_⟩ := (KernelFrame.completion ready noRestore done_).child.tasks _ _ after
      exact (input.transfer src.machine call member ran hit).complete ready noRestore done_ after
    | exits =>
      have eq := (completeSyscall_exits out done_).1
      refine ⟨?_,?_⟩
      · intro b after live
        have gone := Sub.KfChild.exiting_of_exits out done_ (eq ▸ after)
        simp [live] at gone
      · intro b work after ph _
        by_cases group : Engine.syscallNumber call.entry.context = 231
        · exact exitGroupIngress inv src input call (group ▸ ran) done_ after ph
        · have member := exitNumber src.machine input call ran out group
          have raw := eq ▸ after
          have kept := (input.transfer src.machine call member ran raw).complete ready noRestore done_ after
          exact ⟨kept.image,kept.stdin,wait inv src input call member ran out raw ph⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
