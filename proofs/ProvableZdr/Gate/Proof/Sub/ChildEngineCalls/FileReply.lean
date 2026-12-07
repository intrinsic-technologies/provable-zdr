import ProvableZdr.Gate.Contracts.Wire.WriteReplySelection
import ProvableZdr.Gate.Proof.Sub.ChildExec.ReplyFrame
import ProvableZdr.Gate.Proof.Files.OpenTables

namespace ProvableZdr.Gate.Proof.ChildEntry
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The four replies for which the file-effect proof needs the target machine
can carry the engine call field directly from the source. This makes that file
effect available before constructing the successor replay. -/
theorem fileReplyCalls {h s w u es tid answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (source : Extra.ChildSource s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [1, 2, 9, 20])
    (step : Engine.step P s (.reply answers) = .next u es) : ChildEngineCalls u := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  constructor
  · intro who _ ref _
    obtain ⟨cur, row, saved⟩ := pendingSyscall_lookup ref
    obtain ⟨_, procs⟩ := mi.procs
    exact (Contracts.Wire.reply_clears_selected_pending mi.seccomp procs.noNotification ready
      (fun c found ran => ChildCases.childReplyHandler inv mi source c found ran)
      (fun cur found ph ran => ChildCases.childReplyExit inv mi cur found ph ran)
      (fun cur found ph ran => ChildCases.childReplyExec inv mi cur found ph ran) step
      ⟨cur, ref.task, row, saved⟩).elim
  · intro who task entry child found waiting image
    have clean := mi.seccomp tid call.task (pendingSyscall_lookup call).2.1
    have ran := step
    simp only [Engine.step, call.selected, Option.isNone_some, Bool.false_and,
      Bool.false_eq_true, ite_false, pending, Engine.replySyscall, Engine.seccompVerdict, clean] at ran
    cases raw : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
    | error why =>
      rw [raw] at ran
      cases why <;> cases ran
    | ok r =>
      rw [raw] at ran
      have result := ChildCases.childReplyHandler inv mi source call pending raw
      have finish := ChildKept.complete result.ready result.kept ran
      obtain ⟨before, hit, keep⟩ := finish.tasks who task found
      have waitBefore := keep.2.2.2.1 entry waiting
      let mid : KernelState := {s with external := r.kernel}
      have sameImage : childExecutable u who = childExecutable mid who :=
        childExecutable_of_task finish.exe found hit keep.1
      by_cases opened : (Engine.syscallNumber call.entry.context).toNat = 2
      · rw [show Engine.syscallNumber call.entry.context = 2 from BitVec.eq_of_toNat_eq opened] at raw
        have tasks := (Files.open_dispatch_tables raw).1
        have was : s.external.task? who = some before := by
          simpa only [KernelData.task?, tasks] using hit
        have exe := (Sub.ChildExec.ReplyFrames.open_exe raw).exe
        have same : childExecutable mid who = childExecutable s who :=
          childExecutable_of_task exe hit was rfl
        exact mi.childCalls.engine.waiting who before entry child was waitBefore
          ((sameImage.trans same).symm.trans image)
      · have closed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at number
          rcases number with n | n | n | n
          all_goals first | contradiction | (rw [n]; decide)
        obtain ⟨handled, _⟩ := Handlers.closed ready mi.sockets (ChildCases.callerTargets mi call)
          (ChildCases.ioctlSite mi call) closed raw
        obtain ⟨old, was, space, _, _, waits, _⟩ := handled.replied.tasks who before hit
        have same : childExecutable mid who = childExecutable s who :=
          childExecutable_of_task handled.replied.exe hit was space
        have oldImage := (sameImage.trans same).symm.trans image
        rcases waits entry waitBefore with oldWait | ⟨saved, selected⟩
        · exact mi.childCalls.engine.waiting who old entry child was oldWait oldImage
        · obtain ⟨ref, _, _, original⟩ := pendingSyscall?_of selected was saved
          exact original ▸ (mi.childCalls.engine.pending who child ref oldImage).1

end ProvableZdr.Gate.Proof.ChildEntry
