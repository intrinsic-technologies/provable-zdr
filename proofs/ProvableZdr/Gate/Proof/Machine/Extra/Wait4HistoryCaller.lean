import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryReply
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryRetry
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs

def CompletedWait4 (e : Edge) : Prop :=
  ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 61 ∧ c.result.isSome = true

theorem wait4_release_resume {h s u tidTask entry answers es}
    (stop : KernelStop h s) (mi : MachineInv s) (found : s.external.task? pid1 = some tidTask)
    (saved : entryOf tidTask.phase = some entry) (number : Engine.syscallNumber entry.context = 61)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    {next} (now : u.external.task? pid1 = some next) (released : entryOf next.phase = none) :
    CompletedWait4 ⟨s,.resume pid1 answers,u,es⟩ := by
  obtain ⟨_,_,_,en,wait,_,_,row,phase,_⟩ := (KernelFrame.resume mi step).trace
  cases Option.some.inj (row.symm.trans found)
  rw [phase] at saved
  cases saved
  obtain ⟨target,addr,usage,rfl⟩ := stop.child_of_blocked_wait4 row phase number
  rcases wait4_resume_phase mi row phase step now with ⟨ctx,parked⟩ | ⟨e,code,interrupted⟩ | ⟨e,blocked⟩
  · refine ⟨⟨pid1,61,Engine.syscallArguments entry.context,some (ctx.get .rax).toInt⟩,?_,rfl,rfl,rfl⟩
    simp [Edge.call,row,phase,number,now,parked,pure,bind,Option.bind]
  · rw [interrupted] at released; cases released
  · rw [blocked] at released; cases released

theorem wait4_release_pending {s u d es t entry} (mi : MachineInv s)
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .syscall entry) (number : Engine.syscallNumber entry.context = 61)
    (step : Engine.step P s d = .next u es)
    {next} (now : u.external.task? pid1 = some next) (released : entryOf next.phase = none) :
    CompletedWait4 ⟨s,d,u,es⟩ := by
  by_cases reply : ∃ a, d = .reply a
  · obtain ⟨answers,rfl⟩ := reply
    obtain ⟨call,pend,old,issued⟩ := pendingSyscall?_of current found phase
    obtain ⟨r,ran,done_⟩ := Contracts.Attempt.reply_exec pend (old ▸ mi.seccomp _ _ found) step
    rcases wait4_reply_phase mi call (issued ▸ number) ran done_ now with user | ⟨e,_,_,_,blocked,_⟩
    · refine ⟨⟨pid1,61,Engine.syscallArguments entry.context,some ((Machine.ThreadContext.capture u).get .rax).toInt⟩,
        ?_,rfl,rfl,rfl⟩
      simp [Edge.call,current,pend,issued,number,now,user,pure,bind,Option.bind]
    · rw [blocked] at released; cases released
  · obtain ⟨_,unchanged,_⟩ := CallSetup.pending_nonreply_frame current found phase
      (fun a eq => reply ⟨a,eq⟩) step
    cases Option.some.inj (now.symm.trans unchanged)
    rw [phase] at released; cases released

end ProvableZdr.Gate.Proof.Extra.KernelStop
