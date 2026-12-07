import ProvableZdr.Gate.Contracts.Attempt.Wait
import ProvableZdr.Gate.Contracts.Reply.RepCredit

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- Kernel execution underlying an observed PID-1 syscall. A resume uses the
held entry and its own actual answer list. An ordinary reply executes the
observed number with the saved arguments and runs syscall completion. -/
inductive ParentDispatch (e : Edge) (c : Call) : Prop
  | reply (answers : List Syscalls.Answer) (ref : KernelData.PendingSyscall e.before.external pid1)
      (r : Syscalls.Result) (decision : e.decision = .reply answers)
      (source : e.before.external.pendingSyscall? pid1 = some ref)
      (nr : c.nr = (Engine.syscallNumber ref.entry.context).toNat)
      (args : c.args = Engine.syscallArguments ref.entry.context)
      (handler : Syscalls.execute e.before.external (Engine.syscallNumber ref.entry.context) c.args answers
        (Engine.cpuInfo P) = .ok r)
      (completed : Engine.completeSyscall P e.before pid1 r = .next e.after e.events)
  | resume (answers : List Syscalls.Answer) (t : Task) (entry : SyscallEntry) (wait : Wait)
      (r : Syscalls.Result) (decision : e.decision = .resume pid1 answers)
      (source : e.before.external.task? pid1 = some t) (blocked : t.phase = .blocked entry wait)
      (nr : c.nr = (Engine.syscallNumber entry.context).toNat)
      (args : c.args = Engine.syscallArguments entry.context)
      (handler : Syscalls.run e.before.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r)
      (kernel : e.after.external = r.kernel) (events : e.events = r.events)

theorem parent_dispatch {h e c w} (inv : Invariant installed h e.before w)
    (seen : e.call = some c) (pid : c.tid = pid1)
    (step : Engine.step P e.before e.decision = .next e.after e.events) : ParentDispatch e c := by
  cases dec : e.decision with
  | reply answers =>
    obtain ⟨ref,saved,nr,args,_⟩ := Attempt.call_reply dec seen
    revert ref saved nr args
    rw [pid]
    intro ref saved nr args
    obtain ⟨t,found,_,_,filters⟩ := inv.endpoint.pid1Process.task
    have same := Option.some.inj ((Attempt.ref_task ref).1.symm.trans found)
    obtain ⟨r,handler,completed⟩ := Attempt.reply_exec saved (same ▸ filters) (dec ▸ step)
    exact .reply answers ref r dec saved nr args (args ▸ handler) completed
  | resume tid answers =>
    obtain ⟨who,t,entry,reason,source,phase,nr,args,_⟩ := Attempt.call_resume dec seen
    obtain rfl := who.symm.trans pid
    have ran : Engine.step P e.before (.resume pid1 answers) = .next e.after e.events := dec ▸ step
    obtain ⟨r,run,_⟩ := Attempt.resume_step_run ran
    obtain ⟨kernel,events⟩ := accepted_resume run ran
    exact .resume answers t entry reason r dec source phase nr args run kernel events
  | _ => simp [Edge.call,dec] at seen

end ProvableZdr.Gate.Contracts.Reply
