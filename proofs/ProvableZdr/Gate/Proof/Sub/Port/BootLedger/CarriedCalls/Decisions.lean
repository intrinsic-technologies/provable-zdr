import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.CarriedCalls.Common
import ProvableZdr.Gate.Contracts.Wire.Nonrun
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.Proof.Machine.Child
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Boot ledger: the decisions at a carried PID-1 call

While PID 1 is the only task and carries a call, an accepted edge that is not its own instruction
is one of: a no-op schedule of PID 1 (`u = s`), a network event, the reply to its pending call,
or the resume of its blocked call. A run, an external reap and a trigger are rejected. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Machine CallSetup

/-- The decisions an edge at a carried PID-1 call can take. -/
inductive CarriedTurn (s : KernelState) (task : Task) (entry : SyscallEntry) :
    Decision → KernelState → List Event → Prop where
  | stutter : s.external.current = some pid1 → task.phase = .syscall entry →
      CarriedTurn s task entry (.schedule pid1) s []
  | network {id event u es} : CarriedTurn s task entry (.network id event) u es
  | reply {answers u es} (call : KernelData.PendingSyscall s.external pid1) :
      s.external.current = some pid1 → s.external.pendingSyscall? pid1 = some call →
      call.task = task → call.entry = entry → task.phase = .syscall entry →
      CarriedTurn s task entry (.reply answers) u es
  | resume {answers u es} (wait : Wait) : task.phase = .blocked entry wait →
      s.external.current ≠ some pid1 → CarriedTurn s task entry (.resume pid1 answers) u es

theorem carried_turn {h s w d u es task entry} (k : Carried h s w d u es task entry) :
    CarriedTurn s task entry d u es := by
  have only := k.st.only
  have mi := k.parts.machine
  have note : s.external.notifyingChild = none := by
    obtain ⟨_, facts⟩ := mi.procs
    exact facts.noNotification
  have noInt : ∀ e c, task.phase ≠ .interrupted e c := by
    intro e c ph
    have saved := mi.pid1Ctx.2 task k.found
    rw [ph] at saved
    exact saved.elim
  have step := k.step
  cases d with
  | run i =>
    exfalso
    cases cur : s.external.current with
    | none => simp [Engine.step, cur, note] at step
    | some tid =>
      cases ex : s.external.userExecution? tid with
      | none => simp [Engine.step, cur, ex] at step
      | some ref =>
        have look := TaskAt.lookup ref.toTaskAt
        obtain rfl := only tid _ look
        rw [k.found] at look
        obtain rfl := Option.some.inj look
        have user := ref.user
        rcases k.carries with ph | ⟨wt, ph⟩ | ⟨c, ph⟩ <;>
          simp [ph, Task.Phase.isUser] at user
  | schedule tid =>
    by_cases same : tid = pid1
    · subst same
      obtain ⟨ref, atTarget, which⟩ := taskAt?_of_task? k.found
      rcases k.carries with ph | ⟨wt, ph⟩ | ⟨c, ph⟩
      · by_cases cur : s.external.current = some pid1
        · have run : Engine.step P s (.schedule pid1) = .next s [] := by
            simp [Engine.step, Engine.schedule, cur, atTarget, which, ph]
          obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans run)
          exact .stutter cur ph
        · exfalso
          have cur' : s.external.current = none ∨ ∃ t, t ≠ pid1 ∧ s.external.current = some t := by
            cases c : s.external.current with
            | none => exact .inl rfl
            | some t => exact .inr ⟨t, fun e => cur (e ▸ c), rfl⟩
          rcases cur' with c | ⟨t, ne, c⟩
          · simp [Engine.step, Engine.schedule, c, note, atTarget, which, ph, Id.run] at step
          · have ne' : (some t == some pid1) = false := by simp [ne]
            simp [Engine.step, Engine.schedule, c, ne', atTarget, which, ph, Id.run] at step
            all_goals (repeat' split at step) <;> simp_all
      · exfalso
        obtain ⟨parent,ht,group,_,_⟩ := k.inv.endpoint.pid1Process.task
        cases Option.some.inj (ht.symm.trans k.found)
        obtain ⟨proc,hg,alive,_⟩ := k.inv.endpoint.pid1Process.group
        have noExit : (s.external.process? task.process).bind (·.groupExit) = none := by
          rw [group,hg]; exact alive
        by_cases cur : s.external.current = some pid1
        · simp [Engine.step,Engine.schedule,atTarget,which,ph,cur,Id.run,Pure.pure] at step
        · cases c : s.external.current with
          | none => simp [Engine.step,Engine.schedule,atTarget,which,ph,c,note,noExit,Id.run,Pure.pure] at step
          | some t => simp [Engine.step,Engine.schedule,atTarget,which,ph,c,noExit,Id.run,Pure.pure] at step
      · exact (noInt _ _ ph).elim
    · exfalso
      have absent : s.external.task? tid = none := by
        cases f : s.external.task? tid with
        | none => rfl
        | some t => exact (same (only tid t f)).elim
      have none' : s.external.taskAt? tid = none := by
        simp [KernelData.taskAt?, absent]
      cases cur : s.external.current with
      | none => simp [Engine.step, Engine.schedule, cur, note, none', Id.run] at step
      | some c => simp [Engine.step, Engine.schedule, cur, none', Id.run] at step
  | reply answers =>
    cases cur : s.external.current with
    | none => simp [Engine.step, cur, note] at step
    | some tid =>
      cases pend : s.external.pendingSyscall? tid with
      | none =>
        exfalso
        have tnone : (s.external.task? tid).map (fun t : Task => t.phase) = none ∨
            (s.external.task? tid).map (fun t : Task => t.phase) = some task.phase := by
          cases f : s.external.task? tid with
          | none => exact .inl rfl
          | some t =>
            obtain rfl := only tid t f
            rw [k.found] at f
            cases f
            exact .inr rfl
        rcases tnone with tn | tn <;>
          rcases k.carries with ph | ⟨wt, ph⟩ | ⟨c, ph⟩ <;>
          simp [Engine.step, cur, note, pend, tn, ph] at step
      | some call =>
        obtain ⟨_, look, ph⟩ := pendingSyscall_lookup call
        obtain rfl := only tid _ look
        rw [k.found] at look
        obtain rfl := Option.some.inj look
        have e : call.entry = entry := by
          rcases k.carries with ph' | ⟨wt, ph'⟩ | ⟨c, ph'⟩ <;> rw [ph] at ph' <;> cases ph'
          rfl
        exact .reply call cur pend rfl e (e ▸ ph)
  | resume tid answers =>
    obtain ⟨t, entry', wait, look, ph, off⟩ := Files.resumed_blocked_task step
    obtain rfl := only tid t look
    rw [k.found] at look
    obtain rfl := Option.some.inj look
    have e : entry' = entry := Carries.unique (.inr (.inl ⟨wait, ph⟩)) k.carries
    subst e
    exact .resume wait ph off
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (Pid1Phase.reapExternal k.inv mi step).elim
  | trigger file answers => exact (Pid1Phase.trigger k.inv mi step).elim
  | network id event => exact .network

end ProvableZdr.Gate.Proof.Boot
