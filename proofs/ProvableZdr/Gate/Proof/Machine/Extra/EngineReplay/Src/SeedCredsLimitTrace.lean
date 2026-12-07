import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsLimitRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitFrame

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

theorem born_rows {pre f tid p} (src : SourceFacts pre f.before)
    (birth : Birth pre f tid p) : Rows f.after tid := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have pc := (src.extra.pendingFork _ _ row phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  apply Row.off
  change Off call.entry.returnPoint.rip.toNat
  rw [pc]; exact off_of_check rfl

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.LimitWords

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

/-- A pending view on an uninterrupted setup walk is a syscall of the selected
child. The scheduler cannot expose a completion of that entry on a peer step. -/
theorem pending_of_setup_view {h s w tid p j r} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (held : Holds rules tid p (.setup j) s) (inside : ¬ Outside s tid)
    (plain : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (at_ : taskResume? s tid = some r) (pending : r.pending = true) :
    ∃ call : KernelData.PendingSyscall s.external tid, s.external.pendingSyscall? tid = some call ∧
      r = entryView call.entry := by
  cases row : s.external.task? tid with
  | none => simp [taskResume?,row] at at_
  | some t =>
    have awake {en} : ChildWaiting t.phase en → False := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.no_wait) plain held inside row
    cases ph : t.phase with
    | syscall en =>
      have selected := (Sub.KfFields.TaskPhases.of_source inv src).pending tid t en row ph
      obtain ⟨call,lookup,_,entry⟩ := pendingSyscall?_of selected row ph
      refine ⟨call,lookup,?_⟩
      rw [entry]
      simpa [taskResume?,row,ph,entryView] using at_.symm
    | interrupted en code => exact (plain t en code row ph).elim
    | blocked en wait => exact (awake (.inl ⟨wait,ph⟩)).elim
    | user =>
      simp only [taskResume?,row,Option.bind_eq_bind,Option.bind_some,ph] at at_
      split at at_ <;> cases at_ <;> cases pending
    | _ => simp [taskResume?,row,ph] at at_ <;> subst r <;> cases pending

/-- If a non-reply edge has a setup child waiting for a syscall on entry,
its only possible effects are a socket event or selecting the current task. -/
theorem nonreply_pending {s u tid d es} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (op : ∀ a, d ≠ .reply a) (step : Engine.step P s d = .next u es) :
    taskResume? u tid = taskResume? s tid ∧ (Edge.mk s d u es).call = none := by
  obtain ⟨current,found,phase⟩ := pendingSyscall_lookup call
  cases d with
  | reply a => exact (op a rfl).elim
  | run i => rw [VM.engine_run_pending i current found phase] at step; contradiction
  | resume id a => rw [VM.engine_resume_pending id a current found phase] at step; contradiction
  | schedule id =>
    by_cases same : id = tid
    · subst id
      obtain ⟨rfl,_⟩ := Procs.schedule_current_identity current step
      exact ⟨rfl,rfl⟩
    · rw [VM.engine_schedule_other_pending current found phase same] at step; contradiction
  | network id evt => exact ⟨(PeerView.network step tid).saved,rfl⟩
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted mi step).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack

/-- The TEST/JS pairs accept zero and reject any errno that these setters can return. -/
def SetterResult (v : BitVec 64) : Prop := v = 0 ∨ v.msb = true

private def Returns (f : SysM (BitVec 64)) : Prop :=
  ∀ {ctx v last}, f.run ctx = .ok (v,last) → SetterResult v

private theorem Returns.zero : Returns (pure 0) := by
  intro ctx v last ran
  cases ran
  exact .inl rfl

private theorem Returns.error (err : Errno) : Returns (pure err.result) := by
  intro ctx v last ran
  cases ran
  exact .inr (ForkHistory.errno_result_msb err)

private theorem Returns.effect (k : KernelData) : Returns (applyEffect (.returning 0 k)) := by
  intro ctx v last ran
  cases ran
  exact .inl rfl

private theorem Returns.stop (e : Stop) : Returns (throw e) :=
  fun ran => by cases ran

private theorem Returns.next {α : Type} {first : SysM α} {rest : α → SysM (BitVec 64)}
    (after_ : ∀ a, Returns (rest a)) : Returns (first >>= rest) := by
  intro ctx v last ran
  obtain ⟨a,_,_,next⟩ := run_bind_ok ran
  exact after_ a next

private theorem Returns.branch {test : Prop} [Decidable test] {yes no : SysM (BitVec 64)}
    (a : Returns yes) (b : Returns no) : Returns (if test then yes else no) := by split <;> assumption

local macro "setter_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible apply Returns.branch
  | with_reducible exact Returns.zero
  | with_reducible exact Returns.error _
  | with_reducible exact Returns.effect _
  | with_reducible exact Returns.stop _
  | with_reducible refine Returns.next (fun _ => ?_)
  | split)

set_option maxHeartbeats 1200000 in
private theorem cred_result (kind : Setresid.Kind) (raw : RawArguments) : Returns (Setresid.execute kind raw) := by
  unfold Setresid.execute
  apply Returns.branch Returns.zero
  refine Returns.next (fun task => ?_)
  refine Returns.next (fun state => ?_)
  cases kind <;> dsimp only <;> repeat' setter_step

set_option maxHeartbeats 1200000 in
private theorem limit_result (args : Prlimit64.Arguments) (zero : args.oldLimit = 0) : Returns (Prlimit64.execute args) := by
  unfold Prlimit64.execute
  simp only [zero,beq_self_eq_true,ite_true]
  apply Returns.branch <;> repeat' setter_step

theorem credential_sign {k raw answers cpu r} (kind : Setresid.Kind)
    (ran : Syscalls.execute k (setresNumber kind) raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ SetterResult v := by
  have lookup : catalog.lookup (setresNumber kind) = some (.returning (Setresid.execute kind)) := by cases kind <;> rfl
  obtain ⟨v,last,_,_,body,out,_⟩ := Files.dispatch_return lookup ran
  exact ⟨v,out,cred_result kind raw body⟩

theorem limit_sign {k raw answers cpu r}
    (zero : (Prlimit64.Arguments.decode raw).oldLimit = 0)
    (input : (Prlimit64.Arguments.decode raw).newLimit ≠ 0 →
      VM.AccessOk k .read (Prlimit64.Arguments.decode raw).newLimit.toNat 16)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ SetterResult v := by
  have lookup : catalog.lookup 302 = some (.returning fun a => growingStacks (Prlimit64.execute (.decode a))) := rfl
  obtain ⟨v,last,_,_,body,out,_⟩ := Files.dispatch_return lookup ran
  obtain ⟨_,first,_⟩ := limit_first_pass _ zero input rfl body
  exact ⟨v,out,limit_result _ zero first⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
