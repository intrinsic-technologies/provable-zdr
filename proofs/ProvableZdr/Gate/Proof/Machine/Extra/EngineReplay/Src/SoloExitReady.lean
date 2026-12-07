import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloRobustReplies
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! The standalone readiness of an exiting engine, for the unpaid exit stages.
The joint `ExitReady` does not hold on the standalone side: its release case needs a peer that
still holds resources, and the standalone kernel has none. `SoloExitReady` asks for exactly what
`cleanup_packet`, `soloRelease` and `soloNotifyEnded` consume. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUser.Syscalls

/-- The standalone exiting task is alone, holds no wait, and is ready for its current stage. -/
def SoloExitReady (k : KernelData) (tid : Tid) (t : Task) (work : Task.ExitWork) : Prop :=
  k.tasks.toList = [(tid,t)] ∧ work.wait = none ∧
  match work.stage with
  | .cleanup => work.childTidStore = none ∧ t.robustHead = 0 ∧ Exit.mmShared k tid t = false
  | .release => VM.TerminalFilesQuiet k t.fileTable
  | .notify => t.process ≠ .namespaceInit ∧ ∃ proc, k.process? t.process = some proc

/-- Copy of `soloProcessOfHandlers`, keeping the whole `SoloFacts` at the end of the walk. -/
theorem soloFactsOfHandlers {loaded tid launch lim body sys user ports past solo}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports)
    (safe : Llama2c.PrefixSafe loaded tid ports)
    (admitted : AdmittedEdges loaded past solo) (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (pending : ∀ {pre s ans u es} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
      SoloOwners tid s.external → SoloModes s.external → Files.defaultActions s.external →
      AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
      s.external.pendingSyscall? tid = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
      Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
      Ladder.exitStatus? es = none → SoloOwners tid u.external ∧ SoloModes u.external ∧ Files.defaultActions u.external) :
    SoloFacts tid solo.external := by
  have walk {j} (rest : List Edge) (tail : AdmittedEdges j rest solo)
      (noExit : ∀ e ∈ rest, Ladder.exitStatus? e.events = none) {pre}
      (history : AdmittedEdges loaded pre j) (prior : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
      (held : SoloOwners tid j.external ∧ SoloModes j.external ∧ Files.defaultActions j.external) :
      SoloFacts tid solo.external := by
    induction rest generalizing j pre with
    | nil => exact (show j = solo from tail) ▸ held
    | cons e rest ih =>
      obtain ⟨rfl,step,remaining⟩ := tail
      have allowed := noExit e List.mem_cons_self
      obtain ⟨old,modes,actions⟩ := held
      have cut := (extend_solo_prefix history prior []).1
      simp only [Ladder.trace,List.append_nil] at cut
      have clean : NoHiddenCompletions e.before := cut ▸ (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (pre.map Edge.decision)).completions
      apply ih remaining (fun a m => noExit a (List.mem_cons_of_mem _ m))
        (Src.Copies.append_edges
          history (show AdmittedEdges e.before [e] e.after from ⟨rfl,step,rfl⟩))
      · intro x member
        rcases List.mem_append.mp member with before | last
        · exact prior x before
        · exact List.mem_singleton.mp last ▸ allowed
      · cases decision : e.decision with
        | network id ev =>
          rw [decision] at step
          exact ⟨old.network step,modes.network step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩
        | trigger id ans =>
          rw [decision] at step
          exact ⟨old.trigger step,modes.trigger step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid =>
          rw [decision] at step
          exact ⟨old.reap step,modes.reapStep step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩
        | run i =>
          rw [decision] at step
          obtain ⟨edits,owners⟩ := soloRunEdits stand safe history prior old actions step allowed
          exact ⟨owners,modes.edits edits,(Files.MetaKept.run actions step).actions actions⟩
        | resume id ans =>
          rw [decision,noSoloResume safe history prior] at step
          contradiction
        | schedule id =>
          rw [decision] at step
          cases atTask : e.before.external.task? id with
          | none => rw [VM.engine_schedule_absent atTask] at step; contradiction
          | some t =>
            cases (old.owner _ _ atTask).1
            rcases (soloSchedule old modes clean step).1 with eq | eq <;> rw [eq]
            · exact ⟨old,modes,actions⟩
            · exact ⟨⟨old.owner,old.group⟩,modes,actions⟩
        | reply ans =>
          rw [decision] at step
          have ordinary : tid.toProcessId ≠ .namespaceInit :=
            fun eq => (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
          rcases soloReplyCases old modes ordinary clean step allowed with ⟨call,r,found,ran,done_⟩ |
              ⟨t,work,r,sel,row,ex,early,ran,done_⟩
          · exact pending call r old modes actions history prior found ran done_ step allowed
          · exact soloStageReply safe history prior old modes actions clean sel row ex early ran done_
  exact walk past admitted live (pre := []) rfl (by simp)
    ⟨.atLaunch stand,.atLaunch stand,
      Src.Copies.soloActionsAtLaunch stand⟩

/-- `SoloFacts` along an archived standalone prefix that has not published its exit. -/
theorem soloFactsAtPrefix {b req weights run loaded past s}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none) :
    SoloFacts run.tid s.external := by
  have psafe : Llama2c.PrefixSafe loaded run.tid soloPorts := safe _ _ _ _ _ _ _ _ launch.2.1
  have ordinary : run.tid.toProcessId ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg ProcessId.val eq)
  apply soloFactsOfHandlers launch.2.1 psafe history prior
  intro pre s ans u es call r owners modes actions hist before _ ran done_ step noExit
  have ok := (pending_at_prefix launch.2.1 hist before call).1
  exact soloPendingAllowed psafe hist before ⟨owners,modes,actions⟩ ordinary call ok ran done_ step noExit

/-- An exiting standalone engine on an admitted prefix without its exit is ready for its stage. -/
theorem soloExitReady {b req weights run loaded past s st work}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (history : AdmittedEdges loaded past s) (prior : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (found : s.external.task? run.tid = some st) (phase : st.phase = .exiting work) :
    SoloExitReady s.external run.tid st work := by
  obtain ⟨owners,modes,_⟩ := soloFactsAtPrefix launch safe history prior
  have one := owners.singleton found
  have noWait : work.wait = none := by simpa only [phase,SoloMode] using modes run.tid st found
  refine ⟨one,noWait,?_⟩
  cases stage : work.stage
  · obtain ⟨robust,store⟩ := (soloRobustAtPrefixOf launch safe history prior).rows run.tid st found
    refine ⟨store work (by simp [Task.exitWork,phase]),robust,?_⟩
    simp [Exit.mmShared,one]
  · exact soloTerminalFiles (safe _ _ _ _ _ _ _ _ launch.2.1) history prior found
  · have own := (owners.owner _ _ found).2
    refine ⟨?_,?_⟩
    · rw [own]
      exact fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg ProcessId.val eq)
    · obtain ⟨p,group,_⟩ := owners.group st found
      exact ⟨p,own ▸ group⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
