import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloAdmitted
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open Extra.EngineReplay

/-- An accepted pending reply before the terminal cut preserves the single launched
thread, its live process, allowed phases, and default signal actions. -/
def SoloReplyPreservesAt (loaded : KernelState) (tid : Tid) (pre : List Edge) (s : KernelState) (ans : List Syscalls.Answer)
    (u : KernelState) (es : List Event) : Prop :=
  ∀ (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    SoloOwners tid s.external → SoloModes s.external → Files.defaultActions s.external →
    AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    s.external.pendingSyscall? tid = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
    Ladder.exitStatus? es = none → SoloOwners tid u.external ∧ SoloModes u.external ∧ Files.defaultActions u.external

/-- Induct over accepted solo decisions. The only handler left is a reply of
the selected thread. The induction supplies its source state and admitted history. -/
theorem soloOwnersAlong {loaded tid launch lim body sys user ports past solo}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports)
    (safe : Llama2c.PrefixSafe loaded tid ports)
    (admitted : AdmittedEdges loaded past solo) (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (pending : ∀ {s ans u es}, (⟨s,.reply ans,u,es⟩ : Edge) ∈ past → ∀ {pre}, SoloReplyPreservesAt loaded tid pre s ans u es) : SoloOwners tid solo.external := by
  have walk {j} (rest : List Edge) (tail : AdmittedEdges j rest solo)
      (included : ∀ e ∈ rest, e ∈ past) (noExit : ∀ e ∈ rest, Ladder.exitStatus? e.events = none) {pre}
      (history : AdmittedEdges loaded pre j) (prior : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
      (held : SoloOwners tid j.external ∧ SoloModes j.external ∧ Files.defaultActions j.external) : SoloOwners tid solo.external := by
    induction rest generalizing j pre with
    | nil => exact (show j = solo from tail) ▸ held.1
    | cons e rest ih =>
      obtain ⟨rfl,step,remaining⟩ := tail
      have allowed := noExit e List.mem_cons_self
      obtain ⟨old,modes,actions⟩ := held
      have cut := (extend_solo_prefix history prior []).1
      simp only [Ladder.trace,List.append_nil] at cut
      have clean : NoHiddenCompletions e.before := cut ▸ (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (pre.map Edge.decision)).completions
      apply ih remaining (fun a m => included a (List.mem_cons_of_mem _ m)) (fun a m => noExit a (List.mem_cons_of_mem _ m))
        ((privconst% ProvableZdr.Gate.TraceProofs.DecisionReplay ProvableZdr.Gate.FrameProofs.append_edges)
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
            · exact ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloOwners.withCurrent) old _,modes,actions⟩
        | reply ans =>
          rw [decision] at step
          have ordinary : tid.toProcessId ≠ .namespaceInit :=
            fun eq => (Nat.ne_of_gt stand.child.1) (congrArg ProcessId.val eq)
          rcases soloReplyCases old modes ordinary clean step allowed with ⟨call,r,found,ran,done_⟩ |
              ⟨t,work,r,sel,row,ex,early,ran,done_⟩
          · have member := included e List.mem_cons_self
            obtain ⟨s,d,u,es⟩ := e
            change d = .reply ans at decision
            subst d
            exact pending member call r old modes actions history prior found ran done_ step allowed
          · exact soloStageReply safe history prior old modes actions clean sel row ex early ran done_
  exact walk past admitted (fun _ m => m) live (pre := []) rfl (by simp) ⟨.atLaunch stand,.atLaunch stand,(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess ProvableZdr.Gate.Proof.Extra.EngineReplay.soloActionsAtLaunch) stand⟩

/-- Every pending reply in a matched solo piece has a selected joint reply with the
same saved registers. Installing an extra schedule cannot create a pending reply. -/
private theorem matchedReplyAt {tid left right seen j begin piece finish s answers u es}
    (matched : EdgeMatch tid left right seen j begin piece finish)
    (clear : NoChildNotification j) (selected : ChildSink.selected tid j = true)
    (member : (⟨s,.reply answers,u,es⟩ : Edge) ∈ piece) (call : KernelData.PendingSyscall s.external tid) :
    j.decision = .reply answers ∧ ∃ ref : KernelData.PendingSyscall j.before.external tid, ref.entry = call.entry := by
  induction matched with
  | schedule | terminal => cases member
  | install _ _ _ ih =>
    rcases List.mem_cons.mp member with eq | later
    · cases eq
    · exact ih later
  | @paired start after events actual same =>
    have eq := List.mem_singleton.mp member
    obtain ⟨rfl,decision,rfl,rfl⟩ := Edge.mk.inj eq
    have picked : (j.before.external.current == some tid ||
        (j.before.external.current.isNone && j.before.external.notifyingChild == some tid.toProcessId)) = true := by
      simpa [ChildSink.selected,← decision] using selected
    have cur : j.before.external.current = some tid := by simpa [clear.1] using picked
    have kernel := same.2.2.2.2.2
    rw [← decision] at kernel
    obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
    have soloPhase : (s.external.task? tid).map Task.phase = some (.syscall call.entry) := by simp [row,phase]
    change (match (j.before.external.task? tid).map Task.phase,(s.external.task? tid).map Task.phase with
      | some (.syscall x), some (.syscall y) | some (.blocked x _), some (.blocked y _) => x = y
      | some (.exiting x), some (.exiting y) => x = y
      | some (.trapped x), some (.trapped y) => x = y
      | _, _ => _) at kernel
    rw [soloPhase] at kernel
    cases found : j.before.external.task? tid with
    | none => simp [found,cur] at kernel
    | some task =>
      cases ph : task.phase <;> simp [found,ph,cur] at kernel
      case syscall saved =>
        obtain ⟨ref,_,_,entry⟩ := pendingSyscall?_of cur found ph
        exact ⟨decision.symm,ref,entry.trans kernel⟩

/-- Retrieve the joint entry for an accepted pending solo reply anywhere in the prefix. -/
theorem matchedPendingReply {tid left right loaded chosen past finish s answers u es}
    (history : MatchedPrefix tid left right loaded chosen past finish)
    (member : (⟨s,.reply answers,u,es⟩ : Edge) ∈ past) (call : KernelData.PendingSyscall s.external tid) :
    ∃ j ∈ chosen, j.decision = .reply answers ∧
      ∃ ref : KernelData.PendingSyscall j.before.external tid, ref.entry = call.entry := by
  induction history with
  | start => cases member
  | snoc before clear selected _ matched ih =>
    rcases List.mem_append.mp member with prior | last
    · obtain ⟨j,inside,entry⟩ := ih prior
      exact ⟨j,List.mem_append_left _ inside,entry⟩
    · exact ⟨_,List.mem_append_right _ List.mem_cons_self,matchedReplyAt matched clear selected last call⟩

/-- A census of just the joint replies in the projection supplies the standalone
thread and process tables. Every argument proof is used at its actual matched reply. -/
theorem soloOwnersOfMatched {b req weights run joint loaded chosen past s}
    (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (pre : ProjectionPrefix run joint loaded chosen past s)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (calls : ∀ j ∈ chosen, ∀ answers, j.decision = .reply answers →
      ∀ ref : KernelData.PendingSyscall j.before.external run.tid,
        Llama2c.argsOk (Engine.syscallNumber ref.entry.context).toNat (Engine.syscallArguments ref.entry.context) = true) :
    SoloOwners run.tid s.external := by
  apply soloOwnersAlong launch.2.1 safe pre.history.admitted live
  intro before answers after events member priorEdges call raw owners modes actions hist prior _ ran done_ step noExit
  obtain ⟨j,inside,decision,ref,entry⟩ := matchedPendingReply pre.history member call
  have ok := calls j inside answers decision ref
  rw [entry] at ok
  have ordinary : run.tid.toProcessId ≠ .namespaceInit :=
    fun eq => (Nat.ne_of_gt launch.2.1.child.1) (congrArg ProcessId.val eq)
  exact soloPendingAllowed safe hist prior ⟨owners,modes,actions⟩ ordinary call ok ran done_ step noExit

end ProvableZdr.Gate.Proof.EngineProjectionCases
