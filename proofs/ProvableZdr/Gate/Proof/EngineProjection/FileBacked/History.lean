import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Live
import ProvableZdr.Gate.Proof.EngineProjection.RunHistory
import ProvableZdr.Gate.Proof.EngineProjection.LaunchImage
import ProvableZdr.Gate.Proof.EngineProjection.EngineWindow
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.EngineReplay

/-- The remaining syscall obligation is local to an accepted, live reply. -/
def PendingLayout (loaded : KernelState) (tid : Tid) : Prop :=
  ∀ {s ans u es pre} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    SoloFacts tid s.external → AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    Llama2c.argsOk (Engine.syscallNumber call.entry.context).toNat (Engine.syscallArguments call.entry.context) = true →
    KernelLayout s.external → s.external.pendingSyscall? tid = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    Engine.completeSyscall P s tid r = .next u es → Engine.step P s (.reply ans) = .next u es →
    Ladder.exitStatus? es = none → LiveLayout tid u.external

theorem layoutAlong {loaded tid launch lim body sys user ports past solo}
    (stand : Llama2c.LaunchFor engineElf loaded tid launch lim body sys user ports)
    (safe : Llama2c.PrefixSafe loaded tid ports) (init : KernelLayout loaded.external)
    (admitted : AdmittedEdges loaded past solo) (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (census : ∀ {s ans u es}, (⟨s,.reply ans,u,es⟩ : Edge) ∈ past →
      ∀ call : KernelData.PendingSyscall s.external tid,
      Llama2c.argsOk (Engine.syscallNumber call.entry.context).toNat (Engine.syscallArguments call.entry.context) = true)
    (pending : PendingLayout loaded tid) : LiveLayout tid solo.external := by
  have walk {j} (rest : List Edge) (tail : AdmittedEdges j rest solo)
      (included : ∀ e ∈ rest, e ∈ past) (noExit : ∀ e ∈ rest, Ladder.exitStatus? e.events = none) {pre}
      (history : AdmittedEdges loaded pre j) (prior : ∀ e ∈ pre, Ladder.exitStatus? e.events = none)
      (held : LiveLayout tid j.external ∧ SoloFacts tid j.external) : LiveLayout tid solo.external := by
    induction rest generalizing j pre with
    | nil => exact (show j = solo from tail) ▸ held.1
    | cons e rest ih =>
      obtain ⟨rfl,step,remaining⟩ := tail
      have allowed := noExit e List.mem_cons_self
      obtain ⟨layout,old,modes,actions⟩ := held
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
          exact ⟨layout.network step,old.network step,modes.network step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩
        | trigger id ans =>
          rw [decision] at step
          exact ⟨layout.trigger step,old.trigger step,modes.trigger step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid =>
          rw [decision] at step
          exact ⟨layout.reap step,old.reap step,modes.reapStep step,(Files.MetaKept.nontask (by rfl) step).actions actions⟩
        | run i =>
          rw [decision] at step
          obtain ⟨edits,owners⟩ := soloRunEdits stand safe history prior old actions step allowed
          exact ⟨layout.run old step edits,owners,modes.edits edits,(Files.MetaKept.run actions step).actions actions⟩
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
            · exact ⟨layout,old,modes,actions⟩
            · exact ⟨layout,(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloOwners.withCurrent) old _,modes,actions⟩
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
            have ok := census member call
            have active := layout call.task (TaskAt.lookup call.toTaskAt) (by
              obtain ⟨_,_,phase⟩ := pendingSyscall_lookup call
              simp [phase])
            exact ⟨pending call r ⟨old,modes,actions⟩ history prior ok active found ran done_ step allowed,
              soloPendingAllowed safe history prior ⟨old,modes,actions⟩ ordinary call ok ran done_ step allowed⟩
          · exact ⟨stageLive safe history prior old modes clean sel row ex early ran done_,
              soloStageReply safe history prior old modes actions clean sel row ex early ran done_⟩
  exact walk past admitted (fun _ m => m) live (pre := []) rfl (by simp) ⟨init.live,.atLaunch stand,.atLaunch stand,(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess ProvableZdr.Gate.Proof.Extra.EngineReplay.soloActionsAtLaunch) stand⟩

/-- Combine the matched census, solo induction and exact PTE view at the joint pending call. -/
theorem fromRecord {h s w i q run joint b req weights loaded past solo}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (matched : ProjectionPrefix run joint loaded run.steps past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none) (source : NextSource run past s solo)
    (call : KernelData.PendingSyscall s.external run.tid) (preserves : PendingLayout loaded run.tid) :
    Backed (LinuxUserProofs.Memory.space s.external) := by
  apply pendingOfLive source call
  apply layoutAlong launch.2.1 safe (kernelAtLaunch launch) matched.history.admitted live _ preserves
  intro before answers after es member other
  obtain ⟨edge,inside,_,ref,entry⟩ := matchedPendingReply matched.history member other
  have ok := recordedEntryArgsWith inv src rec cur (TaskAt.lookup call.toTaskAt) (fun old facts off active step _ => by
    rintro (outside | ⟨_,rfl,rfl⟩)
    · exact Sub.ExecIsolation.OutsideFrame.outsideKept_of Sub.ChildExec.ReplyFrames.replyTaskFrame_closed
        Sub.ChildExec.ExitFrames.exitFrame old facts off active step outside
    · exact fun _ _ => .inl (launchImage launch rec.started)) inside ref
  simpa only [entry] using ok

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
