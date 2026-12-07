import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloProcess
import ProvableZdr.Gate.Proof.Files.Return

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

/-- The kernel facts carried from one admitted standalone decision to the next. -/
abbrev SoloFacts (tid : Tid) (k : KernelData) := SoloOwners tid k ∧ SoloModes k ∧ Files.defaultActions k

private theorem SoloFacts.modify {tid k} (h : SoloFacts tid k) (id : Tid) (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (mode : ∀ t, SoloMode t.phase → SoloMode (f t).phase) :
    SoloFacts tid (k.modifyTask id f) := ⟨h.1.modifyTask _ _ proc,h.2.1.modify _ _ mode,h.2.2⟩

theorem SoloFacts.set {tid k id t} (h : SoloFacts tid k) (row : k.task? id = some t)
    (v : Task) (proc : v.process = t.process) (mode : SoloMode v.phase) : SoloFacts tid (k.setTask id v) := by
  refine ⟨h.1.frame ?_ rfl,h.2.1.set id v mode,h.2.2⟩
  intro who
  rw [task?_setTask]
  split
  · subst who
    simp only [row,Option.map_some,proc]
  · rfl

private theorem SoloFacts.group {tid k} (h : SoloFacts tid k) (pid : ProcessId) (f : Process → Process)
    (lead : ∀ p, (f p).leaderExitStatus = p.leaderExitStatus) (act : ∀ p, (f p).signalActions = p.signalActions) :
    SoloFacts tid (k.modifyProcess pid f) :=
  ⟨h.1.modifyProcess _ _ lead,h.2.1,(Files.MetaKept.modifyProcess k pid f act).actions h.2.2⟩

private theorem SoloFacts.memory {tid k u} (h : SoloFacts tid k) (memory : Procs.MemoryFrame k u) : SoloFacts tid u := by
  cases memory
  exact ⟨⟨h.1.owner,h.1.group⟩,h.2.1,h.2.2⟩

/-- The return to user space can refresh the rseq page and clear a task flag.
The writes and both possible task edits preserve the owning group and phase. -/
theorem soloRefresh {s u tid es out} (old : SoloFacts tid s.external)
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) : SoloFacts tid u.external ∧ out = es := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error err => rw [ran] at step; cases err <;> contradiction
  | ok k =>
    rw [ran] at step
    cases step
    refine ⟨?_,rfl⟩
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · let R := fun k u => SoloFacts tid k → SoloFacts tid u
      exact Files.refresh_relation R (fun _ => id) (fun a b => b ∘ a)
        (fun copied base => base.memory (Procs.MemoryFrame.copy copied))
        (fun k t base => base.modify t Rseq.clear (fun _ => rfl) (fun _ ok => ok))
        (fun k t base => base.modify t _ (fun _ => rfl) (fun _ ok => ok)) ran old
    · cases ran; exact old

/-- At normal syscall return the selected thread has regained user mode and
releasing its held descriptors cannot publish a TCP close. -/
structure SoloReturning (tid : Tid) (k : KernelData) : Prop where
  facts : SoloFacts tid k
  active : ∃ t, k.task? tid = some t ∧ t.phase = .user ∧ VM.TerminalFilesQuiet k t.fileTable

private theorem SoloReturning.modify {tid k} (h : SoloReturning tid k) (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (phase : ∀ t, (f t).phase = t.phase)
    (table : ∀ t, (f t).fileTable = t.fileTable) : SoloReturning tid (k.modifyTask tid f) := by
  obtain ⟨t,found,active,files⟩ := h.active
  refine ⟨h.facts.modify _ _ proc (fun t ok => phase t ▸ ok),f t,?_,(phase t).trans active,?_⟩
  · rw [task?_modifyTask,ite_eq_left rfl,found]; rfl
  · rw [table]; exact files

private theorem SoloReturning.dequeue {tid k t} (h : SoloReturning tid k) (row : k.task? tid = some t)
    (info : Signal.Info) : SoloReturning tid (Files.dequeueSignal k tid t info) := by
  obtain ⟨before,fr,active,files⟩ := h.active
  cases Option.some.inj (fr.symm.trans row)
  unfold Files.dequeueSignal
  split
  · refine SoloReturning.modify ?_ _ ?_ ?_ ?_
    all_goals try exact fun _ => rfl
    let next := {t with pendingSignals := t.pendingSignals.erase info}
    exact ⟨h.facts.set row next rfl (by simp [next,active,SoloMode]),next,
      by rw [task?_setTask,ite_eq_left rfl],active,files⟩
  · refine SoloReturning.modify ?_ _ ?_ ?_ ?_
    all_goals try exact fun _ => rfl
    exact ⟨h.facts.group _ _ (fun _ => rfl) (fun _ => rfl),t,row,active,files⟩

/-- In a live decision a fatal signal's slow path stages the last thread.
Its inline path always appends an exit, including when the group was already committed. -/
private theorem soloKill {tid s u es out status} (h : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s tid.toProcessId status es false = .next u out) :
    SoloFacts tid u.external := by
  obtain ⟨t,row,user,files⟩ := h.active
  obtain ⟨proc,group,_⟩ := h.facts.1.group t row
  have pid := (h.facts.1.owner _ _ row).2
  have belongs : (tid,t) ∈ s.external.threadsInOrder tid.toProcessId := by
    simp [KernelData.threadsInOrder,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,pid]
  have edge : (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal tid.toProcessId status) with
      | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
      | .error err => .ofStop .unsupportedForm err) = .next u out := step
  by_cases work : t.robustHead ≠ 0 ∨ t.clearChildTid ≠ 0
  · have raw := fatalWithCleanup status group belongs work ordinary
    rw [raw] at edge
    cases edge
    refine ⟨h.facts.1.staged _ _ _ _,h.facts.2.1.staged _ _ _ _ ?_,?_⟩
    · intro p listed
      simp only [KernelData.threadsInOrder,List.mem_mergeSort,List.mem_filter] at listed
      have ok := h.facts.2.1 p.1 p.2 (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed.1)
      cases ph : p.2.phase <;> simp only [SoloMode,ph] at ok <;> simp [Task.heldWait,ph,ok] <;> contradiction
    · exact (Files.MetaWalk.Yields.runOutcome (Files.MetaWalk.Yields.exitFatal _ _) raw).1.actions h.facts.2.2
  · have zero : t.robustHead = 0 := Classical.byContradiction (fun bad => work (.inl bad))
    have clear : t.clearChildTid = 0 := Classical.byContradiction (fun bad => work (.inr bad))
    cases raw : Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal tid.toProcessId status) with
    | error err => rw [raw] at edge; cases err <;> contradiction
    | ok r =>
      have events := inlineFatalReports status row (h.facts.1.singleton row) (.inl user)
        (pid ▸ group) (pid ▸ ordinary) zero clear files (pid ▸ raw)
      simp only [raw,events] at edge
      cases edge
      simp only [Ladder.exitStatus?,List.findSome?_append,List.findSome?_cons] at live
      cases h : es.findSome? (fun | .exit _ st => some st | _ => none) <;> simp at live

private theorem soloScan {tid s u es out} (fuel : Nat) (old : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es none {} = .next u out) : SoloFacts tid u.external := by
  have finish {s : KernelState} (h : SoloReturning tid s.external)
      (r : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
        {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
          s.external.modifyTask tid fun t => {t with sharedSignalWake := false} else s.external}
        es none = .next u out) : SoloFacts tid u.external := by
    split at r <;> rw [KernelFrame.finish_external r]
    · exact h.facts.modify _ _ (fun _ => rfl) (fun _ ok => ok)
    · exact h.facts
  induction fuel generalizing s with
  | zero => rw [Engine.deliverSignalsUpTo] at ran; exact finish old ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish old ran
    rename_i task row
    split at ran <;> try exact finish old ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc found
    let k := Files.dequeueSignal s.external tid task info
    have after := old.dequeue row info
    have retry (next : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es none {} = .next u out) :=
      ih after next
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have disposition : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases old.facts.2.2 _ _ found _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores,ignored] at notIgnored
      simp only [disposition,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) = Step.Result.next u out at ran
      split at ran
      · exact retry ran
      · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        rename_i core
        have pid := (old.facts.1.owner _ _ row).2
        apply soloKill (s := {s with external := k}) (es := es) (status := .killed info.number core) after ordinary live
        rw [← pid]
        exact ran

/-- An accepted signal scan after a normal return preserves the standalone
thread's process. Default-fatal delivery may leave the group queued for cleanup. -/
theorem soloDeliver {tid s u es out} (old : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignals P s tid es = .next u out) : SoloFacts tid u.external := by
  have keep (res : Step.Result) (run : Rseq.onUserReturn tid res = .next u out)
      (pre : ∀ v ev, res = .next v ev → Ladder.exitStatus? ev = none → SoloFacts tid v.external) :
      SoloFacts tid u.external := by
    cases res with
    | next v events =>
      have same : out = events := by
        cases refresh : Rseq.refreshIfNotified v.external tid with
        | error err => cases err <;> simp [Rseq.onUserReturn,refresh,Step.Result.ofStop] at run
        | ok k => simp only [Rseq.onUserReturn,refresh,Step.Result.next.injEq] at run; exact run.2.symm
      exact (soloRefresh (pre v events rfl (same ▸ live)) run).1
    | _ => cases run
  unfold Engine.deliverSignals at ran
  apply keep _ ran
  intro v events result allowed
  obtain ⟨task,row,_⟩ := old.active
  simp only [row] at result
  split at result
  · exact soloScan _ old ordinary allowed result
  · rw [KernelFrame.finish_external result]; exact old.facts

/-- Returning from the raw handler installs the saved entry, scans pending
signals, then refreshes rseq. Only the raw kernel's tables are needed here. -/
theorem soloCompleteReturn {s u tid} {r : Syscalls.Result} {value es} (ordinary : tid.toProcessId ≠ .namespaceInit)
    (raw : SoloFacts tid r.kernel)
    (files : ∀ c : KernelData.PendingSyscall r.kernel tid, VM.TerminalFilesQuiet r.kernel c.task.fileTable)
    (returned : r.outcome = .returns value) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloFacts tid u.external := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,returned] at step
  split at step <;> try contradiction
  split at step
  · have gaps : ∀ (c : Prop) [Decidable c] (a b),
        (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
      intro c _ a b
      split <;> nofun
    exact (gaps _ _ _ step).elim
  cases caller : r.kernel.pendingSyscall? tid with
  | none => simp only [caller] at step; contradiction
  | some c =>
    simp only [caller] at step
    let resumed := Engine.resumeSyscall {s with external := r.kernel} c (Engine.returnFromSyscall c.entry value)
    apply soloDeliver (s := resumed) (es := r.events) _ ordinary live step
    have updated := raw.set (TaskAt.lookup c.toTaskAt) {c.task with phase := .user} rfl trivial
    refine ⟨updated,{c.task with phase := .user},?_,rfl,files c⟩
    change (r.kernel.setTask tid _).task? tid = _
    rw [task?_setTask,ite_eq_left rfl]

end ProvableZdr.Gate.Proof.Extra.EngineReplay
