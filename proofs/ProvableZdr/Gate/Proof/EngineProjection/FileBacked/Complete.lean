import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Live
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloTransfer

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.EngineReplay

/-- The signal scan can change task state while retaining its address-space identifier. -/
private def scanView (tid : Tid) (k : KernelData) := (memoryTables k,(k.task? tid).map Task.space)

private theorem viewModify (tid who : Tid) (k : KernelData) (f : Task → Task)
    (same : ∀ t, (f t).space = t.space) : scanView tid (k.modifyTask who f) = scanView tid k := by
  refine Prod.ext ?_ ?_
  · rfl
  change ((k.modifyTask who f).task? tid).map Task.space = _
  rw [task?_modifyTask]
  split
  · rename_i eq
    subst who
    simp [Option.map_map,Function.comp_def,same,scanView]
  · rfl

/-- Rseq may change a physical page. The region table and the task's space stay observable. -/
def regionView (tid : Tid) (id : AddressSpaceId) (k : KernelData) :=
  ((k.task? tid).map Task.space,(k.space? id).map AddressSpace.regions)

def ReturnMeta (tid : Tid) (k u : KernelData) : Prop :=
  (KernelLayout k → KernelLayout u) ∧ ∀ id, regionView tid id u = regionView tid id k

private theorem ReturnMeta.trans {tid k u v} (a : ReturnMeta tid k u) (b : ReturnMeta tid u v) : ReturnMeta tid k v :=
  ⟨b.1 ∘ a.1,fun id => (b.2 id).trans (a.2 id)⟩

private theorem ReturnMeta.scan {tid k u} (eq : scanView tid u = scanView tid k) : ReturnMeta tid k u := by
  refine ⟨fun h => h.of_spaces (congrArg Prod.fst eq),fun id => Prod.ext (congrArg Prod.snd eq) ?_⟩
  simp only [regionView,KernelData.space?,show u.spaces = k.spaces from congrArg (fun p => p.1.1) eq]

private theorem ReturnMeta.store (tid : Tid) {k u} (edits : KernelFrame.StoreEdits k u) : ReturnMeta tid k u := by
  induction edits with
  | refl | backing => exact .scan rfl
  | page copied =>
    refine ⟨fun h => h.copyPage copied,?_⟩
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,Option.some.injEq] at copied
    obtain ⟨sp,hit,⟨m,b⟩,made,rfl⟩ := copied
    intro id
    refine Prod.ext ?_ ?_
    · rfl
    dsimp only [regionView]
    rw [Sub.KfFields.SpaceValid.SpacesValid.space?_modifySpace]
    split
    · rename_i eq
      subst id
      simp only [Option.map_map,Function.comp_def,KernelData.space?,AddressSpace.setPage]
    · rfl
  | trans _ _ a b => exact a.trans b

private theorem killSpaces {tid s u es out status} (h : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s tid.toProcessId status es false = .next u out) :
    scanView tid u.external = scanView tid s.external := by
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
    apply Prod.ext (storedTables (KernelFrame.Stored.groupExit ..))
    have one := h.facts.1.singleton row
    have members : s.external.threadsInOrder tid.toProcessId = [(tid,t)] := by simp [KernelData.threadsInOrder,one,pid]
    have marked := (soloGroupStart row one (.inl user) (pid ▸ group) status).1
    change ((VM.startGroupExitMembers _ _ _ _ _).task? tid).map Task.space = (s.external.task? tid).map Task.space
    rw [members,←pid]
    rw [show (VM.startGroupExitMembers _ _ _ _ _).task? tid = _ from marked,row]; rfl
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

private theorem scanSpaces {tid s u es out} (fuel : Nat) (old : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es none {} = .next u out) : scanView tid u.external = scanView tid s.external := by
  have finish {s : KernelState} (h : SoloReturning tid s.external)
      (r : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
        {s with external := if (s.external.task? tid).any (·.sharedSignalWake) then
          s.external.modifyTask tid fun t => {t with sharedSignalWake := false} else s.external}
        es none = .next u out) : scanView tid u.external = scanView tid s.external := by
    split at r <;> rw [KernelFrame.finish_external r] <;> first | rfl | exact viewModify _ _ _ _ (fun _ => rfl)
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
    have eq : scanView tid k = scanView tid s.external := by
      unfold k Files.dequeueSignal
      split
      · apply Eq.trans (b := scanView tid (s.external.setTask tid {task with pendingSignals := task.pendingSignals.erase info}))
        · apply viewModify; intro _; rfl
        · refine Prod.ext ?_ ?_
          · rfl
          change ((s.external.setTask tid _).task? tid).map Task.space = _
          rw [task?_setTask,ite_eq_left rfl]
          change some task.space = (s.external.task? tid).map Task.space
          rw [row]; rfl
      · apply Eq.trans (b := scanView tid (s.external.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}))
        · apply viewModify; intro _; rfl
        · rfl
    have after := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloReturn
      ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloReturning.dequeue) old row info
    have retry (next : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es none {} = .next u out) :=
      (ih after next).trans eq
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
        apply Eq.trans _ eq
        apply killSpaces (s := {s with external := k}) (es := es) (status := .killed info.number core) after ordinary live
        rw [← pid]
        exact ran

/-- A default signal scan can stage exit work, preserving the page tables.
The final rseq refresh can copy pages of the resumed task. -/
private theorem deliverMeta {tid s u es out} (old : SoloReturning tid s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit)
    (live : Ladder.exitStatus? out = none) (ran : Engine.deliverSignals P s tid es = .next u out) :
    ReturnMeta tid s.external u.external := by
  have keep (res : Step.Result) (ret : Rseq.onUserReturn tid res = .next u out)
      (pre : ∀ v ev, res = .next v ev → Ladder.exitStatus? ev = none → scanView tid v.external = scanView tid s.external) :
      ReturnMeta tid s.external u.external := by
    cases res with
    | next v events =>
      simp only [Rseq.onUserReturn] at ret
      cases refresh : Rseq.refreshIfNotified v.external tid with
      | error err => rw [refresh] at ret; cases err <;> contradiction
      | ok k =>
        rw [refresh] at ret
        cases ret
        have prior := ReturnMeta.scan (pre _ _ rfl live)
        unfold Rseq.refreshIfNotified at refresh
        split at refresh
        · exact prior.trans (Files.refresh_relation (ReturnMeta tid) (fun _ => .scan rfl) (fun a b => a.trans b)
            (fun copied => .store tid (.copy copied)) (fun k i => .scan (viewModify tid i k Rseq.clear (fun _ => rfl)))
            (fun k i => .scan (viewModify tid i k (fun t => {t with rseqNotify := false}) (fun _ => rfl))) refresh)
        · cases refresh; exact prior
    | _ => cases ret
  unfold Engine.deliverSignals at ran
  apply keep _ ran
  intro v events result allowed
  obtain ⟨task,row,_⟩ := old.active
  simp only [row] at result
  split at result
  · exact scanSpaces _ old ordinary allowed result
  · rw [KernelFrame.finish_external result]

theorem completeMeta {s u tid} {r : Syscalls.Result} {value es}
    (ordinary : tid.toProcessId ≠ .namespaceInit) (raw : SoloRaw tid r.kernel)
    (returned : r.outcome = .returns value)
    (live : Ladder.exitStatus? es = none) (step : Engine.completeSyscall P s tid r = .next u es) :
    ReturnMeta tid r.kernel u.external := by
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
    have resume : ReturnMeta tid r.kernel resumed.external := by
      apply ReturnMeta.scan
      refine Prod.ext ?_ ?_
      · rfl
      change ((r.kernel.setTask tid _).task? tid).map Task.space = (r.kernel.task? tid).map Task.space
      rw [task?_setTask,ite_eq_left rfl,TaskAt.lookup c.toTaskAt]; rfl
    apply resume.trans
    apply deliverMeta (s := resumed) _ ordinary live step
    refine ⟨raw.1.set (TaskAt.lookup c.toTaskAt) {c.task with phase := .user} rfl trivial,
      {c.task with phase := .user},?_,rfl,show VM.TerminalFilesQuiet r.kernel c.task.fileTable from SoloNonSocket.terminal raw.2 (TaskAt.lookup c.toTaskAt)⟩
    change (r.kernel.setTask tid _).task? tid = _
    rw [task?_setTask,ite_eq_left rfl]

theorem completeReturn {s u tid} {r : Syscalls.Result} {value es}
    (ordinary : tid.toProcessId ≠ .namespaceInit) (raw : SoloRaw tid r.kernel)
    (layout : KernelLayout r.kernel) (returned : r.outcome = .returns value)
    (live : Ladder.exitStatus? es = none) (step : Engine.completeSyscall P s tid r = .next u es) :
    KernelLayout u.external := (completeMeta ordinary raw returned live step).1 layout

/-- An exiting completion is accepted only after the caller has entered exit work
or disappeared. It cannot supply a subsequent pending syscall. -/
theorem completeExit {s u tid} {r : Syscalls.Result} {es}
    (exits : r.outcome = .exits) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    LiveLayout tid u.external := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,exits] at done_
  split at done_ <;> try contradiction
  split at done_ <;> try contradiction
  rename_i guard
  cases done_
  intro t row active
  cases ph : t.phase <;> simp_all [Task.exitWork]

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
