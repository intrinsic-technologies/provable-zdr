import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSite

/-! The completion half of `SoloSiteReplies`.

The raw handler of an allowed call keeps the descriptor half of `SoloSite` (`SoloRawFileFrames`).
This file carries it through the engine's completion and proves the calm half there.

- A returning call resumes its caller, which is selected. The signal scan has fuel equal to the
  length of both queues, and each pass takes one entry (`siteMeasure`). Every taken signal is
  ignored, dropped by an unkillable group, or fatal, because the standalone actions are default
  or ignored. A fatal one either stages the exit of the only task, which leaves it exiting, or
  reports the exit inline, which a live prefix excludes. A scan that ends with no candidate has
  no unblocked private signal, and its finish clears the shared wake. The rseq refresh then
  clears `rseqNotify` on the selected user task.
- An exiting call is accepted only when its caller is exiting or gone.
- A blocked call parks its caller (`SoloBlockedParks`), which a live prefix excludes.
- The per-number shapes exclude a restored or executed outcome.

The scan follows `soloScan` (`SoloReturn.lean`) and the fuel argument follows `scan_calm`
(`Sub/KfChild/Delivery.lean`), without `Files.DeliveryReady`. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- Blocked shape of an allowed standalone call: a blocked outcome
parks the caller. Only a read or a write can block, through `Syscalls.block`, which parks it
(`SoloTransfer.block`). The existing `SoloIO.readReply` and `SoloIO.writeReply` keep the two
facts apart. -/
def SoloBlockedParks : Prop :=
  ∀ {loaded tid ports pre s ans} (call : KernelData.PendingSyscall s.external tid) (r : Syscalls.Result),
    Llama2c.PrefixSafe loaded tid ports → tid.toProcessId ≠ .namespaceInit →
    AdmittedEdges loaded pre s → (∀ e ∈ pre, Ladder.exitStatus? e.events = none) →
    SoloFacts tid s.external → SoloSite tid ports.source s.external →
    Llama2c.argsOk (Engine.syscallNumber call.entry.context).toNat
      (Engine.syscallArguments call.entry.context) = true →
    s.external.pendingSyscall? tid = some call →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) ans (Engine.cpuInfo P) = .ok r →
    r.outcome = .blocked → ∃ t e w, r.kernel.task? tid = some t ∧ t.phase = .blocked e w

/-! ### The descriptor half under task edits -/

namespace SoloSiteFiles

theorem frame {tid source k u} (old : SoloSiteFiles tid source k)
    (rows : ∀ t', u.task? tid = some t' → t'.exitWork = none →
      ∃ t, k.task? tid = some t ∧ t.exitWork = none ∧ t'.fileTable = t.fileTable)
    (tables : u.fileTables = k.fileTables) (files : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm)
    (host : u.hostFacts = k.hostFacts := by rfl) :
    SoloSiteFiles tid source u := by
  have table (id) : u.fileTable? id = k.fileTable? id := by simp only [KernelData.fileTable?,tables]
  refine ⟨fun id f got => old.files id f (by rw [← files]; exact got),by rw [kvm]; exact old.vms,
    fun t row live fd lt => ?_,fun t row live => by
      obtain ⟨b,before,alive,_⟩ := rows t row live
      rw [host]
      exact old.host b before alive⟩
  obtain ⟨b,before,alive,same⟩ := rows t row live
  obtain ⟨tb,e,f,p,a,c,d,g⟩ := old.stdio b before alive fd lt
  exact ⟨tb,e,f,p,by rw [same,table]; exact a,c,by rw [files]; exact d,g⟩

theorem of_tasks {tid source k u} (old : SoloSiteFiles tid source k) (tasks : u.tasks = k.tasks)
    (tables : u.fileTables = k.fileTables) (files : u.openFiles = k.openFiles) (kvm : u.drivers.kvm = k.drivers.kvm)
    (host : u.hostFacts = k.hostFacts := by rfl) :
    SoloSiteFiles tid source u :=
  old.frame (fun t row live => ⟨t,by simpa only [KernelData.task?,tasks] using row,live,rfl⟩) tables files kvm host

theorem set {tid source k id t} (old : SoloSiteFiles tid source k) (row : k.task? id = some t) (new : Task)
    (table : new.fileTable = t.fileTable) (work : new.exitWork = none → t.exitWork = none) :
    SoloSiteFiles tid source (k.setTask id new) := by
  refine old.frame (fun t' hit live => ?_) rfl rfl rfl
  rw [task?_setTask] at hit
  split at hit
  · rename_i same
    subst same
    cases hit
    exact ⟨t,row,work live,table⟩
  · exact ⟨t',hit,live,rfl⟩

theorem modify {tid source k} (old : SoloSiteFiles tid source k) (id : Tid) (f : Task → Task)
    (table : ∀ t, (f t).fileTable = t.fileTable) (work : ∀ t, (f t).exitWork = none → t.exitWork = none) :
    SoloSiteFiles tid source (k.modifyTask id f) := by
  refine old.frame (fun t' hit live => ?_) rfl rfl rfl
  rw [task?_modifyTask] at hit
  split at hit
  · rename_i eq
    subst eq
    obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨t,found,work t live,table t⟩
  · exact ⟨t',hit,live,rfl⟩

end SoloSiteFiles

/-! ### Copies of private helpers -/

/-- Copy of the private `SoloFacts.group` (`SoloReturn.lean`). -/
private theorem factsGroup {tid k} (h : SoloFacts tid k) (pid : ProcessId) (f : Process → Process)
    (lead : ∀ p, (f p).leaderExitStatus = p.leaderExitStatus) (act : ∀ p, (f p).signalActions = p.signalActions) :
    SoloFacts tid (k.modifyProcess pid f) :=
  ⟨h.1.modifyProcess _ _ lead,h.2.1,(Files.MetaKept.modifyProcess k pid f act).actions h.2.2⟩

/-- Copy of the private `SoloFacts.modify` (`SoloReturn.lean`). -/
private theorem factsModify {tid k} (h : SoloFacts tid k) (id : Tid) (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (mode : ∀ t, SoloMode t.phase → SoloMode (f t).phase) :
    SoloFacts tid (k.modifyTask id f) := ⟨h.1.modifyTask _ _ proc,h.2.1.modify _ _ mode,h.2.2⟩

/-- Copy of the private `SoloReturning.modify` (`SoloReturn.lean`). -/
private theorem returningModify {tid k} (h : SoloReturning tid k) (f : Task → Task)
    (proc : ∀ t, (f t).process = t.process) (phase : ∀ t, (f t).phase = t.phase)
    (table : ∀ t, (f t).fileTable = t.fileTable) : SoloReturning tid (k.modifyTask tid f) := by
  obtain ⟨t,found,active,files⟩ := h.active
  refine ⟨factsModify h.facts _ _ proc (fun t ok => phase t ▸ ok),f t,?_,(phase t).trans active,?_⟩
  · rw [task?_modifyTask,ite_eq_left rfl,found]; rfl
  · rw [table]; exact files

/-- Copy of the private `SoloReturning.dequeue` (`SoloReturn.lean`). -/
private theorem returningDequeue {tid k t} (h : SoloReturning tid k) (row : k.task? tid = some t)
    (info : Signal.Info) : SoloReturning tid (Files.dequeueSignal k tid t info) := by
  obtain ⟨before,fr,active,files⟩ := h.active
  cases Option.some.inj (fr.symm.trans row)
  unfold Files.dequeueSignal
  split
  · refine returningModify ?_ _ ?_ ?_ ?_
    all_goals try exact fun _ => rfl
    let next := {t with pendingSignals := t.pendingSignals.erase info}
    exact ⟨h.facts.set row next rfl (by simp [next,active,SoloMode]),next,
      by rw [task?_setTask,ite_eq_left rfl],active,files⟩
  · refine returningModify ?_ _ ?_ ?_ ?_
    all_goals try exact fun _ => rfl
    exact ⟨factsGroup h.facts _ _ (fun _ => rfl) (fun _ => rfl),t,row,active,files⟩

/-- Copy of the private `soloNumbers` (`SoloAdmitted.lean`). -/
private theorem siteNumbers {nr : BitVec 64} {raw : RawArguments} (ok : Llama2c.argsOk nr.toNat raw = true) :
    (nr = 0 ∨ nr = 19) ∨ (nr = 1 ∨ nr = 20) ∨ nr = 231 ∨
      nr = 2 ∨ nr = 3 ∨ nr = 16 ∨ (nr = 158 ∧ raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS) ∨
      nr = 8 ∨ nr = 9 ∨ nr = 10 ∨ nr = 11 ∨ nr = 12 ∨ nr = 218 := by
  have listed := allowed_of_args ok
  change nr.toNat ∈ [0,1,2,3,8,9,10,11,12,16,19,20,158,218,231] at listed
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  have fs (h : nr.toNat = 158) : raw.arg1.setWidth 32 = ArchPrctl.ARCH_SET_FS := by
    rw [h] at ok
    change (raw.arg1 == Llama2c.ARCH_SET_FS) = true at ok
    rw [beq_iff_eq.mp ok]; rfl
  rcases listed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  all_goals
    have eq := congrArg (BitVec.ofNat 64) n
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
    rw [eq]
    first | (have option := fs n; simp [option]) | simp

/-- Copy of the private `blockedObserved` (`SoloTransfer.lean`). -/
private theorem siteBlocked {s u tid r es t e w} (out : r.outcome = Outcome.blocked)
    (row : r.kernel.task? tid = some t) (phase : t.phase = .blocked e w)
    (step : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? tid).map Task.phase = some (.blocked e w) := by
  simp only [Engine.completeSyscall,Rseq.guardTransition,out] at step
  split at step <;> try contradiction
  split at step
  · cases step; exact (congrArg (Option.map Task.phase) row).trans (congrArg some phase)
  · split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    change ((Rseq.scheduleRefreshFor r.kernel tid).task? tid).map Task.phase = _
    simp [Rseq.scheduleRefreshFor,task?_modifyTask,row,Rseq.scheduleRefresh,phase]

private theorem foldlSome {α : Type} (f : Option α → α → Option α) (always : ∀ b x, f b x ≠ none)
    (l : List α) (ne : l ≠ []) : l.foldl f none ≠ none := by
  have keep : ∀ (l : List α) (b : Option α), b ≠ none → l.foldl f b ≠ none := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun b _ => ih _ (always b x)
  cases l with
  | nil => exact absurd rfl ne
  | cons y ys => exact keep ys _ (always none y)

/-- Copy of `unblocked_of_next_none` (`Sub/KfChild/Delivery.lean`). -/
private theorem siteUnblocked {task : Task} {queue : List Signal.Info}
    (none_ : task.nextSignal? queue = none) : task.unblockedSignals queue = [] := by
  unfold Task.nextSignal? at none_
  dsimp only at none_
  generalize hd : task.unblockedSignals queue = d at none_
  cases d with
  | nil => rfl
  | cons x xs =>
    exfalso
    split at none_
    · exact foldlSome _ (by intro b y; cases b <;> simp <;> split <;> simp) _ (by simp) none_
    · rename_i faults
      exact foldlSome _ (by intro b y; cases b <;> simp <;> split <;> simp) _
        (fun eq => faults (by rw [eq]; rfl)) none_

private theorem siteOrElse {a b : Option Signal.Info} (h : (a <|> b) = none) : a = none := by
  cases a <;> simp_all

/-- Copy of the private `dequeue_measure` (`Sub/KfChild/Delivery.lean`). -/
private theorem siteMeasure {k : KernelData} {t : Tid} {task : Task} {info : Signal.Info}
    (row : k.task? t = some task)
    (queued : info ∈ task.pendingSignals ∨ ∃ p, k.process? task.process = some p ∧ info ∈ p.sharedPending)
    (t' : Task) (found : (Files.dequeueSignal k t task info).task? t = some t') :
    t'.pendingSignals.length + ((Files.dequeueSignal k t task info).sharedPending t').length + 1 ≤
      task.pendingSignals.length + (k.sharedPending task).length := by
  unfold Files.dequeueSignal at found ⊢
  dsimp only at found ⊢
  by_cases private_ : task.pendingSignals.contains info = true
  · simp only [private_, ite_true, task?_modifyTask, task?_setTask, ite_true, Option.map_some,
      Option.some.injEq] at found
    subst t'
    have mem : info ∈ task.pendingSignals := by simpa using private_
    have len := List.length_erase_of_mem mem
    have pos := List.length_pos_of_mem mem
    simp only [private_, ite_true]
    change (task.pendingSignals.erase info).length + (k.sharedPending task).length + 1 ≤ _
    omega
  · simp only [private_, Bool.false_eq_true, ite_false, task?_modifyTask, ite_true] at found
    have lookup : (k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}).task? t =
      some task := row
    rw [lookup] at found
    simp only [Option.map_some, Option.some.injEq] at found
    subst t'
    obtain ⟨p, group, mem⟩ : ∃ p, k.process? task.process = some p ∧ info ∈ p.sharedPending := by
      rcases queued with mem | shared
      · exact absurd (by simpa using mem) private_
      · exact shared
    simp only [private_, Bool.false_eq_true, ite_false]
    have after : (k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}).process?
        task.process = some {p with sharedPending := p.sharedPending.erase info} := by
      change (k.processes.modify task.process _)[task.process]? = _
      rw [Std.TreeMap.getElem?_modify_self, show k.processes[task.process]? = some p from group]
      rfl
    have before : k.sharedPending task = p.sharedPending := by
      simp [KernelData.sharedPending, group]
    change task.pendingSignals.length + ((Option.map (fun x => x.sharedPending)
      ((k.modifyProcess task.process fun p => {p with sharedPending := p.sharedPending.erase info}).process?
        task.process)).getD []).length + 1 ≤ _
    rw [after, before]
    have len := List.length_erase_of_mem mem
    have pos := List.length_pos_of_mem mem
    simp only [Option.map_some, Option.getD_some]
    omega

private theorem siteAlone {k : KernelData} {t : Tid} {task : Task} (alone : k.tasks.toList = [(t,task)]) :
    k.threadsInOrder task.process = [(t,task)] := by
  change ((k.tasks.toList.filter _).mergeSort _) = _
  simp [alone]

/-! ### The signal scan -/

/-- After the scan: the descriptor half, and a live caller is selected, in user mode, with no
pending signal. -/
private def Scanned (tid : Tid) (source : PipeId) (k : KernelData) : Prop :=
  SoloSiteFiles tid source k ∧ ∀ t, k.task? tid = some t → t.exitWork = none →
    t.signalPending = false ∧ k.current = some tid ∧ t.phase = .user

private theorem dequeueFiles {tid source k t} (old : SoloSiteFiles tid source k) (row : k.task? tid = some t)
    (info : Signal.Info) : SoloSiteFiles tid source (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · refine SoloSiteFiles.modify ?_ tid _ (fun _ => rfl) (fun _ w => w)
    exact old.set row _ rfl id
  · refine SoloSiteFiles.modify ?_ tid _ (fun _ => rfl) (fun _ w => w)
    exact old.of_tasks rfl rfl rfl rfl

private theorem dequeueCurrent (k : KernelData) (tid : Tid) (t : Task) (info : Signal.Info) :
    (Files.dequeueSignal k tid t info).current = k.current := by
  unfold Files.dequeueSignal
  split <;> rfl

/-- A default fatal signal stages the exit of the only task, or reports it inline.
Copy of the private `soloKill` (`SoloReturn.lean`), keeping the descriptor half. -/
private theorem killSite {tid source s u es out status} (h : SoloReturning tid s.external)
    (files : SoloSiteFiles tid source s.external)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s tid.toProcessId status es false =
      .next u out) :
    Scanned tid source u.external := by
  obtain ⟨t,row,user,terminal⟩ := h.active
  obtain ⟨proc,group,_⟩ := h.facts.1.group t row
  have pid := (h.facts.1.owner _ _ row).2
  have alone := h.facts.1.singleton row
  have group' : s.external.process? t.process = some proc := by rw [pid]; exact group
  have ordinary' : t.process ≠ .namespaceInit := by rw [pid]; exact ordinary
  rw [← pid] at step
  have members := siteAlone alone
  have belongs : (tid,t) ∈ s.external.threadsInOrder t.process := by rw [members]; simp
  have edge : (match Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal t.process status) with
      | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
      | .error err => .ofStop .unsupportedForm err) = .next u out := step
  by_cases work : t.robustHead ≠ 0 ∨ t.clearChildTid ≠ 0
  · have raw := fatalWithCleanup status group' belongs work ordinary'
    rw [raw] at edge
    cases edge
    have keep := KernelFrame.Stored.groupExit s.external t.process proc status (s.external.threadsInOrder t.process)
    have a0 := congrArg KernelData.openFiles keep.fields
    have c0 := congrArg (fun k : KernelData => k.drivers.kvm) keep.fields
    have a : (VM.startGroupExitMembers s.external t.process proc status
        (s.external.threadsInOrder t.process)).openFiles = s.external.openFiles := a0
    have c : (VM.startGroupExitMembers s.external t.process proc status
        (s.external.threadsInOrder t.process)).drivers.kvm = s.external.drivers.kvm := c0
    have dead : ∀ t', (VM.startGroupExitMembers s.external t.process proc status
        (s.external.threadsInOrder t.process)).task? tid = some t' → t'.exitWork = none → False := by
      intro t' row' live'
      rw [members] at row'
      change (VM.startGroupExit s.external tid t proc status).task? tid = some t' at row'
      rw [(soloGroupStart row alone (.inl user) group' status).1] at row'
      cases row'
      simp [Task.exitWork] at live'
    exact ⟨⟨fun id f got => files.files id f (by rw [← a]; exact got),by rw [c]; exact files.vms,
      fun t' row' live' => (dead t' row' live').elim,fun t' row' live' => (dead t' row' live').elim⟩,
      fun t' row' live' => (dead t' row' live').elim⟩
  · have zero : t.robustHead = 0 := Classical.byContradiction (fun bad => work (.inl bad))
    have clear : t.clearChildTid = 0 := Classical.byContradiction (fun bad => work (.inr bad))
    cases raw : Syscalls.runOutcome s.external [] (Syscalls.Exit.fatal t.process status) with
    | error err => rw [raw] at edge; cases err <;> contradiction
    | ok r =>
      have events := inlineFatalReports status row alone (.inl user) group' ordinary' zero clear terminal raw
      simp only [raw,events] at edge
      cases edge
      simp only [Ladder.exitStatus?,List.findSome?_append,List.findSome?_cons] at live
      cases hit : es.findSome? (fun | .exit _ st => some st | _ => none) <;> simp at live

/-- The finish of a scan whose private queue has no unblocked entry clears the shared wake. -/
private theorem finishSite {tid source} {k v : KernelData} (h : SoloReturning tid k)
    (files : SoloSiteFiles tid source k) (cur : k.current = some tid)
    (empty : ∀ task, k.task? tid = some task → task.unblockedSignals = [])
    (eq : v = if (k.task? tid).any (·.sharedSignalWake) then
      k.modifyTask tid fun t => {t with sharedSignalWake := false} else k) : Scanned tid source v := by
  obtain ⟨task,row,user,_⟩ := h.active
  subst eq
  by_cases wake : (k.task? tid).any (·.sharedSignalWake) = true
  · rw [ite_eq_left wake]
    refine ⟨files.modify tid _ (fun _ => rfl) (fun _ w => w),fun t found _ => ?_⟩
    rw [task?_modifyTask,ite_eq_left rfl,row] at found
    cases found
    have same : ({task with sharedSignalWake := false} : Task).unblockedSignals = task.unblockedSignals := rfl
    exact ⟨by simp [Task.signalPending,same,empty task row],cur,user⟩
  · rw [ite_eq_right wake]
    refine ⟨files,fun t found _ => ?_⟩
    rw [row] at found
    cases found
    rw [row] at wake
    have quiet : task.sharedSignalWake = false := by simpa using wake
    exact ⟨by simp [Task.signalPending,quiet,empty task row],cur,user⟩

/-- The scan ends with the descriptor half and, for a live caller, no pending signal, while its
fuel covers both queues. -/
private theorem scanSite {tid source s u es out} (fuel : Nat) (old : SoloReturning tid s.external)
    (files : SoloSiteFiles tid source s.external) (cur : s.external.current = some tid)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (measure : ∀ task, s.external.task? tid = some task →
      task.pendingSignals.length + (s.external.sharedPending task).length ≤ fuel)
    (ran : Engine.deliverSignalsUpTo P fuel s tid es none {} = .next u out) : Scanned tid source u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    refine finishSite old files cur (fun task row => ?_) (KernelFrame.finish_external ran)
    have bound := measure task row
    have nil : task.pendingSignals = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Task.unblockedSignals,nil]
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran
    · rename_i missing
      exact finishSite old files cur (fun task row => by rw [missing] at row; cases row)
        (KernelFrame.finish_external ran)
    · rename_i task row
      split at ran
      · rename_i empty
        exact finishSite old files cur (fun task' row' => by
          rw [row] at row'
          cases row'
          exact siteUnblocked (siteOrElse empty)) (KernelFrame.finish_external ran)
      · rename_i info selected
        split at ran <;> try contradiction
        rename_i proc found
        let k := Files.dequeueSignal s.external tid task info
        have after := returningDequeue old row info
        have files' := dequeueFiles files row info
        have cur' : k.current = some tid := (dequeueCurrent _ _ _ _).trans cur
        have shrink := siteMeasure row (delivery_queue_origin _ _ selected)
        have measure' : ∀ task', k.task? tid = some task' →
            task'.pendingSignals.length + (k.sharedPending task').length ≤ fuel := by
          intro task' found'
          have := shrink task' found'
          have := measure task row
          change task'.pendingSignals.length +
            ((Files.dequeueSignal s.external tid task info).sharedPending task').length ≤ fuel
          omega
        have retry (next : Engine.deliverSignalsUpTo P fuel {s with external := k} tid es none {} = .next u out) :
            Scanned tid source u.external :=
          ih after files' cur' measure' next
        split at ran
        · exact retry ran
        · rename_i notIgnored
          have disposition : (proc.action info.number).handler = Signal.SIG_DFL := by
            rcases old.facts.2.2 _ _ found _ with default | ignored
            · exact default
            · simp [Signal.Action.ignores,ignored] at notIgnored
          simp only [disposition,bne_self_eq_false,Bool.false_eq_true,ite_false] at ran
          change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
            Step.Result.next u out at ran
          split at ran
          · exact retry ran
          · cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
            rename_i core
            have pid := (old.facts.1.owner _ _ row).2
            apply killSite (s := {s with external := k}) (es := es) (status := .killed info.number core)
              after files' ordinary live
            rw [← pid]
            exact ran

/-! ### The rseq refresh -/

/-- The refresh clears the flag of the refreshed task. -/
private theorem refreshNotify {k u : KernelData} {tid : Tid} (ran : Rseq.refresh k tid = .ok u) :
    ∀ t, u.task? tid = some t → t.rseqNotify = false := by
  have update (mid : KernelData) (f : Task → Task) (clears : ∀ t, (f t).rseqNotify = false) :
      ∀ t, (mid.modifyTask tid f).task? tid = some t → t.rseqNotify = false := by
    intro t row
    rw [task?_modifyTask,ite_eq_left rfl] at row
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp row
    exact clears b
  unfold Rseq.refresh at ran
  split at ran
  · rename_i task found
    split at ran
    · rename_i registration registered
      cases wr : (privconst% LinuxUser.Rseq LinuxUser.Rseq.writeIdFields) k registration.address k.processor with
      | error err =>
        simp only [wr,bind,Except.bind,throw] at ran
        repeat' first | contradiction | split at ran
      | ok mid =>
        have post : ∀ v, (Except.ok (ε := Stop) (mid.modifyTask tid (fun t => {t with rseqNotify := false}))) =
            .ok v → ∀ t, v.task? tid = some t → t.rseqNotify = false := by
          intro v eq
          cases eq
          exact update mid _ (fun _ => rfl)
        apply post
        simp only [wr,bind,Except.bind,throw] at ran
        repeat' first | exact ran | contradiction | split at ran
    · split at ran <;> cases ran
      · exact update k _ (fun _ => rfl)
      · rename_i notify
        intro t row
        rw [found] at row
        cases row
        simpa using notify
  · cases ran
    rename_i missing
    intro t row
    exact (missing t row).elim

/-- The refresh keeps the descriptor half and the caller's signal flags. -/
private theorem refreshFiles {tid source} {k u : KernelData} (ran : Rseq.refresh k tid = .ok u)
    (old : Scanned tid source k) : SoloSiteFiles tid source u ∧
      ∀ t, u.task? tid = some t → t.exitWork = none → t.signalPending = false := by
  let R (a b : KernelData) : Prop := b.openFiles = a.openFiles ∧ b.fileTables = a.fileTables ∧ b.drivers.kvm = a.drivers.kvm ∧
    b.hostFacts = a.hostFacts ∧ ∀ t', b.task? tid = some t' → ∃ t, a.task? tid = some t ∧ t'.exitWork = t.exitWork ∧
      t'.signalPending = t.signalPending ∧ t'.fileTable = t.fileTable
  have modify (a : KernelData) (id : Tid) (f : Task → Task) (work : ∀ t, (f t).exitWork = t.exitWork)
      (signal : ∀ t, (f t).signalPending = t.signalPending) (table : ∀ t, (f t).fileTable = t.fileTable) :
      R a (a.modifyTask id f) := by
    refine ⟨rfl,rfl,rfl,rfl,fun t' hit => ?_⟩
    rw [task?_modifyTask] at hit
    split at hit
    · rename_i eq
      subst eq
      obtain ⟨t,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨t,found,work t,signal t,table t⟩
    · exact ⟨t',hit,rfl,rfl,rfl⟩
  have keep : R k u := by
    apply Files.refresh_relation R (fun a => ⟨rfl,rfl,rfl,rfl,fun t row => ⟨t,row,rfl,rfl,rfl⟩⟩) _ _ _ _ ran
    · intro a b c ab bc
      refine ⟨bc.1.trans ab.1,bc.2.1.trans ab.2.1,bc.2.2.1.trans ab.2.2.1,bc.2.2.2.1.trans ab.2.2.2.1,
        fun t row => ?_⟩
      obtain ⟨m,mid,w1,s1,f1⟩ := bc.2.2.2.2 t row
      obtain ⟨x,first,w2,s2,f2⟩ := ab.2.2.2.2 m mid
      exact ⟨x,first,w1.trans w2,s1.trans s2,f1.trans f2⟩
    · intro a b _ _ copied
      cases Procs.MemoryFrame.copy copied
      exact ⟨rfl,rfl,rfl,rfl,fun t row => ⟨t,row,rfl,rfl,rfl⟩⟩
    · exact fun a t => modify a t _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · exact fun a t => modify a t _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨files,tables,kvm,host,rows⟩ := keep
  refine ⟨old.1.frame (fun t' row live => ?_) tables files kvm host,fun t' row live => ?_⟩
  · obtain ⟨t,found,work,_,table⟩ := rows t' row
    exact ⟨t,found,work ▸ live,table⟩
  · obtain ⟨t,found,work,signal,_⟩ := rows t' row
    rw [signal]
    exact (old.2 t found (work ▸ live)).1

/-- The return to user mode refreshes the selected user task and keeps the scan's facts. -/
private theorem refreshSite {tid source v u es out} (old : Scanned tid source v.external)
    (step : Rseq.onUserReturn tid (.next v es) = .next u out) : SoloSite tid source u.external := by
  simp only [Rseq.onUserReturn] at step
  cases checked : Rseq.refreshIfNotified v.external tid with
  | error stop => rw [checked] at step; cases stop <;> contradiction
  | ok k =>
    rw [checked] at step
    cases step
    unfold Rseq.refreshIfNotified at checked
    split at checked
    · obtain ⟨files,signal⟩ := refreshFiles checked old
      exact ⟨fun t row live => ⟨signal t row live,refreshNotify checked t row⟩,files.files,files.vms,files.stdio,files.host⟩
    · rename_i fired
      cases checked
      refine ⟨fun t row live => ?_,old.1.files,old.1.vms,old.1.stdio,old.1.host⟩
      obtain ⟨signal,cur,user⟩ := old.2 t row live
      refine ⟨signal,?_⟩
      simp only [cur,row,user,beq_self_eq_true,Bool.true_and,Option.any_some,Task.Phase.isUser] at fired
      simpa using fired

/-- Delivery after a normal return keeps `SoloSite`. Copy of `soloDeliver` (`SoloReturn.lean`). -/
private theorem deliverSite {tid source s u es out} (old : SoloReturning tid s.external)
    (files : SoloSiteFiles tid source s.external) (cur : s.external.current = some tid)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (live : Ladder.exitStatus? out = none)
    (ran : Engine.deliverSignals P s tid es = .next u out) : SoloSite tid source u.external := by
  have keep (res : Step.Result) (run : Rseq.onUserReturn tid res = .next u out)
      (pre : ∀ v ev, res = .next v ev → Ladder.exitStatus? ev = none → Scanned tid source v.external) :
      SoloSite tid source u.external := by
    cases res with
    | next v events =>
      have same : out = events := by
        cases refresh : Rseq.refreshIfNotified v.external tid with
        | error err => cases err <;> simp [Rseq.onUserReturn,refresh,Step.Result.ofStop] at run
        | ok k => simp only [Rseq.onUserReturn,refresh,Step.Result.next.injEq] at run; exact run.2.symm
      exact refreshSite (pre v events rfl (same ▸ live)) run
    | _ => cases run
  unfold Engine.deliverSignals at ran
  apply keep _ ran
  intro v events result allowed
  obtain ⟨task,row,user,_⟩ := old.active
  simp only [row] at result
  split at result
  · exact scanSite _ old files cur ordinary allowed
      (fun t found => by rw [row] at found; cases found; exact Nat.le_refl _) result
  · rename_i quiet
    rw [KernelFrame.finish_external result]
    refine ⟨files,fun t found _ => ?_⟩
    rw [row] at found
    cases found
    exact ⟨by simpa using quiet,cur,user⟩

/-! ### The completion -/

/-- A normal return resumes the selected caller and delivers. Copy of `soloCompleteReturn`
(`SoloReturn.lean`). -/
private theorem completeReturnSite {s u tid source} {r : Syscalls.Result} {value es}
    (ordinary : tid.toProcessId ≠ .namespaceInit) (raw : SoloFacts tid r.kernel)
    (files : SoloSiteFiles tid source r.kernel)
    (terminal : ∀ c : KernelData.PendingSyscall r.kernel tid, VM.TerminalFilesQuiet r.kernel c.task.fileTable)
    (returned : r.outcome = .returns value) (live : Ladder.exitStatus? es = none)
    (step : Engine.completeSyscall P s tid r = .next u es) : SoloSite tid source u.external := by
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
    obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup c
    have found : resumed.external.task? tid = some {c.task with phase := .user} := by
      change (r.kernel.setTask tid _).task? tid = _
      rw [task?_setTask,ite_eq_left rfl]
    apply deliverSite (s := resumed) (es := r.events) _ _ sel ordinary live step
    · exact ⟨raw.set row {c.task with phase := .user} rfl trivial,{c.task with phase := .user},found,rfl,terminal c⟩
    · exact files.set row _ rfl (fun _ => by simp [Task.exitWork,phase])

private theorem noRestoreOf {o : Outcome} (h : (∃ v, o = .returns v) ∨ o = .exits) : Walk.NoRestore o := by
  unfold Walk.NoRestore
  rcases h with ⟨v,rfl⟩ | rfl <;> exact ⟨fun _ _ => nofun,fun _ _ => nofun⟩

/-- The raw shapes of the allowed calls: a transfer may park its caller, and no allowed call
restores a frame or executes an image. -/
private theorem siteRawShape {loaded tid ports past s nr raw ans r} (safe : Llama2c.PrefixSafe loaded tid ports)
    (hist : AdmittedEdges loaded past s) (before : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (facts : SoloFacts tid s.external) (ordinary : tid.toProcessId ≠ .namespaceInit)
    (call : KernelData.PendingSyscall s.external tid) (ok : Llama2c.argsOk nr.toNat raw = true)
    (ran : Syscalls.execute s.external nr raw ans (Engine.cpuInfo P) = .ok r) :
    SoloTransfer tid r.kernel ∧ Walk.NoRestore r.outcome := by
  have files : SoloFileRows tid s.external := SoloFileRows.atPrefix safe hist before
  have base : SoloRaw tid s.external := ⟨facts,files.nonSocket⟩
  have returning (h : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v) :
      SoloTransfer tid r.kernel ∧ Walk.NoRestore r.outcome :=
    ⟨.inl h.1,noRestoreOf (.inl h.2)⟩
  rcases siteNumbers ok with read | write | rfl | rfl | rfl | rfl | ⟨rfl,option⟩ | basic
  · exact SoloIO.readReply base files call.selected read ran
  · exact SoloIO.writeReply safe hist before base ordinary call.selected write ran
  · obtain ⟨after,out⟩ := soloExitGroup base ordinary ran
    exact ⟨.inl after,noRestoreOf (.inr out)⟩
  · exact returning (soloOpen base ran)
  · exact returning (soloClose base ran)
  · exact returning (soloIoctl base files call.selected ran)
  · exact returning (soloArch base call option ran)
  · exact returning (soloBasicReply base basic ran)

/-- `SoloSiteReplies` from the raw file frames and the blocked shape. -/
theorem soloSiteReplies (frames : SoloRawFileFrames) (parks : SoloBlockedParks) : SoloSiteReplies := by
  intro loaded tid ports pre s ans u es call r safe ordinary hist before facts site ok pending ran done_ step live
  have files := frames call r safe ordinary hist before facts site ok pending ran done_ step live
  have clean : NoHiddenCompletions u := (safe_after_decision safe hist before step).completions
  obtain ⟨transfer,shape⟩ := siteRawShape safe hist before facts ordinary call ok ran
  cases out : r.outcome with
  | returns v =>
    rcases transfer with held | ⟨t,e,w,sel,row,phase⟩
    · exact completeReturnSite ordinary held.1 files
        (fun c => SoloNonSocket.terminal held.2 (TaskAt.lookup c.toTaskAt)) out live done_
    · exfalso
      have none_ : r.kernel.pendingSyscall? tid = none := by
        cases found : r.kernel.pendingSyscall? tid with
        | none => rfl
        | some c =>
          obtain ⟨_,atTask,call⟩ := pendingSyscall_lookup c
          cases Option.some.inj (row.symm.trans atTask)
          rw [phase] at call; contradiction
      simp only [Engine.completeSyscall,Rseq.guardTransition,out,none_] at done_
      have gaps : ∀ (c : Prop) [Decidable c] (a b),
          (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
        intro c _ a b
        split <;> nofun
      repeat' first | exact (gaps _ _ _ done_).elim | (split at done_ <;> try contradiction)
  | exits =>
    have dead : ∀ t, r.kernel.task? tid = some t → t.exitWork = none → False := by
      intro t row work
      simp only [Engine.completeSyscall,Rseq.guardTransition,out] at done_
      split at done_ <;> try contradiction
      split at done_ <;> try contradiction
      rename_i guard
      simp [row,work] at guard
    rw [(completeSyscall_exits out done_).1]
    exact ⟨fun t row live => (dead t row live).elim,files.files,files.vms,
      fun t row live => (dead t row live).elim,fun t row live => (dead t row live).elim⟩
  | blocked =>
    exfalso
    obtain ⟨t,e,w,row,phase⟩ := parks call r safe ordinary hist before facts site ok pending ran out
    obtain ⟨after,found,wait⟩ := Option.map_eq_some_iff.mp (siteBlocked out row phase done_)
    exact (clean tid after found).2.1 _ _ wait
  | restores c f => exact (shape.1 _ _ out).elim
  | executes e sp => exact (shape.2 _ _ out).elim

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
