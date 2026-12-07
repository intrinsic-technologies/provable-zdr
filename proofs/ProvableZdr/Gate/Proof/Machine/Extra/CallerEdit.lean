import ProvableZdr.Gate.Proof.Machine.Extra.StartupStep
import ProvableZdr.Gate.Proof.Machine.ChildWalk

/-! A returning handler that edits the caller's own task row, the accounting fields of
process rows, the kernel clocks and the bytes of the caller's address space. Every other
task row and every resource table is the source's. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- The empty kernel, used to erase fields. -/
def blank : KernelData := {}

/-- The kernel without its task rows, process rows, storage, clocks and device queues. -/
def strip (k : KernelData) : KernelData :=
  {k with
    tasks := blank.tasks
    processes := blank.processes
    spaces := blank.spaces
    backing := blank.backing
    time := blank.time
    randomReady := blank.randomReady
    drivers.nsmRequests := blank.drivers.nsmRequests}

/-- Process rows keep their queued signals and signal actions. Rows may be reaped. -/
def GroupsKept (k u : KernelData) : Prop :=
  ∀ pid p, u.process? pid = some p → ∃ q, k.process? pid = some q ∧
    p.sharedPending = q.sharedPending ∧ p.signalActions = q.signalActions

theorem GroupsKept.refl (k : KernelData) : GroupsKept k k :=
  fun _ p hit => ⟨p,hit,rfl,rfl⟩

theorem GroupsKept.trans {a b c : KernelData} (ab : GroupsKept a b) (bc : GroupsKept b c) : GroupsKept a c := by
  intro pid p hit
  obtain ⟨q,atB,pend,acts⟩ := bc pid p hit
  obtain ⟨r,atA,pend',acts'⟩ := ab pid q atB
  exact ⟨r,atA,pend.trans pend',acts.trans acts'⟩

theorem GroupsKept.modify {k u : KernelData} (old : GroupsKept k u) (pid : ProcessId) (f : Process → Process)
    (pending : ∀ p, (f p).sharedPending = p.sharedPending) (actions : ∀ p, (f p).signalActions = p.signalActions) :
    GroupsKept k (u.modifyProcess pid f) := by
  intro q p hit
  rw [Procs.process?_modifyProcess] at hit
  split at hit
  · rename_i same; subst same
    obtain ⟨p',was,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨r,atK,pend,acts⟩ := old _ p' was
    exact ⟨r,atK,(pending p').trans pend,(actions p').trans acts⟩
  · exact old q p hit

theorem GroupsKept.reap {k u : KernelData} (old : GroupsKept k u) (pid : ProcessId) :
    GroupsKept k (u.reapProcess pid) := by
  intro q p hit
  change (u.processes.erase pid).get? q = some p at hit
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at hit
  split at hit
  · cases hit
  · exact old q p (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using hit)

/-- The caller's own row may change in fields the stop field does not read. -/
structure TaskEdit (old new : Task) : Prop where
  phase : new.phase = old.phase
  process : new.process = old.process
  pending : new.pendingSignals ⊆ old.pendingSignals
  rseq : new.rseq = old.rseq
  robust : new.robustHead = old.robustHead
  space : new.space = old.space

theorem TaskEdit.refl (t : Task) : TaskEdit t t := ⟨rfl,rfl,fun _ m => m,rfl,rfl,rfl⟩

theorem TaskEdit.trans {a b c : Task} (ab : TaskEdit a b) (bc : TaskEdit b c) : TaskEdit a c :=
  ⟨bc.phase.trans ab.phase,bc.process.trans ab.process,fun _ m => ab.pending (bc.pending m),
    bc.rseq.trans ab.rseq,bc.robust.trans ab.robust,bc.space.trans ab.space⟩

theorem caller_frame_return_at {h s u w tid old edited entry value answers es events grown k}
    (inv : Invariant installed h s w) (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external)
    (current : s.external.current = some tid) (found : s.external.task? tid = some old)
    (oldPhase : old.phase = .syscall entry) (edit : TaskEdit old edited)
    (growth : KernelFrame.Grows s.external grown)
    (same : strip k = strip s.external)
    (atK : ∀ id, k.task? id = (s.external.setTask tid edited).task? id)
    (groups : GroupsKept s.external k)
    (exe : ∀ id, (k.space? id).bind (·.executable) = (grown.space? id).bind (·.executable))
    (peersAt : ∀ id before e w, id ≠ tid → s.external.task? id = some before →
      before.phase = .blocked e w → k.space? before.space = grown.space? before.space)
    (done_ : Engine.completeSyscall P s tid ⟨.returns value,k,events⟩ = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have phase : edited.phase = .syscall entry := edit.phase.trans oldPhase
  have unregistered : edited.rseq = none := edit.rseq.trans (mi.childCalls.rseq tid old found)
  have robust : edited.robustHead = 0 := edit.robust.trans (stop.exitWork _ _ found).1
  have kCurrent : k.current = s.external.current := by have := congrArg KernelData.current same; exact this
  have editedAt : k.task? tid = some edited := by rw [atK]; simp [task?_setTask]
  obtain ⟨ref,pending,taskEq,entryEq⟩ := pendingSyscall?_of (k := k) (kCurrent.trans current) editedAt phase
  let next := Engine.resumeSyscall {s with external := k} ref (Engine.returnFromSyscall ref.entry value)
  let active := {ref.task with phase := Task.Phase.user}
  have row : next.external.task? tid = some active := by simp [next,active,Engine.resumeSyscall,task?_setTask]
  simp only [Engine.completeSyscall,Rseq.guardTransition,Quiet.areasKept_of_source mi.childCalls.rseq,ite_true] at done_
  -- lean-x86: a restart code is a gap on both sides of the clone-restart test.
  have gapIte : ∀ (c : Prop) {_ : Decidable c} (a b),
      (if c then Step.Result.gap a else Step.Result.gap b) ≠ Step.Result.next u es := by
    intro c _ a b
    by_cases hc : c <;> simp [hc]
  split at done_
  case isTrue =>
    exfalso
    repeat' (first | contradiction | exact gapIte _ _ _ done_ | split at done_)
  simp only [pending] at done_
  change Engine.deliverSignals P next tid events = .next u es at done_
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have actions : Files.defaultActions k := by
    intro pid p hit sig
    obtain ⟨q,was,_,acts⟩ := groups pid p hit
    have := ready.actions pid q was sig
    simpa only [Process.action,acts] using this
  have live : Files.DeliveryReady next.external := by
    refine ⟨(congrArg (fun k => k.hostFacts.nestedPidNamespace) same).trans ready.root,?_,?_⟩
    · change ((k.setTask tid active).task? pid1).map _ = _
      by_cases same : tid = pid1
      · subst tid
        simpa only [task?_setTask,ite_true,Option.map_some,active,taskEq,edit.process,found] using ready.init
      · have kAt : (k.setTask tid active).task? pid1 = s.external.task? pid1 := by
          rw [task?_setTask,atK,task?_setTask]
          simp [same]
        rw [kAt]
        exact ready.init
    · intro pid p hit
      exact actions pid p hit
  have inactive (t : Task) (hit : next.external.task? tid = some t) : t.rseq = none := by
    cases Option.some.inj (row.symm.trans hit)
    simpa only [active,taskEq] using unregistered
  have debug : clear entry.context := by
    have saved := saved_of_stop stop _ _ found
    rw [oldPhase] at saved
    exact saved
  have editRow : Row s.external tid edited := by
    refine ⟨?_,robust,?_,?_,?_⟩
    · simp [Task.heldWait,phase]
    · simp [Task.exitWork,phase]
    · simp [phase]
    · simp [phase]
  have setRes := (Resources.initial stop noStart).set tid found editRow edit.process edit.pending
  have resources : Resources s.external k := by
    refine ⟨(congrArg KernelData.openFiles same).trans setRes.files,
      (congrArg KernelData.sockets same).trans setRes.sockets,
      (congrArg KernelData.pipes same).trans setRes.pipes,
      (congrArg KernelData.nextPidIdentity same).trans setRes.ident,
      fun id t hit => setRes.rows id t ((atK id).symm.trans hit),?_⟩
    intro id t p hit group i queued
    obtain ⟨q,was,pend,_⟩ := groups _ p group
    exact setRes.signals id t q ((atK id).symm.trans hit) was i (queued.imp (fun x => x) (fun mem => pend ▸ mem))
  have refRow : Row s.external tid ref.task := taskEq ▸ editRow
  have after : Resources s.external next.external :=
    resources.set tid editedAt (refRow.active .user (.inl rfl)) (by simp [taskEq]) (by simp [taskEq])
  have savedEdit : saved k := by
    intro id t hit
    exact saved_set (saved_of_stop stop) tid edited (by simpa only [phase,savedClear] using debug) id t
      ((atK id).symm.trans hit)
  have initial : ScheduleState s.external next.external := ⟨after,saved_set savedEdit tid active True.intro⟩
  have final := initial.delivery live inactive done_
  have kept := ChildKept.default_delivery live done_
  have area := KernelFrame.delivery_storage live inactive done_
  have clearU : Machine.debugPending u = false := by
    apply (delivery_debug live done_).trans
    change Machine.debugPending ((Engine.returnFromSyscall ref.entry value).installUser {s with external := k}) = false
    change SavedDebug.clear ref.entry.context
    rw [entryEq]
    exact debug
  have executable (id) : (u.external.space? id).bind (·.executable) = (s.external.space? id).bind (·.executable) :=
    (kept.exe id).trans ((exe id).trans (growth.quiet.exe id))
  apply final.resources.stop stop executable (debug_of_saved final.saved (fun _ _ _ _ _ => clearU))
  · intro id task e target savedEntry
    obtain ⟨before,atNext,frame⟩ := kept.tasks id task target
    have was := saved_entry frame savedEntry
    by_cases same : id = tid
    · subst id
      cases Option.some.inj (row.symm.trans atNext)
      cases was
    · have oldAt : s.external.task? id = some before := by
        have nextAt : next.external.task? id = s.external.task? id := by
          change (k.setTask tid active).task? id = _
          rw [task?_setTask,atK,task?_setTask]
          simp [Ne.symm same]
        rw [← nextAt]
        exact atNext
      exact issued_next (stop.issue id before e oldAt was) _ ⟨_,oldAt,was⟩ ⟨_,target,savedEntry⟩
  · intro id before new e wait seen _ blocked _ space _ _ args
    have ne : tid ≠ id := by
      rintro rfl
      cases Option.some.inj (found.symm.trans seen)
      rw [oldPhase] at blocked
      cases blocked
    have eq : u.external.space? new.space = grown.space? before.space := by
      rw [← space]
      exact (congrArg (fun m => m.get? before.space) area.spaces).trans (peersAt id before e wait (Ne.symm ne) seen blocked)
    have disk : u.external.fileSystem = grown.fileSystem := by
      have stored := congrArg KernelData.fileSystem area.fields
      have kept : k.fileSystem = s.external.fileSystem := by
        have := congrArg KernelData.fileSystem same; exact this
      have grew : grown.fileSystem = s.external.fileSystem := by
        have := congrArg KernelData.fileSystem (CopyGrowth.kernel_after_growth growth); exact this
      rw [grew,← kept]
      exact stored
    exact waitArgs_of_space (s := {s with external := grown}) eq disk (CopyGrowth.waitArgs_after_growth growth args)

theorem caller_frame_return {h s u w tid old edited entry value answers es events grown k}
    (inv : Invariant installed h s w) (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external)
    (current : s.external.current = some tid) (found : s.external.task? tid = some old)
    (oldPhase : old.phase = .syscall entry) (edit : TaskEdit old edited)
    (growth : KernelFrame.Grows s.external grown)
    (same : strip k = strip s.external)
    (atK : ∀ id, k.task? id = (s.external.setTask tid edited).task? id)
    (groups : GroupsKept s.external k)
    (exe : ∀ id, (k.space? id).bind (·.executable) = (grown.space? id).bind (·.executable))
    (peers : ∀ peer, old.space ≠ peer → k.space? peer = grown.space? peer)
    (done_ : Engine.completeSyscall P s tid ⟨.returns value,k,events⟩ = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u :=
  caller_frame_return_at (answers := answers) inv stop mi noStart current found oldPhase edit growth same atK groups exe
    (fun _ _ _ _ ne seen _ => peers _ (separate_spaces inv mi (Ne.symm ne) found seen)) done_

end ProvableZdr.Gate.Proof.Extra.KernelStop
