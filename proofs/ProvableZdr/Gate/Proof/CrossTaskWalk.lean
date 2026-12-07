import ProvableZdr.Gate.Proof.CrossTaskFrame
import ProvableZdr.Gate.Proof.Files.Schedule
import ProvableZdr.Gate.Proof.Files.DefaultRun

/-! `PageStep` for the kernel primitives and for the schedule and run decisions.

With default or ignored signal dispositions and a live global init, no handler frame is written:
a decision changes page tables only through private-file copies, stack growth and the rseq
stores of a return to user mode. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

namespace PageStep

/-! ## Table updates -/

theorem setTask (k : KernelData) (tid : Tid) (t : Task) {old : Task}
    (found : k.task? tid = some old) (same : old.space = t.space) : PageStep k (k.setTask tid t) :=
  .of_frame (.of_tables rfl rfl (by
    intro i v seen
    rw [task?_setTask] at seen
    split at seen
    · rename_i eq
      subst eq
      cases seen
      exact ⟨old, found, same⟩
    · exact ⟨v, seen, rfl⟩) (Nat.le_refl _))

theorem modifyTask (k : KernelData) (tid : Tid) (f : Task → Task)
    (keeps : ∀ t, (f t).space = t.space) : PageStep k (k.modifyTask tid f) :=
  .of_frame (.of_tables rfl rfl (by
    intro i v seen
    rw [task?_modifyTask] at seen
    split at seen
    · rename_i eq
      subst eq
      obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp seen
      exact ⟨o, was, (keeps o).symm⟩
    · exact ⟨v, seen, rfl⟩) (Nat.le_refl _))

theorem modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process) :
    PageStep k (k.modifyProcess pid f) :=
  .of_frame (.of_tables rfl rfl (fun _ t h => ⟨t, h, rfl⟩) (Nat.le_refl _))

theorem current (k : KernelData) (c : Option Tid) : PageStep k {k with current := c} :=
  .of_frame (.of_tables rfl rfl (fun _ t h => ⟨t, h, rfl⟩) (Nat.le_refl _))

/-- A fatal exit with the global init still resident is staged: it keeps every page table. -/
theorem kill {s u : KernelState} {pid status es emitted forced}
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : PageStep s.external u.external := by
  obtain ⟨t, live, group⟩ := init
  have mem := fatalFrame_with_init root live group step
  have files := (Files.fatal_delivery_frame root ⟨t, live, group⟩ step).filesystem
  exact .of_frame (.of_tables mem.spaces files mem.taskSpace mem.cursor)

/-! ## Page-table updates -/

private theorem space_modify {k : KernelData} {slot id : AddressSpaceId}
    {f : AddressSpace → AddressSpace} {sp' : AddressSpace}
    (found : (k.modifySpace slot f).space? id = some sp') :
    (slot = id ∧ ∃ sp, k.space? id = some sp ∧ sp' = f sp) ∨ (slot ≠ id ∧ k.space? id = some sp') := by
  change (k.spaces.modify slot f)[id]? = some sp' at found
  rw [Std.TreeMap.getElem?_modify] at found
  split at found
  · rename_i equal
    have eq : slot = id := by simpa using equal
    subst eq
    obtain ⟨prior, hp, rfl⟩ := Option.map_eq_some_iff.mp found
    exact .inl ⟨rfl, prior, hp, rfl⟩
  · rename_i differs
    exact .inr ⟨fun eq => differs (by simp [eq]), found⟩

/-- A private-file copy replaces one page-table entry by the page at the cursor. The entry's
mapping is file backed, so no selected parent mapping changes. -/
theorem copyFilePage {k u : KernelData} {slot : AddressSpaceId} {page : Nat}
    (got : k.copyFilePage slot page = some u) : PageStep k u := by
  intro alloc
  unfold KernelData.copyFilePage at got
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at got
  obtain ⟨sp, vm, ⟨copy, store⟩, repaired, rfl⟩ := got
  unfold AddressSpace.copyFilePage at repaired
  split at repaired <;> try contradiction
  rename_i mapping shownAt
  split at repaired <;> try contradiction
  rename_i shown filePage hb hk hs
  cases repaired
  refine ⟨Nat.le_succ _, fun _ t h => ⟨t, h, rfl⟩, fun _ mem => .inl mem, ?_, ?_⟩
  · intro id sp' found q p hit
    rcases space_modify (k := {k with backing := _}) found with ⟨eq, prior, hp, rfl⟩ | ⟨_, was⟩
    · change ((prior.pages.modify page (fun _ => _))[q]?).bind (·.backing) = some p at hit
      rw [Std.TreeMap.getElem?_modify] at hit
      split at hit
      · cases was : prior.pages[page]? with
        | none => simp [was] at hit
        | some d =>
          simp only [was, Option.map_some, Option.bind_some] at hit
          have fresh : k.backing.nextPage = p := Option.some.inj hit
          exact .inr (.inr ⟨Nat.le_of_eq fresh, fresh ▸ Nat.lt_succ_self _⟩)
      · exact .inl ⟨prior, q, hp, hit⟩
    · exact .inl ⟨sp', q, was, hit⟩
  · rintro addr pb ⟨spu, m, vmu, lookup, back, kind, write⟩
    rcases space_modify (k := {k with backing := _}) vmu with ⟨eq, prior, hp, rfl⟩ | ⟨_, was⟩
    · subst eq
      obtain rfl : sp = prior := Option.some.inj (vm.symm.trans hp)
      by_cases here : addr / BackingStore.pageSize = page
      · exfalso
        unfold AddressSpace.mappingAt? AddressSpace.mapping? at lookup
        unfold AddressSpace.mapping? at shownAt
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at lookup shownAt
        obtain ⟨d, _, ⟨start, r⟩, hr, rfl⟩ := lookup
        obtain ⟨d0, _, ⟨start0, r0⟩, hr0, rfl⟩ := shownAt
        rw [here] at hr kind
        have same : (start0, r0) = (start, r) := Option.some.inj (hr0.symm.trans hr)
        cases same
        have clash : AddressSpace.BackingKind.privateFile filePage = .privateAnonymous :=
          hk.symm.trans kind
        cases clash
      · have kept : (sp.setPage page (AddressSpace.Page.ofMapping
            { mapping with backing := some k.backing.nextPage, fileState := .copy })).mappingAt? addr =
            sp.mappingAt? addr := by
          simp only [AddressSpace.mappingAt?, AddressSpace.mapping?, AddressSpace.setPage,
            AddressSpace.region?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify]
          rw [if_neg (by simpa using Ne.symm here)]
        exact .inl ⟨addr, sp, m, hp, kept ▸ lookup, back, kind, write⟩
    · exact .inl ⟨addr, spu, m, was, lookup, back, kind, write⟩

theorem copyFilePages (k : KernelData) (slot : AddressSpaceId) (addr len : Nat) :
    PageStep k (k.copyFilePages slot addr len) := by
  have loop (n page : Nat) (s : KernelData) :
      PageStep s (KernelData.copyFilePages.go slot s page n) := by
    induction n generalizing s page with
    | zero => exact .refl _
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try exact .refl _
      split <;> try exact .refl _
      split <;> try exact .refl _
      cases got : s.copyFilePage slot page with
      | none => exact ih _ _
      | some changed => exact (copyFilePage got).trans (ih _ _)
  unfold KernelData.copyFilePages
  split
  · exact .refl _
  · exact loop _ _ k

theorem copyToUser {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (written : k.copyToUser addr bytes = some u) : PageStep k u := by
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at written
  obtain ⟨task, _, sp, _, mem, store, rfl⟩ := written
  exact (copyFilePages k task.space addr bytes.length).trans (.of_frame (.of_tables rfl rfl
    (fun _ t h => ⟨t, h, rfl⟩) (Nat.le_of_eq (LinuxUserProofs.VM.writeBytes_nextPage store).symm)))

/-- The selected parent mappings after PID 1's own stack grows are the earlier ones or lie at
the allocation cursor. -/
def ParentGrowthSel : Prop :=
  ∀ (k : KernelData) (limits : ResourceLimits) (address start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind),
    StackGrowth.outcome k ⟨0⟩ limits address = .grows start count perm kind →
    ∀ addr pb, ParentPageAt PeerSel (StackGrowth.grow k ⟨0⟩ start count perm kind) addr pb →
      (∃ a, ParentPageAt PeerSel k a pb) ∨ k.backing.nextPage ≤ pb

/-- Stack growth maps the pages at the cursor into one space. -/
theorem grow (k : KernelData) (slot : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind)
    (parent : slot = ⟨0⟩ → ∀ addr pb,
      ParentPageAt PeerSel (StackGrowth.grow k slot start count perm kind) addr pb →
        (∃ a, ParentPageAt PeerSel k a pb) ∨ k.backing.nextPage ≤ pb) :
    PageStep k (StackGrowth.grow k slot start count perm kind) := by
  intro alloc
  by_cases zero : count = 0
  · subst zero
    have same : StackGrowth.grow k slot start 0 perm kind = k := by simp [StackGrowth.grow]
    rw [same]
    exact .refl k
  have next := VM.stackGrowth_nextPage k slot start count perm kind
  have tasks : (StackGrowth.grow k slot start count perm kind).tasks = k.tasks := by
    unfold StackGrowth.grow; split <;> rfl
  have files : (StackGrowth.grow k slot start count perm kind).fileSystem = k.fileSystem := by
    unfold StackGrowth.grow; split <;> rfl
  have origin {id : AddressSpaceId} {sp' : AddressSpace}
      (found : (StackGrowth.grow k slot start count perm kind).space? id = some sp') :
      (slot = id ∧ ∃ sp, k.space? id = some sp) ∨ (slot ≠ id ∧ k.space? id = some sp') := by
    unfold StackGrowth.grow at found
    rw [if_neg (by simpa using zero)] at found
    rcases space_modify found with ⟨eq, mid, was, _⟩ | ⟨ne, was⟩
    · unfold KernelData.mapFreshPages at was
      rcases space_modify (k := (k.allocateZeroed count).2) was with ⟨_, sp, first, _⟩ | ⟨ne, _⟩
      · exact .inl ⟨eq, sp, first⟩
      · exact (ne eq).elim
    · unfold KernelData.mapFreshPages at was
      rcases space_modify (k := (k.allocateZeroed count).2) was with ⟨eq, _⟩ | ⟨_, first⟩
      · exact (ne eq).elim
      · exact .inr ⟨ne, first⟩
  refine ⟨by rw [next]; exact Nat.le_add_right _ _,
    fun i t h => ⟨t, by simpa only [KernelData.task?, tasks] using h, rfl⟩,
    fun p mem => .inl (files ▸ mem), ?_, ?_⟩
  · intro id sp' found q p hit
    rcases origin found with ⟨eq, sp, vm⟩ | ⟨_, was⟩
    · subst eq
      obtain ⟨grown, got, pages⟩ := VM.stackGrowth_pages k slot sp vm start count perm kind
      cases Option.some.inj (got.symm.trans found)
      rw [pages] at hit
      unfold AddressSpace.mapPages at hit
      rw [VM.mapRegion_pages _ _ _ _ zero] at hit
      split at hit
      · rename_i inside
        have fresh : k.backing.nextPage + (q - start) = p := Option.some.inj hit
        have width : q - start < count := by
          have := inside.2
          change q < start + count at this
          omega
        exact .inr (.inr ⟨by rw [← fresh]; exact Nat.le_add_right _ _,
          by rw [← fresh, next]; exact Nat.add_lt_add_left width _⟩)
      · exact .inl ⟨sp, q, vm, hit⟩
    · exact .inl ⟨sp', q, was, hit⟩
  · intro addr pb page
    by_cases own : slot = ⟨0⟩
    · rcases parent own addr pb page with old | fresh
      · exact .inl old
      · refine .inr ⟨fresh, fun mem => Nat.not_le_of_lt (alloc.files pb (files ▸ mem)) fresh, ?_⟩
        intro tid t other found sp' seen q hit
        have was : k.task? tid = some t := by simpa only [KernelData.task?, tasks] using found
        obtain ⟨nz, bound⟩ := alloc.peers tid t other was
        rcases origin seen with ⟨eq, _⟩ | ⟨_, first⟩
        · exact nz (eq.symm.trans own)
        · exact Nat.not_le_of_lt (bound sp' first q pb hit) fresh
    · obtain ⟨spu, m, vmu, rest⟩ := page
      rcases origin vmu with ⟨eq, _⟩ | ⟨_, first⟩
      · exact (own eq).elim
      · exact .inl ⟨addr, spu, m, first, rest⟩

theorem repairWrite {k u : KernelData} {tid : Tid} {trap : Trap}
    (repair : Attempt.repairWrite? k tid trap = some u) : PageStep k u := by
  unfold Attempt.repairWrite? at repair
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at repair
  obtain ⟨_, _, task, _, mapping, _, _, _, copied, got, eq⟩ := repair
  cases eq
  exact (copyFilePage got).trans (.modifyTask _ _ _ (by intro _; rfl))

theorem growStack (parent : ParentGrowthSel) {k u : KernelData} {tid : Tid} {trap : Trap}
    {fails : Bool} (growth : Attempt.growStack? k tid trap fails = some u) : PageStep k u := by
  unfold Attempt.growStack? at growth
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at growth
  obtain ⟨_, _, task, live, outcome⟩ := growth
  split at outcome <;> try contradiction
  rename_i start count perm kind grows
  cases outcome
  refine (grow k task.space start count perm kind ?_).trans (.modifyTask _ _ _ (by intro _; rfl))
  intro own addr pb page
  rw [own] at grows page
  exact parent k _ _ start count perm kind grows addr pb page

/-- A generated instruction pass stores bytes and may mark the selected task trapped. -/
theorem generated (platform : Files.GeneratedPlatformFrame) :
    Files.GeneratedStepRelation PageStep := by
  intro s u tsc fault step
  have frame := platform s u tsc fault step
  obtain ⟨b, delta⟩ := frame.changes
  rcases delta with same | ⟨tid, t, trap, _, found, _, same⟩
  · exact .of_frame (.of_tables (by rw [same]) (by rw [same])
      (by intro i v seen; rw [same] at seen; exact ⟨v, seen, rfl⟩) frame.cursor)
  · exact .of_frame (.of_tables (by rw [same]; rfl) (by rw [same]; rfl) (by
      intro i v seen
      rw [same, task?_setTask] at seen
      split at seen
      · rename_i eq
        subst eq
        cases seen
        exact ⟨t, found, rfl⟩
      · exact ⟨v, seen, rfl⟩) frame.cursor)

/-! ## Signal delivery with default dispositions -/

expose_eqn LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery as peer_finish_signal_eq

private theorem finish {s u : KernelState} {es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) s es interrupted =
      .next u out) : PageStep s.external u.external := by
  rw [peer_finish_signal_eq] at ran
  cases interrupted with
  | none => cases ran; exact .refl _
  | some v => obtain ⟨_, _⟩ := v; cases ran; exact .refl _

private theorem finish_wake {s u : KernelState} {t es out interrupted}
    (ran : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
      {s with external := if (s.external.task? t).any (·.sharedSignalWake) then
        s.external.modifyTask t fun task => {task with sharedSignalWake := false} else s.external}
      es interrupted = .next u out) : PageStep s.external u.external := by
  split at ran
  · refine PageStep.trans ?_ (finish ran)
    exact modifyTask _ _ _ (by intro _; rfl)
  · exact finish ran

theorem dequeue {k : KernelData} {tid : Tid} {t : Task} {info : Signal.Info}
    (found : k.task? tid = some t) : PageStep k (Files.dequeueSignal k tid t info) := by
  unfold Files.dequeueSignal
  split
  · dsimp only
    refine PageStep.trans
      (setTask k tid {t with pendingSignals := t.pendingSignals.erase info} found rfl) ?_
    exact modifyTask _ _ _ (by intro _; rfl)
  · dsimp only
    refine PageStep.trans (modifyProcess k t.process
      fun p => {p with sharedPending := p.sharedPending.erase info}) ?_
    exact modifyTask _ _ _ (by intro _; rfl)

theorem deliverUpTo {p : Machine.Platform} (fuel : Nat) {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignalsUpTo p fuel s t es intr growth = .next u out) :
    PageStep s.external u.external := by
  induction fuel generalizing s with
  | zero =>
    rw [Engine.deliverSignalsUpTo] at ran
    exact finish_wake ran
  | succ fuel ih =>
    rw [Engine.deliverSignalsUpTo] at ran
    dsimp only at ran
    split at ran <;> try exact finish_wake ran
    rename_i task isTask
    split at ran <;> try exact finish_wake ran
    rename_i info selected
    split at ran <;> try contradiction
    rename_i proc isProc
    let k := Files.dequeueSignal s.external t task info
    have prior : PageStep s.external k := dequeue isTask
    have next := (Files.dequeue_signal_frame (info := info) ready isTask).2
    have retry (later : Engine.deliverSignalsUpTo p fuel {s with external := k} t es intr growth =
        .next u out) := prior.trans (ih next later)
    split at ran
    · exact retry ran
    · rename_i notIgnored
      have isDefault : (proc.action info.number).handler = Signal.SIG_DFL := by
        rcases ready.actions _ _ isProc _ with default | ignored
        · exact default
        · simp [Signal.Action.ignores, ignored] at notIgnored
      simp only [isDefault, bne_self_eq_false, Bool.false_eq_true, ite_false] at ran
      change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
        Step.Result.next u out at ran
      by_cases protected_ : (k.unkillable task.process && !Signal.unblockable info.number) = true
      · rw [ite_eq_left protected_] at ran
        exact retry ran
      · rw [ite_eq_right protected_] at ran
        cases act : Signal.defaultAction info.number <;> rw [act] at ran <;> try contradiction
        exact prior.trans (kill (s := {s with external := k}) next.root
          (Option.map_eq_some_iff.mp next.init) ran)

theorem refresh {k after : KernelData} {tid : Tid} (ran : Rseq.refresh k tid = .ok after) :
    PageStep k after :=
  Files.refresh_relation PageStep PageStep.refl PageStep.trans PageStep.copyToUser
    (fun _ _ => modifyTask _ _ _ (by intro _; rfl)) (fun _ _ => modifyTask _ _ _ (by intro _; rfl)) ran

theorem userReturn {s u : KernelState} {tid : Tid} {es out}
    (step : Rseq.onUserReturn tid (.next s es) = .next u out) : PageStep s.external u.external := by
  simp only [Rseq.onUserReturn] at step
  cases ran : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok k =>
    rw [ran] at step
    cases step
    unfold Rseq.refreshIfNotified at ran
    split at ran
    · exact refresh ran
    · cases ran; exact .refl _

private theorem withRefresh {s u : KernelState} {tid out} {result : Step.Result}
    (run : Rseq.onUserReturn tid result = .next u out)
    (preserve : ∀ {v es}, result = .next v es → PageStep s.external v.external) :
    PageStep s.external u.external := by
  cases result with
  | next v es => exact (preserve rfl).trans (userReturn run)
  | _ => cases run

theorem deliver {p : Machine.Platform} {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external)
    (ran : Engine.deliverSignals p s t es intr growth = .next u out) :
    PageStep s.external u.external := by
  unfold Engine.deliverSignals at ran
  apply withRefresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch <;> first | exact deliverUpTo _ ready dispatch | exact finish dispatch
  · exact finish dispatch

/-! ## The schedule decision -/

private structure Switch (k u : KernelData) : Prop where
  pages : PageStep k u
  host : u.hostFacts = k.hostFacts
  groups : u.processes = k.processes
  thread : ∀ tid, (u.task? tid).map Task.process = (k.task? tid).map Task.process
  space : ∀ tid, (u.task? tid).map Task.space = (k.task? tid).map Task.space

private theorem Switch.initial (k : KernelData) : Switch k k :=
  ⟨.refl _, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

private theorem Switch.current {k u : KernelData} (prior : Switch k u) (current : Option Tid) :
    Switch k {u with current} :=
  ⟨prior.pages.trans (PageStep.current _ _), prior.host, prior.groups, prior.thread, prior.space⟩

private theorem Switch.set {k u : KernelData} (prior : Switch k u) (tid : Tid) (task : Task)
    (same : (k.task? tid).map Task.process = some task.process)
    (sameSpace : (k.task? tid).map Task.space = some task.space) : Switch k (u.setTask tid task) := by
  obtain ⟨old, found, eq⟩ := Option.map_eq_some_iff.mp ((prior.space tid).trans sameSpace)
  refine ⟨prior.pages.trans (setTask u tid task found eq), prior.host, prior.groups, ?_, ?_⟩
  · intro other
    rw [task?_setTask]
    split
    · rename_i h; subst h; exact same.symm
    · exact prior.thread _
  · intro other
    rw [task?_setTask]
    split
    · rename_i h; subst h; exact sameSpace.symm
    · exact prior.space _

private theorem Switch.ready {k u : KernelData} (prior : Switch k u) (old : Files.DeliveryReady k) :
    Files.DeliveryReady u := by
  refine ⟨prior.host ▸ old.root, (prior.thread _).trans old.init, ?_⟩
  intro id p got
  exact old.actions _ _ (by simpa only [KernelData.process?, prior.groups] using got)

private def switchPost (k : KernelData) : Step.Result → Prop
  | .next u _ => PageStep k u.external
  | _ => True

private theorem switchDeliver {k : KernelData} {s : KernelState} {p t es intr}
    (h : Switch k s.external) (old : Files.DeliveryReady k) :
    switchPost k (Engine.deliverSignals p s t es intr) := by
  cases run : Engine.deliverSignals p s t es intr with
  | next u out => exact h.pages.trans (deliver (h.ready old) run)
  | _ => trivial

private theorem switchKill {k : KernelData} {s : KernelState} {tid pid status}
    (h : Switch k s.external) (old : Files.DeliveryReady k) : switchPost k (match
      (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
      | .next u es => if (u.external.task? tid).any (·.exitWork.isSome) then
          .next {u with external.current := some tid} es else .next u es
      | x => x) := by
  cases ran : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status with
  | next u es =>
    have ready := h.ready old
    have kept := h.pages.trans (kill ready.root (Option.map_eq_some_iff.mp ready.init) ran)
    dsimp only
    split
    · exact kept.trans (PageStep.current _ _)
    · exact kept
  | _ => trivial

set_option maxHeartbeats 1200000 in
private theorem schedulePost {s : KernelState} (p : Machine.Platform) (t : Tid)
    (ready : Files.DeliveryReady s.external) : switchPost s.external (Engine.schedule p s t) := by
  unfold Engine.schedule
  simp only [Id.run]
  cases ht : s.external.taskAt? t with
  | none => trivial
  | some ref =>
    dsimp only
    have found : s.external.task? t = some ref.task := Option.get_mem ref.present
    have target : (s.external.task? t).map Task.process = some ref.task.process := by
      rw [found]; rfl
    have targetSpace : (s.external.task? t).map Task.space = some ref.task.space := by
      rw [found]; rfl
    by_cases current : (s.external.current == some t) = true
    · rw [ite_eq_left current]
      cases ref.task.phase <;> first | exact PageStep.refl _ | trivial
    rw [ite_eq_right current]
    by_cases busy : (ref.task.phase == .exec && ((s.external.process? ref.task.process).bind (·.groupExit)).isNone &&
      !s.external.onlyThread t ref.task.process) = true
    · rw [ite_eq_left busy]; trivial
    · rw [ite_eq_right busy]
      let finish (k : KernelData) (incoming : Option Machine.ThreadContext)
          (interrupted : Option (BitVec 64 × Syscalls.Errno)) : Step.Result := Id.run do
        let k := {k with current := some t}
        if ref.task.exitWork.isSome then return .next {s with external := k} []
        if let some status := (s.external.process? ref.task.process).bind (·.groupExit) then
          match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) {s with external := k} ref.task.process status [] false with
          | .next next events =>
            if (next.external.task? t).any (·.exitWork.isSome) then
              return .next {next with external.current := some t} events
            return .next next events
          | result => return result
        match incoming with
        | none => return .next {s with external := k} []
        | some context => return Engine.deliverSignals p {context.installUser s with
            external := k.setTask t {ref.task with phase := .user}} t [] interrupted
      have tail (k : KernelData) (kept : Switch s.external k) (i j) : switchPost s.external (finish k i j) := by
        have selected := kept.current (some t)
        unfold finish
        simp only [Id.run]
        split
        · exact selected.pages
        · split
          · exact switchKill (s := {s with external := {k with current := some t}}) selected ready
          · cases i with
            | none => exact selected.pages
            | some c =>
              apply switchDeliver (s := {c.installUser s with external := ({k with current := some t} : KernelData).setTask t {ref.task with phase := .user}}) _ ready
              exact selected.set t _ target targetSpace
      let outgoing (i : Option Machine.ThreadContext) (j : Option (BitVec 64 × Syscalls.Errno)) :
          Step.Result := Id.run do
        let mut kernel := s.external
        if let some current := kernel.current then
          let some task := kernel.task? current | return .reject
          match task.phase with
          | .user =>
            let outgoing := Machine.ThreadContext.capture s
            if outgoing.inShadow then return .reject
            if Machine.debugPending s then return .gap (.feature "a pending debug trap")
            if s.CPL != 3 then return .reject
            kernel := kernel.setTask current { Rseq.scheduleRefresh task with phase := .parked outgoing }
          | .starting _ _ | .exiting _ | .exec => pure ()
          | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ => return .reject
        return finish kernel i j
      have out (i j) : switchPost s.external (outgoing i j) := by
        have parked {tid task} (found : s.external.task? tid = some task) :
            Switch s.external (s.external.setTask tid {Rseq.scheduleRefresh task with phase := .parked (Machine.ThreadContext.capture s)}) :=
          (Switch.initial _).set tid _ (by rw [found]; rfl) (by rw [found]; rfl)
        unfold outgoing
        simp only [Id.run]
        repeat' first | exact tail _ (.initial _) _ _ | exact tail _ (parked (by assumption)) _ _ | trivial | split
      cases ph : ref.task.phase <;> simp only [pure_bind] <;> first
        | trivial
        | exact out none none
        | (rename_i ctx; exact out (some ctx) none)
        | (rename_i entry code; exact out (some (entry.complete code.result)) (some (entry.context.get .rax, code)))
        | (by_cases ext : ((s.external.process? ref.task.process).bind (·.groupExit)).isSome = true <;>
           simp only [ext, ite_true] <;> first | trivial | exact out none none)

/-- The schedule decision, with a live global init and default or ignored dispositions. -/
theorem schedule {s u : KernelState} {tid es} (ready : Files.DeliveryReady s.external)
    (step : Engine.step P s (.schedule tid) = .next u es) : PageStep s.external u.external := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  have post := schedulePost P tid ready
  rw [step] at post
  exact post

/-! ## The run decision -/

theorem trapped {s u : KernelState} {p t trap failing events}
    (ref : KernelData.TaskAt s.external t)
    (root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ task, s.external.task? pid1 = some task ∧ task.process = .namespaceInit)
    (defaulted : ∀ proc, s.external.process? ref.task.process = some proc →
      ∀ signal, Engine.forcedHandler proc ref.task signal = none)
    (step : Engine.trapped p s ref trap failing = .next u events) :
    PageStep s.external u.external := by
  unfold Engine.trapped at step
  dsimp only [Id.run, bind, pure] at step
  split at step <;> try contradiction
  rename_i proc present
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i signal chosen
  rw [defaulted proc present signal] at step
  exact kill root init step

/-- The run decision: generated passes, private-file copies, stack growth, syscall entry and a
default trap. -/
theorem run (platform : Files.GeneratedPlatformFrame) (parent : ParentGrowthSel)
    {s u : KernelState} {i es} (process : Pid1ProcessFacts s.external)
    (actions : Files.defaultActions s.external)
    (step : Engine.step P s (.run i) = .next u es) : PageStep s.external u.external := by
  obtain kept | ⟨tid, task, after, trap, ref, _, _, ran, _, prior, done_⟩ :=
    Files.run_relation_or_trapped PageStep
      (fun i t => Files.attempt_relation PageStep PageStep.trans (generated platform)
        repairWrite (growStack parent) i t)
      (fun caller _ prior => prior.trans (setTask _ _ _ (Option.get_mem caller.present) (by rfl))) step
  · exact kept
  · obtain ⟨root, groups, threads⟩ := Files.attempt_processes platform i task (.inr (.inr ⟨trap, ran⟩))
    apply prior.trans
    apply trapped ref (root.trans process.rootNamespace) _ _ done_
    · obtain ⟨t, found, group, _, _⟩ := process.task
      apply Option.map_eq_some_iff.mp
      rw [threads, found, Option.map_some, group]
    · intro p present sig
      have before : s.external.process? ref.task.process = some p := by
        simpa only [KernelData.process?, groups] using present
      rcases actions _ _ before sig with default | ignored
      · simp [Engine.forcedHandler, default]
      · simp [Engine.forcedHandler, ignored]

/-! ## Completion of a returning call -/

end PageStep

end ProvableZdr.Gate.Proof
