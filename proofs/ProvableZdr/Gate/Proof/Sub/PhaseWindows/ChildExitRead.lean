import ProvableZdr.Gate.Proof.Sub.IoRetry.Frame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ExitCleanupGrowth
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildReadsIO
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.IsolationResume
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerGrowth
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerRetry
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerReply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify
import ProvableZdr.Gate.Proof.Machine.Quiet.ExitNotifyFrame
import ProvableZdr.Gate.Proof.Machine.PrefixExitExec
import ProvableZdr.Gate.Proof.Machine.ChildExit
import ProvableZdr.Gate.Proof.CrossTaskWalk

/-! # A child's `exit_group` keeps PID 1's pages and bytes

Row 231 of `ChildExecExitRead`, in two forms:
* `exitGroup_readOn`: `HandlerReadOn [231]`, which says PID 1's readable bytes stay;
* `exitGroup_rowIso`: the page-row form, which is the `RowIso [231]` spelled out (the
  isolation and the page bounds, `IsolationProof.Isolated`).

Why a walk instead of reusing rows and frames: `PrefixExitExec.exitGroup_peer` gives `AvoidRel`,
which keeps only the measured BSS (`BssStep`). The exit frames (`Departs`, `Procs.ExitGroupCall`,
`KernelFrame.ExitRelease`) state task and table rows, not the backing bytes of PID 1's other
pages. So we carry `ExitKept` (a `ParentReads`, `Keeps`, and PID 1 live in space 0) through the
generic `exit_group` frame `Extra.ExitGroupFrame.group`. Each exit stage and the
group commit is closed from its existing frame lemma:
* cleanup: `Procs.exit_cleanup_stores` (user stores only) with `ParentReads.of_stores` and
  `storeEdits_keeps`;
* release: `release_spaces` and `release_referenced_bytes` (PID 1 holds its space, so its pages
  stay referenced), plus a cursor fold `release_cursor` over `ReleaseRules`;
* notify: `retire_storage`, `Retirement.rest`, `Quiet.ExitNotify.finished` (the storage is
  unchanged), and `Departs.finished` (PID 1's row);
* commit: `KernelFrame.Stored.groupExit` and `ProcessExitCommit.initRows`;
* stack retries: `ParentReads.grow` and `retryGrow_keeps`, with the target from
  `PrefixExitExec.exitGroupBody_peer`. -/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs Walk
open Sub.ExecIsolation.IsolationProof

/-! ## The walk invariant -/

/-- PID 1 is live in space 0. -/
def Pid1Held (k : KernelData) : Prop :=
  ∃ t, k.task? pid1 = some t ∧ t.space = ⟨0⟩ ∧ t.holdsResources = true

theorem Pid1Held.of_row {k u : KernelData} (old : Pid1Held k) (row : u.task? pid1 = k.task? pid1) :
    Pid1Held u :=
  let ⟨t, found, zero, holds⟩ := old
  ⟨t, row.trans found, zero, holds⟩

/-- One kernel edit of the walk: PID 1's mapped bytes stay, the isolation and page bounds stay,
and PID 1 stays live in space 0. -/
structure ExitStep (k u : KernelData) : Prop where
  reads : ParentReads k u
  keeps : Keeps k u
  held : Pid1Held k → Pid1Held u
  parent : ChildReadsIO.Space0Plain k → u.space? ⟨0⟩ = k.space? ⟨0⟩

/-- The walk invariant from `base`. -/
structure ExitKept (base k : KernelData) : Prop where
  reads : ParentReads base k
  keeps : Keeps base k
  held : Pid1Held k

namespace ExitStep

theorem trans {a b c : KernelData} (ab : ExitStep a b) (bc : ExitStep b c) : ExitStep a c :=
  ⟨ab.reads.trans bc.reads, ab.keeps.trans bc.keeps, bc.held ∘ ab.held, fun plain =>
    (bc.parent (plain.of_eq (ab.parent plain))).trans (ab.parent plain)⟩

/-- An edit that keeps the space table, the file pages, every task's space and the store. -/
theorem stored {k u : KernelData} (spaces : u.spaces = k.spaces) (files : u.fileSystem = k.fileSystem)
    (tasks : TaskSpaceOrigins k u) (store : u.backing = k.backing) (held : Pid1Held k → Pid1Held u) :
    ExitStep k u :=
  have step : PageStep k u := .of_frame (.of_tables spaces files tasks
    (Nat.le_of_eq (congrArg BackingStore.nextPage store).symm))
  have vm : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
    change u.spaces.get? ⟨0⟩ = k.spaces.get? ⟨0⟩; rw [spaces]
  ⟨.of_same step vm store, .same step vm, held, fun _ => vm⟩

theorem refl (k : KernelData) : ExitStep k k :=
  .stored rfl rfl (fun _ t hit => ⟨t, hit, rfl⟩) rfl id

theorem current (k : KernelData) (sel : Option Tid) : ExitStep k {k with current := sel} :=
  .stored rfl rfl (fun _ t found => ⟨t, found, rfl⟩) rfl (fun held => held.of_row rfl)

theorem restore (k : KernelData) (sel : Option Tid) : ExitStep {k with current := sel} k :=
  .stored rfl rfl (fun _ t found => ⟨t, found, rfl⟩) rfl (fun held => held.of_row rfl)

/-- The caller's row is rewritten in place and the selection cleared. -/
theorem mark (k : KernelData) (tid : Tid) (f : Task → Task) (keeps : ∀ t, (f t).space = t.space)
    (off : tid ≠ pid1) : ExitStep k {k.modifyTask tid f with current := none} :=
  (ExitStep.stored (k := k) (u := k.modifyTask tid f) rfl rfl
    ((privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.origins_modify)
      (fun _ t found => ⟨t, found, rfl⟩) tid f keeps) rfl
    (fun held => held.of_row (by
      first
        | rw [LinuxUserProofs.task?_modifyTask, if_neg off]
        | rw [LinuxUserProofs.task?_modifyTask, ite_eq_right off]
        | simp [LinuxUserProofs.task?_modifyTask, off]))).trans (current _ none)

end ExitStep

namespace ExitKept

theorem refl (k : KernelData) (held : Pid1Held k) : ExitKept k k :=
  ⟨.refl k, fun old alloc => ⟨old, alloc⟩, held⟩

theorem step {base k u : KernelData} (old : ExitKept base k) (s : ExitStep k u) : ExitKept base u :=
  ⟨old.reads.trans s.reads, old.keeps.trans s.keeps, s.held old.held⟩

theorem grow {base k : KernelData} {id start count : Nat} {stack : AddressSpace.Mapping}
    (old : ExitKept base k) (valid : ValidGrowthTarget k id start count)
    (upper : k.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack) :
    ExitKept base (StackGrowth.grow k ⟨id⟩ start count stack.permissions stack.kind) :=
  ⟨old.reads.trans (ParentReads.grow valid upper), old.keeps.trans (retryGrow_keeps upper),
    old.held.of_row (by simp only [KernelData.task?, (Quiet.grow k ⟨id⟩ start count stack.permissions stack.kind).tasks])⟩

theorem idle {base k : KernelData} (old : ExitKept base k) : ExitKept base {k with current := none} :=
  old.step (.current k none)

theorem unidle {base k : KernelData} (old : ExitKept base {k with current := none}) : ExitKept base k :=
  old.step (.restore k none)

end ExitKept

/-! ## Release: PID 1's space and the referenced pages stay, the cursor does not move back -/

/-- The cursor and the device facts that the release fold needs. -/
private abbrev Cursor (k g : KernelData) : Prop :=
  k.backing.nextPage ≤ g.backing.nextPage ∧ VM.NoKvm g ∧ OnlyVsockSockets g

/-- Adapted from `Machine/KernelFrame/Teardown.lean:147-169` (`spaceRules`), for the cursor. -/
private theorem cursorRules (k : KernelData) : ReleaseRules k (Cursor k) := by
  constructor
  · intro g h id f
    exact ⟨h.1, ⟨h.2.1.files, h.2.1.vms⟩, h.2.2⟩
  · intro g h time last eq
    rcases eq with rfl | rfl
    · exact ⟨h.1, ⟨h.2.1.files, h.2.1.vms⟩, h.2.2⟩
    · refine ⟨?_, ⟨h.2.1.files, h.2.1.vms⟩, h.2.2⟩
      have next : ((privconst% LinuxUser.ProcessExit LinuxUser.KernelData.retainBacking)
          {g with time}).backing.nextPage = g.backing.nextPage := by
        run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
          `LinuxUser.ProcessExit `LinuxUser.KernelData.retainBacking))))
        rfl
      rw [next]; exact h.1
  · rintro g fd h ⟨next, events⟩ one
    have kept := release_checked_storage h.2.1 h.2.2 one
    exact (show Cursor k next from
      ⟨by rw [kept.backing]; exact h.1, kept.free, kept.sockets⟩)
  · rintro g fd h ⟨next, events⟩ one
    have kept := release_file_storage h.2.1 h.2.2 one
    exact (show Cursor k next from
      ⟨by rw [kept.backing]; exact h.1, kept.free, kept.sockets⟩)
  · intro g h t sp ft fs _ _ _
    exact ⟨h.1, ⟨h.2.1.files, h.2.1.vms⟩, h.2.2⟩

theorem release_cursor {k u : KernelData} {task es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : k.backing.nextPage ≤ u.backing.nextPage :=
  (release_fold (cursorRules k) ⟨Nat.le_refl _, free, sockets⟩ ran).1

/-- The departed task's release, with PID 1 still holding its space. -/
theorem release_step {k u : KernelData} {task es} (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (held : Pid1Held k) (ran : k.releaseDepartedE [task] = .ok (u, es)) : ExitStep k u := by
  have spaces := release_spaces free sockets ran
  have bytes := release_referenced_bytes free sockets ran
  have cursor := release_cursor free sockets ran
  obtain ⟨t, found, zero, holds⟩ := held
  have keep0 : u.space? ⟨0⟩ = k.space? ⟨0⟩ := by
    rw [← zero]; exact spaces.held pid1 t found holds
  have tasks (i : Tid) : u.task? i = k.task? i := by simp only [KernelData.task?, spaces.tasks]
  have frame : PageFrame k u :=
    ⟨cursor, fun i t' got => ⟨t', (tasks i).symm.trans got, rfl⟩, fun p mem => .inl (spaces.fs ▸ mem),
      fun id sp' got q p page => .inl ⟨sp', q, spaces.origin id sp' got, page⟩,
      fun addr pb ⟨sp, m, vm, rest⟩ => .inl ⟨addr, sp, m, spaces.origin _ _ vm, rest⟩⟩
  refine ⟨⟨fun alloc => alloc.step frame, fun alloc a m pb mapped kind back safe => ?_⟩,
    Keeps.same (.of_frame frame) keep0, fun _ => ⟨t, (tasks pid1).trans found, zero, holds⟩, fun _ => keep0⟩
  have now : (u.space? ⟨0⟩).bind (·.mappingAt? a) = some m := by rw [keep0]; exact mapped
  obtain ⟨sp, vm, hit⟩ := Option.bind_eq_some_iff.mp now
  exact ⟨now, safe.of_pageFrame frame, bytes pb (.of_mapping vm hit back)⟩

/-! ## Notify -/

theorem retire_step {k : KernelData} {tid pid} (ret : Retirement k (VM.retireExitTask k tid pid) tid)
    (off : tid ≠ pid1) : ExitStep k (VM.retireExitTask k tid pid) := by
  obtain ⟨spaces, store, _⟩ := retire_storage k tid pid
  have files : (VM.retireExitTask k tid pid).fileSystem = k.fileSystem :=
    congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd ret.rest)))
  refine ExitStep.stored spaces files ?_ store (fun held => held.of_row (by rw [ret.task, ite_eq_right off]))
  intro i t got
  rw [ret.task] at got
  split at got
  · contradiction
  · exact ⟨t, got, rfl⟩

theorem finish_step {k u : KernelData} {pid status reported events}
    (finish : k.finishProcess pid status reported = .ok (u, events)) : ExitStep k u := by
  have same : Quiet.ExitNotify.resources u = Quiet.ExitNotify.resources k :=
    Quiet.ExitNotify.finished rfl finish
  have files : u.fileSystem = k.fileSystem := congrArg Prod.fst (congrArg Prod.snd same)
  have store : u.backing = k.backing := congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd same))
  have spaces : u.spaces = k.spaces :=
    congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd (congrArg Prod.snd same)))
  have departs := Departs.finished finish
  refine ExitStep.stored spaces files (finishProcessFrame finish).taskSpace store ?_
  rintro ⟨t, found, zero, holds⟩
  obtain ⟨new, got, _, _, still, _⟩ := departs.init t found
  obtain ⟨old, was, space, _⟩ := departs.tasks pid1 new got
  cases Option.some.inj (was.symm.trans found)
  exact ⟨new, got, space.trans zero, still holds⟩

/-! ## One exit stage and the group commit -/

/-- One exit stage of the caller. -/
theorem stage_step {c last : Context} {child tid task work clear out}
    (a : ExitGroupCall.Active child c.kernel) (held : Pid1Held c.kernel) (off : tid ≠ pid1)
    (sel : c.kernel.current = some tid) (row : c.kernel.task? tid = some task)
    (_ph : task.phase = .exiting work) (ran : (Exit.advance work clear).run c = .ok (out, last)) :
    ExitStep c.kernel last.kernel := by
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_, mid, next, stores, shape⟩ := exit_cleanup_stores a.handler.facts.waits sel row st ran
    have tasks : mid.tasks = c.kernel.tasks := by cases MemoryFrame.of_stores stores; rfl
    rw [shape]
    exact ExitStep.trans
      ⟨ParentReads.of_stores stores off (fun i got => Option.some.inj (got.symm.trans sel)),
        storeEdits_keeps stores, fun held => held.of_row (by simp only [KernelData.task?, tasks]),
        fun plain => ChildReadsIO.stores_space0 plain stores⟩
      (ExitStep.mark mid tid (fun t => {t with phase := .exiting next}) (fun _ => rfl) off)
  | release =>
    obtain ⟨_, events, released⟩ := exit_release_raw sel row st ran
    have first := ExitStep.mark c.kernel tid
      (fun t => {t with phase := .exiting {work with stage := .notify}}) (fun _ => rfl) off
    exact first.trans (release_step ⟨a.handler.noKvm.files, a.handler.noKvm.vms⟩
      (fun sid sock got => a.sockets sid sock got) (first.held held) released)
  | notify =>
    obtain ⟨_, status, reported, events, ret, finish⟩ :=
      exit_notify_exact a.handler.facts off sel row st ran
    exact (retire_step ret off).trans (finish_step finish)

private abbrev exitOrigins := @(privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)

/-- The commit of the caller's group (the caller is its only member). -/
theorem commit_step {child k tid task} (h : ExitGroupCall.Active child k) (off : tid ≠ pid1)
    (row : k.task? tid = some task) (p : Process) (status : ExitStatus) :
    ExitStep k (VM.startGroupExitMembers k task.process p status (k.threadsInOrder task.process)) := by
  have diff : task.process ≠ .namespaceInit := fun eq => off
    (congrArg ProcessId.leaderTid ((h.handler.facts.leaders _ _ row).symm.trans eq))
  obtain ⟨initRow, _⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitCommit ProvableZdr.Gate.Proof.Procs.ExitGroupCall.initRows)
      off diff (ExitGroupCall.members h.handler.facts.leaders row) p status
  have kept := KernelFrame.Stored.groupExit k task.process p status (k.threadsInOrder task.process)
  have files : (VM.startGroupExitMembers k task.process p status (k.threadsInOrder task.process)).fileSystem =
      k.fileSystem := by
    have := congrArg KernelData.fileSystem kept.fields; exact this
  exact ExitStep.stored kept.spaces files (exitOrigins (fun _ t found => ⟨t, found, rfl⟩) _ _ _ _)
    kept.backing (fun held => held.of_row initRow)

/-! ## The handler -/

private abbrev exitGroupBody :=
  @(privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec ProvableZdr.Gate.Proof.PrefixExitExec.exitGroupBody_peer)

/-- A child's `exit_group` handler, with its stack retries. -/
theorem exitGroup_parent {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ExitKept s.external r.kernel ∧ r.kernel.space? ⟨0⟩ = s.external.space? ⟨0⟩ := by
  obtain ⟨child, facts⟩ := mi.procs
  obtain ⟨cur, found, _⟩ := pendingSyscall_lookup call
  have prior : ExitGroupCall.Active child s.external := .of_machine mi facts
  have held : Pid1Held s.external := by
    obtain ⟨t, row, _, alive, _⟩ := mi.pid1.pid1Process.task
    exact ⟨t, row, pk.bssValid.pid1Space t row, by simp [Task.holdsResources, alive]⟩
  have hni : call.task.process ≠ .namespaceInit := fun eq => off
    (congrArg ProcessId.leaderTid ((facts.leaders _ _ found).symm.trans eq))
  let Q (k : KernelData) := ExitKept s.external k ∧ k.space? ⟨0⟩ = s.external.space? ⟨0⟩
  have stageQ : Extra.ExitGroupFrame.PreservesStage Q := by
    intro who c last id t work clear out active old peer sel row ph one
    have actual := ExitKept.unidle (k := c.kernel) old.1
    have frame := stage_step active actual.held peer sel row ph one
    exact ⟨(actual.step frame).idle, (frame.parent ((ChildReadsIO.Space0Plain.of_prefix pk).of_eq old.2)).trans old.2⟩
  have commitQ : Extra.ExitGroupFrame.PreservesCommit Q := by
    intro who k id t active old peer row p status
    have frame := commit_step active peer row p status
    exact ⟨((ExitKept.unidle (k := k) old.1).step frame).idle,
      (frame.parent ((ChildReadsIO.Space0Plain.of_prefix pk).of_eq old.2)).trans old.2⟩
  rw [nr] at ran
  refine And.left (Walk.dispatch_noKvm (R := fun v => Q v ∧ VM.NoKvm v) And.right
    (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ?_ ran)
  intro last out body
  refine stack_retries_with
    (S := fun k => Grows s.external k ∧ ExitGroupCall.Active child k ∧ PrefixData k ∧ Q k)
    (Q := fun _ k => Q k ∧ VM.NoKvm k) ⟨.refl, prior, pk, .refl _ held, rfl⟩ ?_ ?_ body
  · rintro c id start count rem stack ⟨growth, active, pc, kept⟩ failed boundary
    have qc := growth.quiet
    have here : c.kernel.task? tid = some call.task := by
      simpa only [KernelData.task?, qc.tasks] using found
    have valid := (exitGroupBody (P := fun _ => True) pc active.handler.ready (qc.current.trans cur) here off hni).2 failed
    obtain ⟨atFault, peer, t, peerFacts, selected, row, other, fault⟩ :=
      PrefixExitExec.exitGroup_fault pc active.handler.ready (qc.current.trans cur) here off hni failed
    have owns := ExitCleanupGrowth.owner peerFacts.waits selected row fault
    have distinct : (⟨0⟩ : AddressSpaceId) ≠ ⟨id⟩ := by
      intro eq
      apply peerFacts.peer_space_ne_zero other row
      exact (congrArg AddressSpaceId.mk owns).symm.trans eq.symm
    have parent := (Sub.IoRetry.Grown.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind).peers ⟨0⟩ distinct
    exact ⟨growth.grow _ _ _ _ boundary, active.grow .., prefix_at_growth pc valid boundary,
      kept.1.grow valid boundary, parent.trans kept.2⟩
  · rintro c u value ⟨growth, active, pc, kept⟩ run
    have qc := growth.quiet
    have here : c.kernel.task? tid = some call.task := by
      simpa only [KernelData.task?, qc.tasks] using found
    have frame := (Extra.ExitGroupFrame.group (Q := Q) stageQ commitQ active ⟨kept.1.idle, kept.2⟩
      (qc.current.trans cur) here off run).2
    exact ⟨⟨ExitKept.unidle (k := u.kernel) frame.1, frame.2⟩,
      (((exitGroupBody (P := fun _ => True) pc active.handler.ready (qc.current.trans cur) here off hni).1 run).1.prefixData
        pc).noKvm⟩

theorem exitGroup_kept {s : KernelState} {tid answers r} (mi : MachineInv s) (pk : PrefixData s.external)
    (call : KernelData.PendingSyscall s.external tid) (off : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ExitKept s.external r.kernel :=
  (exitGroup_parent mi pk call off nr ran).1

/-! ## Row 231 -/

/-- **Row 231, read form**: `HandlerReadOn [231]`. -/
theorem exitGroup_readOn {h s w answers a b} (inv : Invariant installed h s w) (mi : MachineInv s)
    (pk : PrefixData s.external) (read : Control.gateByte s a = some b)
    (readonly : ReadOnlyIsolatedAt s.external a) : HandlerReadOn [231] s answers a b := by
  intro tid r call child _ member ran
  have kept := exitGroup_kept mi pk call child (BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)) ran
  obtain ⟨t', row', zero', _⟩ := kept.held
  obtain ⟨t, row, _⟩ := mi.pid1.pid1Process.task
  refine kept.reads.readable (u := {s with external := r.kernel}) inv mi pk.bssValid ?_ read readonly
  change (r.kernel.task? pid1).map Task.space = (s.external.task? pid1).map Task.space
  rw [row', row]
  exact congrArg some (zero'.trans (pk.bssValid.pid1Space t row).symm)

/-- **Row 231, page form**: `RowIso [231]` (`Sub/CatalogFrames/PageRows.lean`), with
its binders in the same order. -/
theorem exitGroup_rowIso {h s w answers tid r} (call : KernelData.PendingSyscall s.external tid)
    (_inv : Invariant installed h s w) (mi : MachineInv s) (pk : PrefixData s.external)
    (child : tid ≠ pid1) (_pending : s.external.pendingSyscall? tid = some call)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [231])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (old : Isolated s.external) : Isolated r.kernel :=
  (exitGroup_kept mi pk call child (BitVec.eq_of_toNat_eq (List.mem_singleton.mp member)) ran).keeps.apply old

end ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead
