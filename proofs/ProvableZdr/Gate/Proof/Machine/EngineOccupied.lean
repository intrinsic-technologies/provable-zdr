import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorHandler
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.Pid1RunFrame
import ProvableZdr.Gate.Proof.Machine.Quiet.Exec
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # Engine descriptor occupancy across one accepted edge

The engine-occupancy section (`pendingExecSetup` through `engineOccupied_of_frames`), so that
`InvariantExtra.engineOccupied_step` is proved from the shared kernel frame
(`KernelFrame.engine_descriptor_handler`, `KernelFrame.engine_descriptor_retry`).
-/

namespace ProvableZdr.Gate.Proof.EngineOccupied
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- At a pending exec the measured gate wrapper rules out the pending dup2
position, and the failure wrappers rule out syscall 59. -/
theorem pendingExecSetup {h s tid} (src : SourceFacts h s) (child : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid)
    (exec : Engine.syscallNumber call.entry.context = 59) : Extra.SetupTable s tid 3 := by
  have pre : childExecutable s tid ≠ some 4 := by
    intro engine
    have allowed := (src.machine.childCalls.engine.pending tid child call engine).1.allowed
    rw [exec] at allowed
    exact absurd allowed (by decide)
  obtain ⟨pc, ret, row⟩ := (src.machine.childCalls.gate.pending tid child call pre).row
  rw [exec] at row
  have row59 : ∀ pair ∈ Coverage.syscallRows, pair.2 = 59 → pair.1 = 0x400255 := by decide
  have site : pc = 0x400255 := BitVec.eq_of_toNat_eq (row59 _ row rfl)
  have resumePc : call.entry.returnPoint.rip.toNat = 0x400257 := by rw [ret, site]; rfl
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
  let r : Extra.Resume := ⟨true, call.entry.returnPoint.rip.toNat, call.entry.context⟩
  have saved : Extra.taskResume? s tid = some r := by simp [Extra.taskResume?, found, phase, r]
  obtain ⟨j, setup, pos⟩ := src.extra.childSetup tid r child pre saved
  rcases pos with ⟨impossible, _⟩ | ⟨_, k, _, pc, _⟩ | ⟨rfl, _⟩ | failure
  · cases impossible
  · exact absurd (resumePc.symm.trans pc) (by decide)
  · exact setup
  · rcases failure with ⟨impossible, _⟩ | ⟨w, member, _, _, _, ⟨impossible, _⟩ | ⟨_, pc, _⟩⟩
    · cases impossible
    · cases impossible
    · have sites : ∀ w ∈ Extra.failWrappers, 0x400257 ≠ w.sys + 2 := by decide
      exact (sites w member (resumePc.symm.trans pc)).elim

/-- The source record supplies the exact pre-exec table required by the
model's exec preservation lemma, including both underlying pipe descriptions. -/
theorem execSource {h s tid} (src : SourceFacts h s) (child : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid)
    (exec : Engine.syscallNumber call.entry.context = 59) : Quiet.ExecSource s tid := by
  obtain ⟨task, table, input, output, a, b, fin, fout, found, tabled, hin, pin, _, hout, pout, _,
    distinct, _, flags, fd0, fd1, fd2, _, _⟩ := pendingExecSetup src child call exec
  obtain ⟨init, initAt, group, _, _⟩ := src.machine.pid1.pid1Process.task
  have apart := peerGroup_of_mi src.machine tid task child found
  refine ⟨task, table, found, tabled, ⟨init, initAt, fun eq => apart (eq.symm.trans group)⟩,
    input, output, ?_, a, b, fin, fout, hin, pin, hout, pout, distinct⟩
  let stdio : Std.TreeMap Nat DescriptorEntry :=
    (((∅ : Std.TreeMap Nat DescriptorEntry).insert 0 ⟨input,false⟩).insert 1
      ⟨output,false⟩).insert 2 ⟨output,false⟩
  change table.closeOnExec.descriptors.toList = stdio.toList
  apply Std.TreeMap.equiv_iff_toList_eq.mp
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro fd
  simp only [FileTable.closeOnExec, Std.TreeMap.getElem?_filter']
  match fd with
  | 0 => rw [show table.descriptors[0]? = _ from fd0 (by decide)]; rfl
  | 1 => rw [show table.descriptors[1]? = _ from fd1 (by decide)]; rfl
  | 2 => rw [show table.descriptors[2]? = _ from fd2 (by decide)]; rfl
  | n + 3 =>
    have absent : stdio[n + 3]? = none := rfl
    rw [absent]
    cases slot : table.descriptors[n + 3]? with
    | none => rfl
    | some entry =>
      have flag := flags (n + 3) entry slot
      cases eq : entry.closeOnExec with
      | false => exact (Nat.not_lt_of_ge (Nat.le_add_left 3 n) (flag.mp eq)).elim
      | true => simp [eq]

private theorem active_iff (t : Task) :
    t.exitWork = none ↔ ∀ w, t.phase ≠ .exiting w := by
  cases ph : t.phase <;> simp [Task.exitWork, ph]

private theorem occupied_of_selectors {s u : KernelState} (old : Extra.EngineOccupied s)
    (exe : ∀ id, (u.external.space? id).bind (·.executable) = (s.external.space? id).bind (·.executable))
    (parents : ∀ id t, u.external.task? id = some t →
      ∃ b, s.external.task? id = some b ∧ t.space = b.space ∧ t.fileTable = b.fileTable)
    (queues : ScheduleRows.ActiveQueues s.external u.external)
    (tables : u.external.fileTables = s.external.fileTables)
    (files : u.external.openFiles = s.external.openFiles) : Extra.EngineOccupied u := by
  intro tid t child found live image fd member
  obtain ⟨b, was, space, table⟩ := parents tid t found
  obtain ⟨prior, was', queue⟩ := queues.tasks tid t found
  cases Option.some.inj (was.symm.trans was')
  have active := (active_iff b).mp (queue ((active_iff t).mpr live)).1
  have oldImage := (childExecutable_of_task exe found was space).symm.trans image
  simpa only [descriptorFile?, found, was, Option.bind_eq_bind, Option.bind_some,
    table, KernelData.fileTable?, tables, files] using old tid b child was active oldImage fd member

private theorem selectors {k u} (rows : ChildKept k u) {id t} (found : u.task? id = some t) :
    ∃ b, k.task? id = some b ∧ t.space = b.space ∧ t.fileTable = b.fileTable := by
  obtain ⟨b, was, keeps⟩ := rows.tasks id t found
  exact ⟨b, was, keeps.1, keeps.2.1⟩

private theorem occupied_of_rows {s u : KernelState} (old : Extra.EngineOccupied s)
    (rows : ChildKept s.external u.external) (queues : ScheduleRows.ActiveQueues s.external u.external)
    (tables : u.external.fileTables = s.external.fileTables)
    (files : u.external.openFiles = s.external.openFiles) : Extra.EngineOccupied u :=
  occupied_of_selectors old rows.exe (fun _ _ => selectors rows) queues tables files

private theorem runQueues {s u : KernelState} {i es} (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : ScheduleRows.ActiveQueues s.external u.external := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  apply (Files.run_relation_or_trapped ScheduleRows.ActiveQueues ?_ ?_ step).elim id
  · rintro ⟨_, task, mid, trap, ref, _, _, ran, _, prior, trapped⟩
    obtain ⟨proc, signal, _, _, rfl⟩ := accepted_trap_groupExit mi task ran ref trapped
    exact prior.trans (ScheduleRows.group_exit mid.external ref.task.process proc
      (.killed signal true) (mid.external.threadsInOrder ref.task.process)).queues
  · intro a v tid inputs task ran
    have groups := (Files.attempt_processes platform inputs task ran).2.1
    constructor
    · intro q t found
      have eq := attempt_signalFrame platform.signalFrame q inputs task ran
      rw [found, Option.map_some] at eq
      obtain ⟨b, was, sig⟩ := Option.map_eq_some_iff.mp eq
      have work := congrArg (fun x => x.2.1) sig
      have queue := congrArg (fun x => x.2.2.1) sig
      exact ⟨b, was, fun live => ⟨work.trans live, by
        rw [show b.pendingSignals = _ from queue]; exact fun _ mem => mem⟩⟩
    · intro q p row
      exact ⟨p, by simpa only [KernelData.process?, groups] using row, .refl p⟩
  · intro k v tid caller entry kept
    apply kept.trans (ScheduleRows.ActiveQueues.setTask _ _ _ (TaskAt.lookup caller.toTaskAt) ?_)
    exact fun _ => ⟨by simp [Task.exitWork, Procs.user_of_isUser caller.user], fun _ mem => mem⟩

theorem occupied_run {s u : KernelState} {i es} (mi : MachineInv s) (old : Extra.EngineOccupied s)
    (step : Engine.step P s (.run i) = .next u es) : Extra.EngineOccupied u := by
  have fds := Pid1Cases.run_frame mi step
  have queues := runQueues mi step
  rcases ChildKept.run ProvableZdr.Gate.FrameProofs.generatedPlatformFrame mi.pid1.pid1Process
      mi.defaultActions step with kept | ⟨tid, mid, caller, entry, _, kept, callerAt, eq⟩
  · exact occupied_of_rows old kept queues fds.tables fds.opened
  · apply occupied_of_selectors old (fun id => by rw [eq]; exact kept.exe id) _ queues fds.tables fds.opened
    intro id t found
    rw [eq, task?_setTask] at found
    split at found
    · subst id
      cases found
      exact selectors (t := caller) kept callerAt
    · exact selectors kept found

theorem occupied_schedule {s u : KernelState} {tid es} (mi : MachineInv s)
    (old : Extra.EngineOccupied s) (step : Engine.step P s (.schedule tid) = .next u es) :
    Extra.EngineOccupied u := by
  have rows := ScheduleRows.schedule (ready_of_mi mi) step
  exact occupied_of_rows old (ChildKept.schedule (ready_of_mi mi) step) rows.queues rows.tables rows.opened

/-- Final syscall completion has exact descriptor tables and open files.
The exit-work guard is transported through any delivered signal. -/
theorem occupied_complete {s u : KernelState} {tid es} {r : Syscalls.Result}
    (old : Extra.EngineOccupied {s with external := r.kernel}) (ready : Files.DeliveryReady r.kernel)
    (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Extra.EngineOccupied u := by
  have rows := ScheduleRows.complete ready noRestore done_
  exact occupied_of_rows old (ChildKept.complete ready noRestore done_) rows.queues rows.tables rows.opened

/-- On cleanup, release or notify, the only source child is already exiting.
Every surviving child in the handler's kernel is still exiting. -/
theorem occupied_exit {h s w tid t work answers r u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (current : s.external.current = some tid)
    (found : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Extra.EngineOccupied u := by
  obtain ⟨departs, out⟩ := ChildCases.childExitDeparts inv mi current found phase ran
  apply occupied_complete _ (departs.ready (ready_of_mi mi)) out.1 done_
  intro other task child hit live
  obtain ⟨b, was, fields⟩ := departs.tasks other task hit
  obtain ⟨index, facts⟩ := mi.procs
  have notInit : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨init, initAt, _, alive, _⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (found.symm.trans initAt)
    exact (active_iff t).mp alive work phase
  have atIndex {id : Tid} {task : Task} (ne : id ≠ pid1) (atTask : s.external.task? id = some task) :
      some id = index := (facts.domain.task id
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some atTask))).resolve_left ne
  have same := Option.some.inj ((atIndex child was).trans (atIndex notInit found).symm)
  subst other
  cases Option.some.inj (was.symm.trans found)
  obtain ⟨next, exits⟩ := fields.2.2.2.2.2.2.1 work phase
  exact (live next exits).elim

/-- A network event may update an epoll payload. Its socket view preserves
the presence of every open-file row in the descriptor lookup. -/
theorem occupied_network {s u : KernelState} {id ev es} (old : Extra.EngineOccupied s)
    (step : Engine.step P s (.network id ev) = .next u es) : Extra.EngineOccupied u := by
  obtain ⟨tasks, spaces, _, _, tables, _⟩ := network_child_tables step
  intro tid t child found live image fd member
  have was : s.external.task? tid = some t := by simpa only [KernelData.task?, tasks] using found
  have oldImage := (childExecutable_congr tasks spaces tid).symm.trans image
  obtain ⟨f, held⟩ := old tid t child was live oldImage fd member
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at held ⊢
  obtain ⟨prior, was', tab, tableAt, entry, slot, file⟩ := held
  cases Option.some.inj (was.symm.trans was')
  have presence := congrArg (fun v : EngineProjection.EngineSocketView => (v.file entry.openFileId).isSome)
    (EngineProjection.network_view step)
  simp only [EngineProjection.engineSocketView, Option.isSome_map, file, Option.isSome_some] at presence
  obtain ⟨after, opened⟩ := Option.isSome_iff_exists.mp presence
  exact ⟨after, t, found, tab, by simpa only [KernelData.fileTable?, tables] using tableAt,
    entry, slot, opened⟩

/-- A descriptor entry with a backing open file. Its payload can change during I/O. -/
abbrev ResolvedEntry := KernelFrame.ResolvedEntry

private theorem resolved_iff {s : KernelState} {tid fd} :
    (∃ f, descriptorFile? s tid fd = some f) ↔ ∃ entry, ResolvedEntry s.external tid fd entry := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff, ResolvedEntry, KernelFrame.ResolvedEntry]
  constructor
  · rintro ⟨f, t, ht, table, tab, e, slot, openFile⟩
    exact ⟨e, t, table, f, ht, tab, slot, openFile⟩
  · rintro ⟨e, t, table, f, ht, tab, slot, openFile⟩
    exact ⟨f, t, ht, table, tab, e, slot, openFile⟩

private theorem execSource_entry {s tid fd} (source : Quiet.ExecSource s tid) (mem : fd ∈ [0,1,2]) :
    ∃ entry, ResolvedEntry s.external tid fd entry ∧ entry.closeOnExec = false := by
  obtain ⟨t, table, ht, tab, _, input, output, kept, _, _, fin, fout, hin, _, hout, _⟩ := source
  have slot (n : Nat) (e : DescriptorEntry)
      (row : (n, e) ∈ [(0,⟨input,false⟩), (1,⟨output,false⟩), (2,⟨output,false⟩)]) :
      table.descriptors.get? n = some e := by
    rw [← kept] at row
    have h := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp row
    simp only [FileTable.closeOnExec, Std.TreeMap.getElem?_filter'] at h
    exact (Option.filter_eq_some_iff.mp h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨_, ⟨t, table, fin, ht, tab, slot 0 ⟨input,false⟩ (by simp), hin⟩, rfl⟩
  · exact ⟨_, ⟨t, table, fout, ht, tab, slot 1 ⟨output,false⟩ (by simp), hout⟩, rfl⟩
  · exact ⟨_, ⟨t, table, fout, ht, tab, slot 2 ⟨output,false⟩ (by simp), hout⟩, rfl⟩

/-- Local kernel facts still needed on a handler or retry. A live engine is either an
existing one whose resolved entries survive or the caller of this edge's exec, whose
non-close-on-exec entries survive. A retry cannot take the latter branch. -/
abbrev EngineDescriptorFrame := KernelFrame.EngineDescriptorFrame

private theorem occupied_of_frame {s : KernelState} {k : KernelData} {exec : Tid → Prop}
    (old : Extra.EngineOccupied s) (frame : EngineDescriptorFrame s k exec)
    (source : ∀ tid, tid ≠ pid1 → exec tid → Quiet.ExecSource s tid) :
    Extra.EngineOccupied {s with external := k} := by
  intro tid task child row live engine fd mem
  apply resolved_iff.mpr
  rcases frame tid task child row live engine with ⟨⟨b, was, active, image⟩, carry⟩ | ⟨hit, carry⟩
  · obtain ⟨e, resolved⟩ := resolved_iff.mp (old tid b child was active image fd mem)
    exact ⟨e, carry fd mem e resolved⟩
  · obtain ⟨e, resolved, flag⟩ := execSource_entry (source tid child hit) mem
    exact ⟨e, carry fd mem e resolved flag⟩

/-- Reduction of the original claim to the forward rows of the actual syscall handler
and retry. The source record supplies the exec setup; exit stages and signal delivery
are discharged here, including the case where a departing TID disappears. -/
theorem engineOccupied_of_frames {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (_target : MachineInv u) (step : Engine.step P s d = .next u es)
    (handler : ∀ {tid answers r} (call : KernelData.PendingSyscall s.external tid),
      d = .reply answers → s.external.pendingSyscall? tid = some call →
      Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      EngineDescriptorFrame s r.kernel (fun id => id = tid ∧ Engine.syscallNumber call.entry.context = 59))
    (retry : ∀ {tid answers r}, d = .resume tid answers → Syscalls.run s.external answers (Syscalls.resume tid)
      (Engine.cpuInfo P) = .ok r → EngineDescriptorFrame s r.kernel (fun _ => False)) :
    Extra.EngineOccupied u := by
  have mi := src.machine
  have old := src.extra.engineOccupied
  cases d with
  | run i => exact occupied_run mi old step
  | schedule tid => exact occupied_schedule mi old step
  | network id ev => exact occupied_network old step
  | trigger id answers => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal id => exact (Pid1Phase.reapExternal inv mi step).elim
  | resume tid answers =>
    obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
    exact occupied_of_frame old (retry rfl ran) (fun _ _ h => h.elim)
  | reply answers =>
    rcases reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, cur, branch⟩
    · obtain ⟨_, facts⟩ := mi.procs
      simp [KernelData.notifyParent, facts.noNotification] at notify
    · rcases branch with ⟨call, r, pending, ran, done_⟩ | ⟨t, work, r, hit, phase, ran, done_⟩ |
        ⟨t, r, hit, phase, _, _⟩ | ⟨t, ctx, address, _, hit, phase, _, _⟩
      · obtain ⟨⟨_, ready, normal⟩, _⟩ := ChildCases.handlerKept inv mi pending ran
        apply occupied_complete _ ready normal done_
        apply occupied_of_frame old (handler call rfl pending ran)
        rintro _ child ⟨rfl, exec⟩
        exact execSource src child call exec
      · exact occupied_exit inv mi cur hit phase ran done_
      · exact (ChildCases.noExecPhase mi hit phase).elim
      · exact (src.extra.prefixRest.noStarting tid t ctx address hit phase).elim

end ProvableZdr.Gate.Proof.EngineOccupied

namespace ProvableZdr.Gate.Proof.InvariantExtra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Engine descriptors 0–2 stay occupied across one accepted edge: forward descriptor
persistence for the actual syscall (`KernelFrame.engine_descriptor_handler`) or retry
(`KernelFrame.engine_descriptor_retry`) discharges both inputs of
`EngineOccupied.engineOccupied_of_frames`. -/
theorem engineOccupied_step {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision}
    {u : KernelState} {es : List Event} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Extra.EngineOccupied u :=
  EngineOccupied.engineOccupied_of_frames inv src target step
    (fun call => KernelFrame.engine_descriptor_handler inv src.machine step call)
    (fun _ ran => KernelFrame.engine_descriptor_retry src.machine ran)

end ProvableZdr.Gate.Proof.InvariantExtra
