import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunFrameSource
import ProvableZdr.Gate.Proof.Machine.Extra.IoDispatch
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs Sub.ChildExecPath

/-- The physical frame of a reporter, including a pending or blocked entry. -/
def ReporterSavedFrame (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop :=
  ForkMemory s tid ∧ ChildProcessor s tid ∧
    (∀ r, taskResume? s tid = some r → r.ctx.get .rsp = setupSp r.pc) ∧
    SessionFrame s tid p ∧ SavedOperands s tid p

private theorem reporter_number {s : KernelState} {tid p j}
    (held : Holds rules tid p (.reporter j) s) (call : KernelData.PendingSyscall s.external tid) :
    Engine.syscallNumber call.entry.context = 1 ∨ Engine.syscallNumber call.entry.context = 34 ∨
      Engine.syscallNumber call.entry.context = 231 := by
  have atTask : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  rcases held.1.1.1 _ atTask with ⟨bad, _⟩ | ⟨w, mem, _, _, _, ⟨bad, _⟩ | ⟨_, _, nr⟩⟩
  · cases bad
  · cases bad
  · have numbers : ∀ w ∈ failWrappers, w.nr = 1 ∨ w.nr = 34 ∨ w.nr = 231 := by decide
    have n : (Engine.syscallNumber call.entry.context).toNat = w.nr := by
      simpa only [entryView, Engine.syscallNumber, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using nr
    rcases numbers w mem with h | h | h
    · exact .inl (BitVec.toNat_inj.mp (n.trans h))
    · exact .inr (.inl (BitVec.toNat_inj.mp (n.trans h)))
    · exact .inr (.inr (BitVec.toNat_inj.mp (n.trans h)))

private theorem outside_of_exit {u : KernelState} {tid}
    (exit_ : u.external.task? tid = none ∨ ∃ t work, u.external.task? tid = some t ∧ t.phase = .exiting work) :
    Outside u tid := by
  intro t found
  rcases exit_ with absent | ⟨after, work, hit, phase⟩
  · cases absent.symm.trans found
  · cases Option.some.inj (hit.symm.trans found)
    exact .inr ⟨work, phase⟩

private theorem frame_blocked {s u : KernelState} {tid p wait}
    (old : ReporterSavedFrame s tid p) (call : KernelData.PendingSyscall s.external tid)
    (machine : u = {s with external := u.external})
    (spaces : u.external.spaces = s.external.spaces) (back : u.external.backing = s.external.backing)
    {after : Task} (hit : u.external.task? tid = some after) (space : after.space = call.task.space)
    (blocked : after.phase = .blocked call.entry wait) : ReporterSavedFrame u tid p := by
  obtain ⟨_, source, issued⟩ := pendingSyscall_lookup call
  have same : taskResume? u tid = taskResume? s tid := by simp [taskResume?, hit, blocked, source, issued]
  have bytes (a : Nat) : taskByte u tid a = taskByte s tid a := by
    simp only [taskByte, hit, source, Option.bind_eq_bind, Option.bind_some, space, KernelData.space?, spaces, back]
  obtain ⟨mem, cpu, stack, session, saved⟩ := old
  refine ⟨mem.of_tables spaces back ?_, ⟨?_, ?_⟩, ?_, ?_, saved.of_saved same bytes⟩
  · intro t found
    cases Option.some.inj (hit.symm.trans found)
    exact ⟨_, source, space⟩
  · intro _ _
    obtain ⟨ready, setup⟩ := cpu.cpu _ source
    exact machine ▸ And.intro (ready.external _) (setup.external _)
  · intro t found
    cases Option.some.inj (hit.symm.trans found)
    have thread := cpu.thread _ source
    rw [issued] at thread
    rw [blocked]
    exact thread
  · simpa only [same] using stack
  · simpa only [SessionFrame, same, taskBytes, bytes] using session

private theorem reporter_pause_reply {s u : KernelState} {tid p answers es} (mi : MachineInv s)
    (old : ReporterSavedFrame s tid p) {call : KernelData.PendingSyscall s.external tid}
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 34)
    (step : Engine.step P s (.reply answers) = .next u es) : ReporterSavedFrame u tid p := by
  have allow : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict, mi.seccomp tid call.task (Option.get_mem call.present)]
  simp only [Engine.step, call.selected, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
    pending, Engine.replySyscall, allow, nr] at step
  cases ran : Syscalls.execute s.external 34 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | error stop => rw [ran] at step; cases stop <;> contradiction
  | ok r =>
    rw [ran] at step
    obtain ⟨eq, blocked⟩ := KernelFrame.pause_kernel call ran
    let t := {call.task with phase := Task.Phase.blocked call.entry .pause}
    let k := s.external.setTask tid t
    have states : u = {s with external := {k with current := none}} ∨
        u = {s with external := {Rseq.scheduleRefreshFor k tid with current := none}} := by
      simp only [Engine.completeSyscall, blocked, Rseq.guardTransition] at step
      rw [eq] at step
      repeat' first | contradiction | (cases step; first | exact .inl rfl | exact .inr rfl) | split at step
    have found : k.task? tid = some t := by simp [k, task?_setTask]
    rcases states with rfl | rfl
    · exact frame_blocked old call rfl rfl rfl found rfl rfl
    · have refreshed : (Rseq.scheduleRefreshFor k tid).task? tid = some (Rseq.scheduleRefresh t) := by
        simp [Rseq.scheduleRefreshFor, task?_modifyTask, found]
      exact frame_blocked old call rfl rfl rfl refreshed rfl rfl


/-- The full RDI in the saved packet names an occupied pre-exec descriptor. Its
narrowing by the VFS selects that same descriptor. -/
private theorem marker_descriptor {s : KernelState} {tid p} (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (gate : childExecutable s tid ≠ some 4)
    (pkt : MarkerWriteEntry s tid p call.entry) :
    ∃ table, ∃ d : Syscalls.Files.DescriptorContext s.external table,
      s.external.currentFileTable? = some table ∧
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = d.descriptor ∧
      d.openFile = Llama2c.pipeFile p.status 1 := by
  obtain ⟨id, fd, opened⟩ := pkt.file
  obtain ⟨current, task, _⟩ := pendingSyscall_lookup call
  cases tbl : s.external.fileTable? call.task.fileTable with
  | none => simp [descriptorId, task, tbl] at fd
  | some table =>
    simp only [descriptorId, task, tbl, Option.bind_eq_bind, Option.bind_some] at fd
    cases slot : table.descriptors.get? p.statusFd with
    | none => rw [slot] at fd; contradiction
    | some desc =>
      rw [slot] at fd
      cases Option.some.inj fd
      have classified := mi.childFds.gate tid call.task table p.statusFd desc _ other task gate tbl slot opened
      have small : p.statusFd < 2^32 := by
        cases flag : desc.closeOnExec with
        | false => rcases classified.1 flag with ⟨h, _⟩ | ⟨h | h, _⟩ <;> rw [h] <;> decide
        | true =>
          rcases classified.2 flag with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hi, _⟩
          all_goals first | (rw [h]; decide) | exact Nat.lt_of_le_of_lt hi (by decide : 7 < 2^32)
      refine ⟨table, ⟨p.statusFd, desc, _, slot, opened⟩, ?_, ?_, rfl⟩
      · simp [KernelData.currentFileTable?, KernelData.currentTask?, current, task, tbl]
      · change _ = p.statusFd
        rw [BitVec.toNat_setWidth, pkt.fd, Nat.mod_eq_of_lt small]

private theorem completed_register (e : SyscallEntry) (val : BitVec 64) (r : Syntax.Reg)
    (ne : r.fin.val ≠ 0) : (e.complete val).get r = e.context.get r := by
  change (e.context.set .rax val).get r = _
  simp only [Machine.ThreadContext.get, Machine.ThreadContext.set]
  exact Vector.getElem_set_ne _ _ (by exact ne.symm)

private theorem write_return_saved {s u : KernelState} {tid p} (call : KernelData.PendingSyscall s.external tid)
    (old : SavedOperands s tid p) (pkt : MarkerWriteEntry s tid p call.entry) {val : BitVec 64}
    (resume : ∀ r, taskResume? u tid = some r → r = contextView (call.entry.complete val))
    (bytes : ∀ a, taskByte u tid a = taskByte s tid a) : SavedOperands u tid p := by
  have before : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have pc : (contextView (call.entry.complete val)).pc = 0x400170 := congrArg BitVec.toNat pkt.rip
  have regs := completed_register call.entry val
  constructor
  · intro r hit atDup
    cases resume r hit
    rcases atDup with ⟨_, h⟩ | ⟨h, _⟩
    · rw [pc] at h; contradiction
    · cases h
  · intro svc r hit atSvc
    cases resume r hit
    rcases atSvc with ⟨_, h⟩ | ⟨h, _⟩
    · rw [pc] at h; cases svc <;> cases h
    · cases h
  · intro r hit _
    cases resume r hit
    exact (congrArg BitVec.toNat (regs .rdi (by decide))).trans pkt.fd
  · intro r hit w mem inside
    cases resume r hit
    rcases inside with ip | ⟨bad, _⟩
    · have word := old.reporterReturn _ before w mem (.inl ip)
      simpa only [contextView, entryView, regs .rsp (by decide), taskBytes, bytes] using word
    · cases bad
  · intro r hit
    cases resume r hit
    refine ⟨fun h => by rw [pc] at h; contradiction, fun h => by rw [pc] at h; contradiction, fun _ => ?_⟩
    simpa only [contextView, Engine.syscallArguments, regs .rsi (by decide), regs .rsp (by decide),
      regs .rdx (by decide)] using And.intro pkt.buffer pkt.count
  · intro r hit
    cases resume r hit
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · rw [pc] at h; exact (by decide : 0x400170 ∉ ([0x405dc0, 0x405dc8, 0x405dcd] : List Nat)) h |>.elim
    · simpa only [contextView, Engine.syscallArguments, bytes, regs .rsi (by decide), regs .rbp (by decide)] using pkt.byte


private theorem frame_write_return {s u : KernelState} {tid p r val es}
    (call : KernelData.PendingSyscall s.external tid) (old : ReporterSavedFrame s tid p)
    (pkt : MarkerWriteEntry s tid p call.entry) (rows : ChildReplied s.external r.kernel)
    (after : ChildKept r.kernel u.external) (ready : Files.DeliveryReady r.kernel)
    (free : NoRseq s) (spaces : u.external.spaces = s.external.spaces)
    (back : u.external.backing = s.external.backing) (returns : r.outcome = .returns val)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Outside u tid ∨ ReporterSavedFrame u tid p := by
  obtain ⟨caller, delivery⟩ := returning_delivery returns done_
  let v := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry val)
  let t := {caller.task with phase := Task.Phase.user}
  have row : v.external.task? tid = some t := by simp [v, t, Engine.resumeSyscall, task?_setTask]
  obtain ⟨_, orig, issued⟩ := pendingSyscall_lookup call
  obtain ⟨_, found, calling⟩ := pendingSyscall_lookup caller
  obtain ⟨prior, source, _, _, calls, _⟩ := rows.tasks tid caller.task found
  cases Option.some.inj (orig.symm.trans source)
  have entry : caller.entry = call.entry := Task.Phase.syscall.inj ((calls _ calling).1.symm.trans issued)
  have safe : Files.DeliveryReady v.external :=
    (privconst% ProvableZdr.Gate.Contracts.Coverage.ReplyWalk ProvableZdr.Gate.Proof.Coverage.resumed_ready)
      (s := s) ready caller _
  have noRseq (task : Task) (hit : v.external.task? tid = some task) : task.rseq = none := by
    cases Option.some.inj (row.symm.trans hit)
    exact (rows.tasks tid caller.task found).elim fun q ⟨hq, _, _, _, _, no⟩ => no (free tid q hq)
  have phases := (PhaseFrame.delivery safe noRseq delivery).1
  have overlay : u = {v with external := u.external} := (delivery_cpu safe delivery).resolve_right (by
    rintro ⟨_, _, bad, _⟩; cases bad)
  have machine : u = {(call.entry.complete val).installUser s with external := u.external} := by
    rw [← entry]
    exact overlay
  have ctx : Machine.ThreadContext.capture u = call.entry.complete val := by
    exact (congrArg Machine.ThreadContext.capture machine).trans (VM.capture_install (call.entry.complete val) s)
  cases present : u.external.task? tid with
  | none => exact .inl (outside_of_exit (.inl present))
  | some task =>
    cases exitWork : task.exitWork with
    | some work =>
      have phase : task.phase = .exiting work := by
        cases eq : task.phase <;> simp [Task.exitWork, eq] at exitWork
        all_goals first | contradiction | (subst_vars; rfl)
      exact .inl (outside_of_exit (.inr ⟨_, _, present, phase⟩))
    | none =>
      obtain ⟨before, hv, samePhase⟩ := phases tid task present exitWork
      cases Option.some.inj (row.symm.trans hv)
      have user : task.phase = .user := samePhase
      have resumed (q : Resume) (hit : taskResume? u tid = some q) : q = contextView (call.entry.complete val) := by
        simp only [taskResume?, present, Option.bind_eq_bind, Option.bind_some, user, ctx] at hit
        split at hit <;> cases hit
        rfl
      obtain ⟨mid, hm, kept⟩ := after.tasks tid task present
      obtain ⟨first, hf, space, _⟩ := rows.tasks tid mid hm
      cases Option.some.inj (orig.symm.trans hf)
      have sid := kept.1.trans space
      have bytes (a : Nat) : taskByte u tid a = taskByte s tid a := by
        simp only [taskByte, present, orig, Option.bind_eq_bind, Option.bind_some, sid, KernelData.space?, spaces, back]
      have atTask : taskResume? s tid = some (entryView call.entry) :=
        (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
      obtain ⟨mem, cpu, stack, session, saved⟩ := old
      obtain ⟨controls, setup⟩ := cpu.cpu _ orig
      right
      refine ⟨mem.of_tables spaces back ?_, ⟨?_, ?_⟩, ?_, ?_, write_return_saved call saved pkt resumed bytes⟩
      · intro q hq
        cases Option.some.inj (present.symm.trans hq)
        exact ⟨_, orig, sid⟩
      · intro _ _
        exact machine ▸ And.intro (controls.install _ 3 _ _) (setup.install _ 3 _ _)
      · intro q hq
        cases Option.some.inj (present.symm.trans hq)
        rw [user]
        have rest := cpu.thread _ orig
        rw [issued] at rest
        exact fun _ => machine ▸ rest val s u.external controls
      · intro q hq
        cases resumed q hq
        exact (completed_register _ _ .rsp (by decide)).trans (stack _ atTask)
      · intro q hq
        cases resumed q hq
        obtain ⟨base, word⟩ := session _ atTask
        exact ⟨(congrArg BitVec.toNat (completed_register _ _ .rbx (by decide))).trans base,
          fun i hi => (bytes _).trans (word i hi)⟩


private theorem frame_write_block {s u : KernelState} {tid p r es}
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (old : ReporterSavedFrame s tid p)
    (rows : ChildReplied s.external r.kernel) (spaces : u.external.spaces = s.external.spaces)
    (back : u.external.backing = s.external.backing) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : ReporterSavedFrame u tid p := by
  have empty := Std.TreeMap.contains_of_isEmpty (a := tid) (rows.files.execs mi.childCalls.gate.noExec)
  have shape : ∃ t e reason, r.kernel.task? tid = some t ∧ t.phase = .blocked e reason ∧
      u = {s with external := {Rseq.scheduleRefreshFor r.kernel tid with current := none}} := by
    simp only [Engine.completeSyscall, blocked, Rseq.guardTransition, empty, Bool.false_and,
      Bool.false_eq_true, ite_false] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    cases done_
    exact ⟨_, _, _, by assumption, rfl, rfl⟩
  obtain ⟨task, e, reason, found, waiting, eq⟩ := shape
  obtain ⟨_, orig, issued⟩ := pendingSyscall_lookup call
  obtain ⟨t, source, space, _, _, waits, _⟩ := rows.tasks tid task found
  cases Option.some.inj (orig.symm.trans source)
  have same : call.entry = e := by
    rcases waits e (.inl ⟨reason, waiting⟩) with before | ⟨was, _⟩
    · rcases before with ⟨_, bad⟩ | ⟨_, bad⟩ <;> rw [issued] at bad <;> contradiction
    · exact Task.Phase.syscall.inj (issued.symm.trans was)
  have visible : u.external.task? tid = some (Rseq.scheduleRefresh task) := by
    rw [eq]
    change (Rseq.scheduleRefreshFor r.kernel tid).task? tid = _
    simp [Rseq.scheduleRefreshFor, task?_modifyTask, found]
  exact frame_blocked old call (by rw [eq]) spaces back visible space (same ▸ waiting)


/-- The handler-level memory claim needed for the reporter's scalar write. -/
private def MarkerWriteStorage : Prop :=
  ∀ {s : KernelState} {tid p answers r}, MachineInv s → tid ≠ pid1 →
    ∀ call : KernelData.PendingSyscall s.external tid, childExecutable s tid ≠ some 4 →
      MarkerWriteEntry s tid p call.entry →
      Syscalls.execute s.external 1 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
      r.kernel.spaces = s.external.spaces ∧ r.kernel.backing = s.external.backing

private theorem reporter_own_reply_of_storage (marker_write_storage : MarkerWriteStorage)
    {h s w u tid p j n answers es}
    (_inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (gate : childExecutable s tid ≠ some 4)
    (held : Holds rules tid p (.reporter j) s) (_next : Holds rules tid p (.reporter n) u)
    (old : ReporterSavedFrame s tid p) (step : Engine.step P s (.reply answers) = .next u es) :
    Outside u tid ∨ ReporterSavedFrame u tid p := by
  have mi := src.machine
  obtain ⟨cur, hit, phase⟩ := pendingSyscall_lookup call
  obtain ⟨actual, pending, _, _⟩ := pendingSyscall?_of cur hit phase
  rcases reporter_number held actual with write | pause | group
  · have before : taskResume? s tid = some (entryView actual.entry) :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) actual
    have pkt := markerWriteEntry held old.2.2.2.2 before write
    have allow : Engine.seccompVerdict s.external actual = .allow := by
      simp [Engine.seccompVerdict, mi.seccomp tid actual.task (Option.get_mem actual.present)]
    simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false,
      pending, Engine.replySyscall, allow] at step
    cases ran : Syscalls.execute s.external (Engine.syscallNumber actual.entry.context)
        (Engine.syscallArguments actual.entry.context) answers (Engine.cpuInfo P) with
    | error stop => rw [ran] at step; cases stop <;> contradiction
    | ok r =>
      rw [ran] at step
      have listed : (Engine.syscallNumber actual.entry.context).toNat ∈ closedReplyNumbers := by rw [write]; decide
      have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
      obtain ⟨handled, quiet⟩ := Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi actual)
        (KernelFrame.ioctlSite mi actual) listed ran
      obtain ⟨sp, b⟩ := marker_write_storage mi other actual gate pkt (write ▸ ran)
      have stored := KernelFrame.handler_storage_all mi actual pending ran step
      have spaces := stored.spaces.trans sp
      have back := stored.backing.trans b
      cases out : r.outcome with
      | returns val =>
        have dr := handled.ready ready
        have after := (KernelFrame.completion dr quiet.1 step).child
        exact frame_write_return actual old pkt handled.replied after dr mi.childCalls.rseq spaces back out step
      | blocked => exact .inr (frame_write_block mi actual old handled.replied spaces back out step)
      | exits => exact .inl (outside_of_exit (exiting_target out step))
      | executes ip sp => exact (quiet.2 ip sp out).elim
      | restores ctx fp => exact (quiet.1 ctx fp out).elim
  · exact .inr (reporter_pause_reply mi old pending pause step)
  · exact .inl (outside_of_exit (exitGroup_target mi other pending group step).2)


namespace MarkerStorage
open Syscalls

/-- Only the selected task can perform the copy. If a fatal signal deselects
it, subsequent operations have no user buffer to access. -/
private structure View (base : KernelData) (sid : AddressSpaceId) (k : KernelData) : Prop where
  spaces : k.spaces = base.spaces
  backing : k.backing = base.backing
  actor : ∀ t, k.currentTask? = some t → t.space = sid
  ready : Files.DeliveryReady k
  clean : VM.NoKvm k

private theorem View.tables {base sid k u} (h : View base sid k)
    (space : u.spaces = k.spaces := by rfl) (bytes : u.backing = k.backing := by rfl)
    (task : u.currentTask? = k.currentTask? := by rfl)
    (safe : Files.DeliveryReady u := by exact ⟨h.ready.root, h.ready.init, h.ready.actions⟩)
    (free : VM.NoKvm u := by first | exact ⟨h.clean.files, h.clean.vms⟩ | exact VM.noKvm_mapEpolls h.clean _) :
    View base sid u := ⟨space.trans h.spaces, bytes.trans h.backing, task ▸ h.actor, safe, free⟩

/-- A packet either advances with the memory view or stops without requesting
a stack extension. Both parts compose across the pipe's input choices. -/
private structure Packet (S : KernelData → Prop) {α : Type} (op : SysM α) : Prop where
  ok : Files.WriteActions.KernelKeeps S op
  grows : ∀ {c : Context} {sid a n rem}, S c.kernel →
    op.run c ≠ .error (.input (.grewStack sid a n rem))

namespace Packet
variable {S : KernelData → Prop}
private theorem pure_ {α : Type} (x : α) : Packet S (pure x) :=
  ⟨Files.WriteActions.KernelKeeps.ret _, fun _ => Files.NoGrowth.pure x _ _ _ _ _⟩

private theorem stop_ {α : Type} (err : Stop) (other : ∀ sid a n rem, err ≠ .input (.grewStack sid a n rem)) :
    Packet S (throw err : SysM α) :=
  ⟨Files.WriteActions.KernelKeeps.stop _, fun _ eq => other _ _ _ _ (Except.error.inj eq)⟩

private theorem gap_ {α : Type} (m : String) : Packet S (throw (.gap m) : SysM α) :=
  stop_ _ (fun _ _ _ _ => by intro eq; cases eq)

private theorem invariant_ {α : Type} (m : String) : Packet S (throw (.invariant m) : SysM α) :=
  stop_ _ (fun _ _ _ _ => by intro eq; cases eq)

private theorem invalid_ {α : Type} : Packet S (throw (.input .invalid) : SysM α) :=
  stop_ _ (fun _ _ _ _ => by intro eq; cases eq)

private theorem bind_ {α β : Type} {op : SysM α} {f : α → SysM β} (one : Packet S op)
    (rest : ∀ x, Packet S (f x)) : Packet S (op >>= f) := by
  refine ⟨Files.WriteActions.KernelKeeps.seq one.ok (fun x => (rest x).ok), ?_⟩
  intro c sid a n rem h fail
  rcases KWalk.run_bind_error fail with bad | ⟨x, mid, ran, bad⟩
  · exact one.grows h bad
  · exact (rest x).grows (one.ok h ran) bad

private theorem branch_ {α : Type} (c : Prop) [Decidable c] (x y : SysM α)
    (left : Packet S x) (right : Packet S y) : Packet S (if c then x else y) := by split <;> assumption

private theorem get_ : Packet S (get : SysM Context) :=
  ⟨Files.WriteActions.KernelKeeps.getState, fun _ => Files.NoGrowth.get _ _ _ _ _⟩

private theorem answer_ : Packet S readAnswer :=
  ⟨Files.WriteActions.KernelKeeps.answer, fun _ => Files.NoGrowth.answer _ _ _ _ _⟩

private theorem change_ (f : KernelData → KernelData) (keep : ∀ k, S k → S (f k)) :
    Packet S (modifyKernel f) :=
  ⟨by rintro c _ _ h ⟨⟩; exact keep _ h, by rintro _ _ _ _ _ _ ⟨⟩⟩
end Packet

local macro "marker_packet" : tactic => `(tactic|
  (try dsimp only) <;> first
  | with_reducible exact Packet.get_
  | with_reducible exact Packet.answer_
  | with_reducible apply Packet.pure_
  | with_reducible apply Packet.gap_
  | with_reducible apply Packet.invariant_
  | with_reducible exact Packet.invalid_
  | with_reducible apply Packet.branch_
  | (with_reducible refine Packet.bind_ ?_ (fun _ => ?_))
  | split)

private theorem packet_current {S} : Packet S getCurrent := by
  unfold getCurrent
  repeat' marker_packet

private theorem packet_task {S} : Packet S getCurrentTask := by
  unfold getCurrentTask
  repeat' marker_packet

private theorem packet_space {S} : Packet S getAddressSpace := by
  unfold getAddressSpace
  repeat' marker_packet
  exact Packet.stop_ _ (fun _ _ _ _ => by intro h; cases h)

private theorem packet_block {base sid} (wait : Wait) : Packet (View base sid) (block wait) := by
  constructor
  · intro c last out h ran
    obtain ⟨_, id, t, e, cur, found, _, eq⟩ := Contracts.Attempt.block_run_frame ran
    rw [eq]
    let next := {t with phase := Task.Phase.blocked e wait}
    have row : c.kernel.currentTask? = some t := by simp [KernelData.currentTask?, cur, found]
    have now : (c.kernel.setTask id next).currentTask? = some next := by
      change (c.kernel.current.bind (c.kernel.setTask id next).task?) = _
      simp [cur, task?_setTask]
    refine ⟨h.spaces, h.backing, ?_, ⟨h.ready.root, ?_, h.ready.actions⟩, ⟨h.clean.files, h.clean.vms⟩⟩
    · intro q hq
      cases Option.some.inj (now.symm.trans hq)
      exact h.actor t row
    · rw [task?_setTask]
      split
      · rename_i same
        cases same
        simpa only [found, Option.map_some] using h.ready.init
      · exact h.ready.init
  · intro c i a n r _
    suffices free : Files.NoGrowth (block wait) from free c i a n r
    unfold block getSyscallEntry modifyCurrentTask getCurrentTask getCurrent
    repeat' (try dsimp only) <;> first
      | with_reducible apply Files.NoGrowth.pure
      | with_reducible exact Files.NoGrowth.get
      | with_reducible apply Files.NoGrowth.branch
      | with_reducible refine Files.NoGrowth.bind ?_ (fun _ => ?_)
      | (rintro _ _ _ _ _ ⟨⟩; done)
      | split


/-- The fatal SIGPIPE path stages a group exit. Its task edits leave all
mappings and bytes in place and clear the current task. -/
private theorem packet_fatal {base sid} (pid : ProcessId) (status : ExitStatus) :
    Packet (View base sid) (Exit.fatal pid status) := by
  have classify (c : Context) (h : View base sid c.kernel) :
      (∃ err, (Exit.fatal pid status).run c = .error err ∧ ∀ i a n r, err ≠ .input (.grewStack i a n r)) ∨
      ∃ proc, c.kernel.process? pid = some proc ∧ pid ≠ .namespaceInit ∧
        (Exit.fatal pid status).run c = .ok (.exits,
          {c with kernel := VM.startGroupExitMembers c.kernel pid proc status (c.kernel.threadsInOrder pid)}) := by
    by_cases init : pid = .namespaceInit
    · subst pid
      left
      unfold Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, h.ready.root]
      exact ⟨_, rfl, fun _ _ _ _ => nofun⟩
    have permitted : pid.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, init]
    cases found : c.kernel.process? pid with
    | none =>
      left
      unfold Exit.fatal
      simp only [StateT.run_bind, StateT.run_get, pure_bind, Files.check_init_exit_eq, permitted, liftRequire,
        StateT.run_pure, Files.commit_group_eq, found]
      exact ⟨_, rfl, fun _ _ _ _ => nofun⟩
    | some proc =>
      obtain ⟨t, ht, group⟩ := Option.map_eq_some_iff.mp h.ready.init
      exact .inr ⟨_, rfl, init, fatal_run_with_peer _ found (Procs.fatal_has_peer ht group init) permitted⟩
  constructor
  · intro c last out h ran
    rcases classify c h with ⟨_, bad, _⟩ | ⟨proc, _, other, result⟩
    · rw [bad] at ran; contradiction
    have safe := (Handled.fatal h.ready ran).1.ready h.ready
    obtain ⟨t, ht, group⟩ := Option.map_eq_some_iff.mp h.ready.init
    have free := (InitSame.fatal_child ⟨t, ht, group⟩ other ran).noKvm h.clean
    rw [result] at ran
    cases ran
    have store := KernelFrame.Stored.groupExit c.kernel pid proc status (c.kernel.threadsInOrder pid)
    exact ⟨store.spaces.trans h.spaces, store.backing.trans h.backing, (fun _ look => nomatch look), safe, free⟩
  · intro c i a n r h ran
    rcases classify c h with ⟨err, bad, no⟩ | ⟨_, _, _, ok⟩
    · rw [bad] at ran; exact no _ _ _ _ (Except.error.inj ran)
    · rw [ok] at ran; contradiction

private theorem packet_prepare {S} (id : Tid) (task : Task) :
    Packet S (SendSignal.prepare id task Signal.SIGPIPE Signal.SI_USER) := by
  have discard_ (p : ProcessId) : SendSignal.discardInitStop p Signal.SIGPIPE = pure false := rfl
  have proc : Packet S getProcess := by unfold getProcess; repeat' marker_packet
  have succeeds (err : Errno) : Packet S (readSucceedsOr err) := by unfold readSucceedsOr; repeat' marker_packet
  have act (g : Process) : Packet S (SendSignal.action g Signal.SIGPIPE) := by unfold SendSignal.action; repeat' marker_packet
  have ignored (k p b a) : Packet S (SendSignal.ignored k p b a Signal.SIGPIPE) := by
    unfold SendSignal.ignored
    simp only [show (Signal.SIGPIPE == Signal.SIGKILL) = false by decide, Bool.and_false, Bool.false_eq_true, ite_false]
    repeat' marker_packet
  -- lean-x86: the queue entry reads its allocation through `QueueAllocation.read`.
  have alloc : Packet S SendSignal.QueueAllocation.read := by
    unfold SendSignal.QueueAllocation.read
    repeat' first | with_reducible apply succeeds | marker_packet
  have info (t p g user) : Packet S (SendSignal.queueEntry t p g user Signal.SIGPIPE Signal.SI_USER) := by
    unfold SendSignal.queueEntry
    repeat' first | with_reducible apply succeeds | with_reducible exact alloc | marker_packet
  unfold SendSignal.prepare
  simp only [discard_]
  repeat' first | with_reducible apply act | with_reducible apply ignored | with_reducible apply info
                | with_reducible exact packet_task | with_reducible exact proc | marker_packet

private theorem packet_signal {base sid} (id : Tid) (task : Task) :
    Packet (View base sid) (Tkill.send id task Signal.SIGPIPE Signal.SI_USER) := by
  have queue (info : Signal.Info) : Packet (View base sid) (SendSignal.queue id info) := by
    apply Packet.change_
    intro k h
    let edit (t : Task) := {t with pendingSignals := t.pendingSignals ++ [info]}
    have safe := (privconst% ProvableZdr.Gate.Proof.Files.SignalDequeue
      ProvableZdr.Gate.Proof.Files.DeliveryReady.modify) (tid := id) h.ready edit (fun _ => rfl)
    refine ⟨h.spaces, h.backing, ?_, safe, ⟨h.clean.files, h.clean.vms⟩⟩
    intro t row
    obtain ⟨who, cur, hit⟩ := Option.bind_eq_some_iff.mp row
    change (k.modifyTask id edit).task? who = some t at hit
    change k.current = some who at cur
    rw [task?_modifyTask] at hit
    split at hit
    · rename_i eq
      subst who
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hit
      exact h.actor q (Option.bind_eq_some_iff.mpr ⟨_, cur, hq⟩)
    · exact h.actor t (Option.bind_eq_some_iff.mpr ⟨_, cur, hit⟩)
  unfold Tkill.send SendSignal.killCaller
  with_reducible refine Packet.bind_ (packet_prepare id task) (fun choice => ?_)
  cases choice <;> repeat' first | with_reducible apply queue | with_reducible apply packet_fatal
                                  | with_reducible exact packet_task | marker_packet


private theorem access_from_view {s : KernelState} {tid : Tid} {t : Task} {buf : BitVec 64} {b : UInt8}
    (source : s.external.task? tid = some t) (byte : taskByte s tid buf.toNat = some b)
    {k : KernelData} (h : View s.external t.space k) : VM.AccessOk k .read buf.toNat 1 := by
  intro task active
  obtain ⟨who, cur, found⟩ := Option.bind_eq_some_iff.mp active
  have sid := h.actor _ active
  have transferred : taskByte {s with external := k} who buf.toNat = some b := by
    simpa only [taskByte, source, found, Option.bind_eq_bind, Option.bind_some, sid,
      KernelData.space?, h.spaces, h.backing] using byte
  obtain ⟨low, mapped, _⟩ := current_byte (s := {s with external := k}) cur transferred
  have access : VM.AccessOk k .read buf.toNat 1 := by
    apply (privconst% LinuxUserProofs.Musl.WrapperCompose LinuxUserProofs.Musl.accessOk_of_readable)
    refine ⟨by omega, ?_⟩
    intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa only [Nat.add_zero, Machine.Platform.access] using mapped
  exact access task active

private theorem one_buffer {S} (buf : BitVec 64) (readable : ∀ {k}, S k → VM.AccessOk k .read buf.toNat 1)
    (fault : Option Nat) : Packet S (Syscalls.Files.readBuffers [⟨buf.toNat, 1⟩] 1 fault) := by
  have access : Packet S (checkUserAccess .read buf.toNat 1) := by
    have run (c : Context) (held : S c.kernel) : (checkUserAccess .read buf.toNat 1).run c = .ok ((), c) := by
      cases c
      exact VM.checkUserAccess_run_of_ok _ _ _ _ _ (readable held) _
    constructor
    · intro c last v held ok
      rw [run c held] at ok
      cases ok
      exact held
    · intro c i a n r held bad
      rw [run c held] at bad
      contradiction
  unfold Syscalls.Files.readBuffers
  simp only [List.forIn_cons, List.forIn_nil]
  repeat' first | exact access | with_reducible exact packet_space | marker_packet

set_option quotPrecheck false
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "Readers" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
local notation "Notify" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass

expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf as reporter_pipe_of
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite as reporter_notify_after

set_option maxHeartbeats 1600000 in
private theorem one_pipe_pass {base sid} (f : OpenFileId) (opened : OpenFile) (id : PipeId) (buf : BitVec 64) (first : Bool)
    (readable : ∀ {k}, View base sid k → VM.AccessOk k .read buf.toNat 1) :
    Packet (View base sid) (Pass f opened id [⟨buf.toNat, 1⟩] 1 0 first) := by
  have ofPipe : Packet (View base sid) (PipeOf id) := by
    rw [reporter_pipe_of]
    repeat' marker_packet
  have set (p : LinuxUser.Pipe) : Packet (View base sid) (SetPipe id p) :=
    Packet.change_ _ (fun _ h => h.tables)
  have readers : Packet (View base sid) (Readers id) :=
    Packet.change_ _ (fun _ h => h.tables)
  have notify (pass : Bool) : Packet (View base sid) (Notify id pass) := by
    rw [reporter_notify_after]
    apply Packet.bind_ readers
    intro x
    repeat' first | with_reducible exact Packet.get_ | marker_packet
    exact Packet.change_ _ (fun _ h => h.tables)
  have discardAnswer : Packet (View base sid) (discard readAnswer) :=
    Packet.bind_ Packet.answer_ (fun _ => Packet.pure_ ())
  -- lean-x86: the pass reads its failure choice ahead of the chunk loop.
  have peeked (count : Nat) : Packet (View base sid) (peekAnswers count) := by
    unfold peekAnswers
    repeat' marker_packet
  have writeChoice (chunks : Nat) : Packet (View base sid) (Pipe.WriteChoice.read chunks) := by
    unfold Pipe.WriteChoice.read
    repeat' first | with_reducible exact peeked _ | with_reducible exact discardAnswer | marker_packet
  rw [Contracts.Reply.pipe_write_pass_def]
  apply Packet.bind_ ofPipe
  intro pipe
  rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerWait
    ProvableZdr.Gate.Proof.Extra.ChildTrack.chunks_one) pipe first with chunks | chunks
  all_goals simp only [chunks, List.zipIdx, List.forIn_cons, List.forIn_nil, pure_bind, bind_assoc,
    Nat.zero_add, Nat.sub_zero, beq_self_eq_true]
  all_goals repeat' first
    | with_reducible exact packet_current
    | with_reducible exact packet_task
    | with_reducible apply packet_signal
    | with_reducible exact discardAnswer
    | with_reducible exact writeChoice _
    | with_reducible exact one_buffer buf readable _
    | with_reducible apply set
    | with_reducible apply notify
    | with_reducible exact readers
    | with_reducible apply packet_block
    | marker_packet
  all_goals exact Packet.stop_ _ (fun _ _ _ _ => by intro eq; cases eq)


open Syscalls.Files in
private theorem vfs_pipe_write (ctx : Context) {table space} (d : DescriptorContext ctx.kernel table)
    (args : Write.Arguments) (fd : args.descriptor.toNat = d.descriptor)
    (files : ctx.kernel.currentFileTable? = some table) (mapped : ctx.kernel.currentSpace? = some space)
    {id : PipeId} (pipe : d.openFile.target = .pipe id) (writable : d.openFile.Writable)
    (range : AddressSpace.isUserRange args.buffer.toNat args.count.toNat = true) :
    (Write.execute args).run ctx = (Pipe.write d.entry.openFileId d.openFile id args.buffer args.count).run ctx := by
  have tables : getFileTable.run ctx = .ok (table, ctx) := by simp [getFileTable, StateT.run_bind, files]; rfl
  have spaceAt : getAddressSpace.run ctx = .ok (space, ctx) := by simp [getAddressSpace, StateT.run_bind, mapped]; rfl
  have lookup : (descriptorContext? ctx.kernel table d.descriptor).run ctx = .ok (some d, ctx) := by
    cases d with
    | mk n entry opened slot file => exact VM.descriptorContext_run _ _ n entry opened ctx slot file
  have checked : (checkWrite "write" d args.buffer.toNat args.count.toNat).run ctx =
      .ok (.ok ⟨⟨writable⟩, range⟩, ctx) := by
    simp [checkWrite, OpenFile.writable?, writable, transferSupport, pipe, range]; rfl
  simp only [Write.execute, StateT.run_bind, StateT.run_get, pure_bind, tables, Contracts.Wire.ok_bind,
    spaceAt, fd, lookup, checked, FileOperations.write]
  split <;> simp_all only [reduceCtorEq]
  rw [OpenTarget.pipe.inj pipe]

private theorem marker_write_storage : MarkerWriteStorage := by
  intro s tid p answers r mi other call gate pkt accepted
  let raw := Engine.syscallArguments call.entry.context
  let action := Syscalls.Files.Write.execute (.decode raw)
  let root : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  obtain ⟨table, d, files, fd, file⟩ := marker_descriptor mi other call gate pkt
  obtain ⟨cur, row, _⟩ := pendingSyscall_lookup call
  have initial : View s.external call.task.space s.external :=
    ⟨rfl, rfl, by
      intro t hit
      simp only [KernelData.currentTask?, cur, Option.bind_some, row] at hit
      cases hit; rfl,
     Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm⟩
  have mapped : ∃ sp, s.external.currentSpace? = some sp := by
    cases atSpace : s.external.space? call.task.space with
    | none => simpa [taskByte, row, atSpace] using pkt.byte
    | some sp => exact ⟨sp, by simp [KernelData.currentSpace?, KernelData.currentTask?, cur, row, atSpace]⟩
  obtain ⟨sp, mapped⟩ := mapped
  have range : AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true := by
    have byte : taskByte s tid raw.arg2.toNat = _ := pkt.byte
    have low : AddressSpace.isUserAddress raw.arg2.toNat = true := by
      cases low : AddressSpace.isUserAddress raw.arg2.toNat with
      | true => rfl
      | false => simp [taskByte, row, low] at byte
    have limit : raw.arg2.toNat < AddressSpace.userAddressLimit := of_decide_eq_true low
    have count : raw.arg3 = 1 := pkt.count
    simp only [AddressSpace.isUserRange, count, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by change 1 ≤ _; omega⟩
  have pipe : d.openFile.target = .pipe p.status := file ▸ rfl
  have writable : d.openFile.Writable := by
    rw [file]
    simp only [OpenFile.Writable, OpenFile.hasFlag, Llama2c.pipeFile]
    decide
  have packet : Packet (View s.external call.task.space)
      (Pipe.write d.entry.openFileId d.openFile p.status raw.arg2 1) := by
    exact one_pipe_pass _ _ _ _ true (fun h => access_from_view row pkt.byte h)
  have direct (c : Context) (e : c.kernel = s.external) :
      action.run c = (Pipe.write d.entry.openFileId d.openFile p.status raw.arg2 1).run c := by
    cases c with
    | mk k a es growth cpu =>
      cases e
      have run := vfs_pipe_write (ctx := (⟨s.external, a, es, growth, cpu⟩ : Context)) d (.decode raw)
        fd files mapped pipe writable range
      exact run.trans (congrArg (fun n => (Pipe.write d.entry.openFileId d.openFile p.status raw.arg2 n).run _) pkt.count)
  have finish {out last} (ran : (growingStacks action).run root = .ok (out, last)) :
      View s.external call.task.space last.kernel := by
    obtain ⟨mid, ok, same⟩ := ForkHistory.growing_direct (fun failed i a n rem => by
      rw [direct _ rfl]
      exact packet.grows initial) ran
    rw [direct _ rfl] at ok
    exact same ▸ packet.ok initial ok
  have catalogued : Syscalls.catalog.lookup (1 : BitVec 64) =
      some (fun a => growingStacks (Syscalls.Files.Write.execute (.decode a))) := rfl
  obtain ⟨last, run, result⟩ := KernelStop.execute_handler catalogued (fun ok => (finish ok).clean) accepted
  exact ⟨result ▸ (finish run).spaces, result ▸ (finish run).backing⟩

end MarkerStorage


/-- A reply to this reporter either puts the child outside the walk or preserves
its own saved physical frame for the next reporter edge. -/
theorem reporter_own_reply {h s w u tid p j n answers es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external tid) (gate : childExecutable s tid ≠ some 4)
    (held : Holds rules tid p (.reporter j) s) (next : Holds rules tid p (.reporter n) u)
    (old : ReporterSavedFrame s tid p) (step : Engine.step P s (.reply answers) = .next u es) :
    Outside u tid ∨ ReporterSavedFrame u tid p :=
  reporter_own_reply_of_storage MarkerStorage.marker_write_storage inv src other call gate held next old step

end ProvableZdr.Gate.Proof.Extra.ChildTrack
