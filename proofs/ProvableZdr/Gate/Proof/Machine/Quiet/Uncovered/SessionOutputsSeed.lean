import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionOutputs
import ProvableZdr.Gate.Contracts.Reply.StreamWrite
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadQuiet
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeRetry
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionWriteResume
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SignalEvents

/-! # Session outputs: calls with existing reply-event lemmas

The obligations of `SessionOutputs.lean` for PID-1 call numbers that already have reply-event or
site lemmas: `read` (0), `write` (1), `open` (2), `mmap` (9), `ioctl` (16), `pause` (34),
`clock_gettime` (228), `clock_nanosleep` (230), `getrandom` (318). Each is `CallOutputs n`: a PID-1
reply or resume completing call `n` after the boot ingress, with the session descriptor live before
and after, emits no close of the session socket and stream bytes (on any socket) only from a
completed `write` (`Emits`).

A reply runs the measured call and completes it (`Contracts.Reply.parent_dispatch`); the
per-number reply-event lemmas give an empty event list. A resume continues a blocked call, and
PID 1's wait names its call number (`Extra.KernelStop.pid1WaitArgs`): only `read`, `write`,
`pause` and `clock_nanosleep` of these block. A paused PID 1 rejects every resume, and a sleep's
expiry emits nothing. A resumed pipe read emits nothing (`Sub.HandlerWalks.pipe_retry_frame`), and
neither does a resumed VSOCK receive (`receive_resume_events`): its description is still named by a
descriptor, so releasing the wait releases nothing.

A `write` reply emits stream packets only (`write_no_close`, `SessionWriteEvents.lean`), and its
stream half is immediate. A resumed write retries a pipe write, which emits nothing, or a VSOCK
send, which emits no close (`SessionWriteResume.lean`). -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The call numbers PID 1 can be blocked in, from its wait. -/
private theorem waitNumber {entry : SyscallEntry} {wait : Wait}
    (args : Extra.KernelStop.ParentWaitArgs entry wait) :
    ∃ m : BitVec 64, Engine.syscallNumber entry.context = m ∧ m.toNat ∈ [0,1,20,34,42,61,230] ∧
      (m.toNat = 34 → wait = .pause) ∧ (m.toNat = 230 → ∃ sl, wait = .sleep sl) := by
  cases wait <;> first
    | exact False.elim args
    | exact ⟨_, args, by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | exact ⟨_, And.left args, by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | exact ⟨_, args, by decide, fun _ => rfl, fun h => absurd h (by decide)⟩
    | exact ⟨_, And.left args, by decide, fun h => absurd h (by decide), fun _ => ⟨_, rfl⟩⟩
    | skip
  rename_i socket
  cases socket <;> first
    | exact False.elim args
    | skip
  rename_i vw
  cases vw <;> first
    | exact False.elim args
    | exact ⟨_, args, by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    | exact ⟨_, And.left args, by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- The wait of a blocked PID-1 call at a serving edge. -/
private theorem servingWait {h s w d u es t entry wait} {ch : SessionFd}
    (edge : ServingEdge h s w d u es ch) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) :
    ∃ m : BitVec 64, Engine.syscallNumber entry.context = m ∧ m.toNat ∈ [0,1,20,34,42,61,230] ∧
      (m.toNat = 34 → wait = .pause) ∧ (m.toNat = 230 → ∃ sl, wait = .sleep sl) :=
  waitNumber (edge.src.extra.stop.pid1WaitArgs found phase)

/-- A call that never blocks is never resumed. -/
private theorem noResume {h s w d u es t entry wait n} {ch : SessionFd}
    (edge : ServingEdge h s w d u es ch) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) (num : (Engine.syscallNumber entry.context).toNat = n)
    (scalar : n ∉ [0,1,20,34,42,61,230]) : False := by
  obtain ⟨_,rfl,mem,_,_⟩ := servingWait edge found phase
  exact scalar (num ▸ mem)

/-- A call with an empty reply-event list and no blocking form. -/
private theorem scalarOutputs {n : Nat} (scalar : n ∉ [0,1,20,34,42,61,230])
    (empty : ∀ {h s w u es answers args} {r : Syscalls.Result}, Invariant installed h s w →
      MachineInv s → KernelData.PendingSyscall s.external pid1 →
      Syscalls.execute s.external (BitVec.ofNat 64 n) args answers (Engine.cpuInfo P) = .ok r →
      Engine.completeSyscall P s pid1 r = .next u es → es = [])
    (small : n < 2 ^ 64) : CallOutputs n := by
  intro h s w d u es c ch edge _ seen pid nr
  cases Contracts.Reply.parent_dispatch edge.inv seen pid edge.step with
  | reply answers ref r decision source num args handler completed =>
    have same : Engine.syscallNumber ref.entry.context = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq
      rw [← num,nr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    have actual := args ▸ handler
    exact .of_quiet (by rw [show es = [] from empty edge.inv edge.src.machine ref (same ▸ actual) completed]; rfl)
  | resume answers t entry wait r decision found phase num args handler kernel events =>
    exact (noResume edge found phase (num.symm.trans nr) scalar).elim

theorem open_outputs : CallOutputs 2 :=
  scalarOutputs (by decide) (fun inv _ _ ran done_ => Contracts.Reply.open_reply_events inv ran done_) (by decide)

theorem mmap_outputs : CallOutputs 9 :=
  scalarOutputs (by decide) (fun inv _ _ ran done_ => Contracts.Reply.mmap_reply_events inv ran done_) (by decide)

theorem clockGettime_outputs : CallOutputs 228 :=
  scalarOutputs (by decide) (fun inv _ _ ran done_ => Contracts.Reply.clock_reply_events inv ran done_) (by decide)

theorem getrandom_outputs : CallOutputs 318 :=
  scalarOutputs (by decide) (fun inv _ _ ran done_ => Contracts.Reply.getrandom_reply_events inv ran done_) (by decide)

/-- The measured ioctl is on the NSM descriptor (`MachineInv.fds.nsmIoctl`). -/
theorem ioctl_outputs : CallOutputs 16 := by
  intro h s w d u es c ch edge _ seen pid nr
  cases Contracts.Reply.parent_dispatch edge.inv seen pid edge.step with
  | reply answers ref r decision source num args handler completed =>
    have exactNr : Engine.syscallNumber ref.entry.context = 16 :=
      BitVec.eq_of_toNat_eq (y := 16) (num.symm.trans nr)
    obtain ⟨tab,found,fd,which,target,_⟩ := edge.src.machine.fds.nsmIoctl.1 ref exactNr rfl
    have actual := args ▸ handler
    exact .of_quiet (by
      rw [show es = [] from Contracts.Reply.ioctl_reply_events edge.inv ⟨tab,fd,_,found,which.symm,target⟩
        (exactNr ▸ actual) completed]
      rfl)
  | resume answers t entry wait r decision found phase num args handler kernel events =>
    exact (noResume edge found phase (num.symm.trans nr) (by decide)).elim

/-- A blocked read waits on a pipe or on a VSOCK receive. -/
private theorem readWaitKind {entry : SyscallEntry} {wait : Wait}
    (args : Extra.KernelStop.ParentWaitArgs entry wait)
    (zero : (Engine.syscallNumber entry.context).toNat = 0) :
    (∃ f a n, wait = .pipeRead f a n) ∨ ∃ it, wait = .socket (.vsock (.receive it)) := by
  cases wait <;> first
    | exact .inl ⟨_,_,_,rfl⟩
    | exact False.elim args
    | (have e : Engine.syscallNumber entry.context = _ := args
       rw [e] at zero
       exact absurd zero (by decide))
    | (have e : Engine.syscallNumber entry.context = _ := And.left args
       rw [e] at zero
       exact absurd zero (by decide))
    | skip
  rename_i socket
  cases socket <;> first
    | exact False.elim args
    | skip
  rename_i vw
  cases vw <;> first
    | exact .inr ⟨_,rfl⟩
    | exact False.elim args
    | (have e : Engine.syscallNumber entry.context = _ := args
       rw [e] at zero
       exact absurd zero (by decide))

/-- Releasing a receive wait whose description a descriptor still names releases nothing. -/
private theorem retainedRelease {k u : KernelData} {it : SocketTransfer} {notes : List Event}
    (retained : ∃ id table fd desc, k.fileTable? id = some table ∧
      table.descriptors.get? fd = some desc ∧ desc.openFileId = it.file)
    (rel : k.releaseOpenFilesChecked ((Wait.socket (.vsock (.receive it))).releaseOrder k.openFileHeld) =
      .ok (u, notes)) : notes = [] := by
  obtain ⟨id, table, fd, desc, tableAt, slot, name⟩ := retained
  have held : k.openFileHeld it.file = true :=
    name ▸ LinuxUserProofs.TwoProcessFrame.held_of_descriptor k tableAt slot
  have order : (Wait.socket (.vsock (.receive it))).releaseOrder k.openFileHeld = [] := by
    simp [Wait.releaseOrder, Wait.references, SocketWait.references, held]
  rw [order] at rel
  -- The checked release (`LinuxLemmas/Close`) reports `releaseOutputs k k` for an empty order
  exact (congrArg Prod.snd (Except.ok.inj rel)).symm.trans (KernelData.releaseOutputs_self k)

/-- A resumed VSOCK receive of PID 1 emits nothing. The retry (`Sub.HandlerWalks.regular_trace`) runs
the receive body, which keeps the event list (`Contracts.Reply.TransferEvents.vsockReadResume`) and
the descriptor tables (`vsock_receive_retry_kernel`). A descriptor still names the waited
description (`MachineInv.fds.blockedSession`), so releasing the wait releases nothing. -/
theorem receive_resume_events {h s w answers u es t entry it} (inv : Invariant installed h s w)
    (mi : MachineInv s) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry (.socket (.vsock (.receive it))))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : es = [] := by
  obtain ⟨r,run,_⟩ := Contracts.Attempt.resume_step_run step
  obtain ⟨_,events⟩ := Contracts.Reply.accepted_resume run step
  obtain ⟨outer,last,_,grew,empty,took,ev,_,_⟩ := Sub.HandlerWalks.resume_envelope run
  have before := grew.quiet
  have row : outer.kernel.task? pid1 = some t := by simpa only [KernelData.task?,before.tasks] using found
  have off := pid1_resume_off_cpu found phase step
  obtain @⟨src,mid,out,committed,notes,kernel,first,body,record,release,append⟩ :=
    Sub.HandlerWalks.regular_trace row phase (before.current ▸ off) (inv.endpoint.pid1Quiet.not_pending found)
      rfl trivial (fun ran => by
        cases vsock_receive_retry_kernel _ ran with
        | returned _ => exact Or.inl ⟨_, rfl⟩
        | blocked _ _ _ _ => exact Or.inr rfl) took
  have grown : outer.kernel.fileTables = s.external.fileTables :=
    grew.induct_state (A := fun k => k.fileTables = s.external.fileTables) rfl (by
      intro k id n count reg hit old
      unfold StackGrowth.grow
      split <;> exact old)
  have started : src.kernel.fileTables = s.external.fileTables := by
    rw [kernel]
    exact grown
  have bodyTables : mid.kernel.fileTables = src.kernel.fileTables := by
    cases vsock_receive_retry_kernel _ body with
    | returned tables => exact tables.descriptors
    | blocked _ _ _ written =>
      rw [written]
      try rfl
  have recorded : committed.fileTables = mid.kernel.fileTables := by
    cases record <;> rfl
  have tables := recorded.trans (bodyTables.trans started)
  obtain ⟨id, table, fd, desc, tableAt, slot, name⟩ := mi.fds.blockedSession found (.inl phase)
  try dsimp only at release
  have silent := retainedRelease ⟨id, table, fd, desc,
    by simpa only [KernelData.fileTable?, tables] using tableAt, slot, name⟩ release
  rw [events, ev, append, silent, List.append_nil,
    Contracts.Reply.TransferEvents.vsockReadResume _ _ body, first, empty]

/-- A read reply emits nothing (`Sub.HandlerWalks.read_reply_events`), and neither does a resumed pipe
read (`Sub.HandlerWalks.pipe_retry_frame`) or VSOCK receive (`receive_resume_events`). -/
theorem read_outputs : CallOutputs 0 := by
  intro h s w d u es c ch edge _ seen pid nr
  have inv := edge.inv
  cases Contracts.Reply.parent_dispatch inv seen pid edge.step with
  | reply answers ref r decision source num args handler completed =>
    have exactNr : Engine.syscallNumber ref.entry.context = 0 :=
      BitVec.eq_of_toNat_eq (y := 0) (num.symm.trans nr)
    have actual := args ▸ handler
    exact .of_quiet (by
      rw [show es = [] from ProvableZdr.Gate.Proof.Sub.HandlerWalks.read_reply_events inv edge.src.machine ref (exactNr ▸ actual) completed]
      rfl)
  | resume answers t entry wait r decision found phase num args handler kernel events =>
    have zero := num.symm.trans nr
    have ran := edge.step
    obtain rfl : d = .resume pid1 answers := decision
    rcases readWaitKind (edge.src.extra.stop.pid1WaitArgs found phase) zero with ⟨f,a,n,rfl⟩ | ⟨it,rfl⟩
    · exact .of_quiet (by
        rw [(ProvableZdr.Gate.Proof.Sub.HandlerWalks.pipe_retry_frame inv found phase rfl trivial (fun _ => rfl) ran).1]
        rfl)
    · exact .of_quiet (by
        rw [receive_resume_events inv edge.src.machine found phase ran]
        rfl)

/-- A blocked write waits on a pipe write or on a VSOCK send. -/
private theorem writeWaitKind {entry : SyscallEntry} {wait : Wait}
    (args : Extra.KernelStop.ParentWaitArgs entry wait)
    (one : (Engine.syscallNumber entry.context).toNat = 1) :
    (∃ f b n d, wait = .pipeWrite f b n d) ∨ ∃ it, wait = .socket (.vsock (.send it)) := by
  cases wait <;> first
    | exact .inl ⟨_,_,_,_,rfl⟩
    | exact False.elim args
    | (have e : Engine.syscallNumber entry.context = _ := args
       rw [e] at one
       exact absurd one (by decide))
    | (have e : Engine.syscallNumber entry.context = _ := And.left args
       rw [e] at one
       exact absurd one (by decide))
    | skip
  rename_i socket
  cases socket <;> first
    | exact False.elim args
    | skip
  rename_i vw
  cases vw <;> first
    | exact .inr ⟨_,rfl⟩
    | exact False.elim args
    | (have e : Engine.syscallNumber entry.context = _ := args
       rw [e] at one
       exact absurd one (by decide))
    | (have e : Engine.syscallNumber entry.context = _ := And.left args
       rw [e] at one
       exact absurd one (by decide))

/-- A resumed PID-1 `write` (a blocked pipe write or VSOCK send: the waits of number 1,
`writeWaitKind`) does not close the session socket. A retried pipe write emits nothing
(`WriteResume.pipe_write_resume_events`), and a retried send emits no close
(`WriteResume.send_resume_no_close`). -/
theorem write_resume_noClose {h s w answers u es c} {ch : SessionFd}
    (edge : ServingEdge h s w (.resume pid1 answers) u es ch)
    (seen : (Edge.mk s (.resume pid1 answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1) :
    SocketOp.close ch.socket ∉ es.filterMap installed.vsock.output := by
  have inv := edge.inv
  cases Contracts.Reply.parent_dispatch inv seen pid edge.step with
  | reply _ _ _ decision => cases decision
  | resume answers' t entry wait r decision found phase num _ handler _ events =>
    have one := num.symm.trans nr
    have off := pid1_resume_off_cpu found phase edge.step
    rcases writeWaitKind (edge.src.extra.stop.pid1WaitArgs found phase) one with ⟨f,b,n,d,rfl⟩ | ⟨it,rfl⟩
    · have silent := WriteResume.pipe_write_resume_events inv edge.src.machine found phase off handler
      rw [show es = [] from events.trans silent]
      exact NoCloses.nil.observed _
    · rw [show es = r.events from events]
      exact (WriteResume.send_resume_no_close inv edge.src.machine found phase off handler).observed _

/-- A completed `write` does not close the session socket: a reply runs the handler from the
machine's transfer site (`write_no_close`) and completes with its events; a resume is
`write_resume_noClose`. -/
theorem write_noClose {h s w d u es c} {ch : SessionFd} (edge : ServingEdge h s w d u es ch)
    (who : (∃ a, d = .reply a ∧ s.external.current = some pid1) ∨ ∃ a, d = .resume pid1 a)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1) :
    SocketOp.close ch.socket ∉ es.filterMap installed.vsock.output := by
  rcases who with ⟨answers, rfl, current⟩ | ⟨answers, rfl⟩
  · obtain ⟨ref, pending, num, args, _⟩ := Contracts.Attempt.call_reply rfl seen
    clear args
    revert ref pending num
    rw [pid]
    intro ref pending num
    obtain ⟨_, refFound, refPhase⟩ := pendingSyscall_lookup ref
    cases KernelFrame.reply edge.src.machine edge.step with
    | syscall call r pending' ran done_ _ _ ready noRestore _ _ _ _ _ _ _ _ _ _ _ _ after =>
      obtain ⟨selected, found, _⟩ := pendingSyscall_lookup call
      obtain rfl := Option.some.inj (selected.symm.trans current)
      obtain rfl := Option.some.inj (pending'.symm.trans pending)
      have n : Engine.syscallNumber call.entry.context = 1 :=
        BitVec.eq_of_toNat_eq (by rw [← num, nr]; rfl)
      rw [n] at ran
      have mi := edge.src.machine
      rw [Extra.EngineReplay.completionEvents ready noRestore done_]
      exact (write_no_close ⟨MaskSteps.Rows.of_fields mi.masks,
        Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩
        mi.sockets (KernelFrame.callerTargets mi call) ran).observed _
    | exit r current' found phase =>
      obtain rfl := Option.some.inj (current'.symm.trans current)
      rw [refFound] at found
      cases found
      rw [refPhase] at phase
      cases phase
    | start current' found phase =>
      obtain rfl := Option.some.inj (current'.symm.trans current)
      rw [refFound] at found
      cases found
      rw [refPhase] at phase
      cases phase
  · exact write_resume_noClose edge seen pid nr

/-- A write's stream half is immediate (`c.nr = 1`); its close half is `write_noClose`. -/
theorem write_outputs : CallOutputs 1 := by
  intro h s w d u es c ch edge who seen pid nr
  exact ⟨write_noClose edge who seen pid nr, fun _ _ _ => ⟨c, rfl, nr⟩⟩

/-- A pause reply parks PID 1 with no event, and a paused PID 1 rejects every resume. -/
theorem pause_outputs : CallOutputs 34 := by
  intro h s w d u es c ch edge _ seen pid nr
  have inv := edge.inv
  cases Contracts.Reply.parent_dispatch inv seen pid edge.step with
  | reply answers ref r decision source num args handler completed =>
    have exactNr : Engine.syscallNumber ref.entry.context = 34 :=
      BitVec.eq_of_toNat_eq (y := 34) (num.symm.trans nr)
    have effect := Cleanup.pid1_pause_reply_frame inv.endpoint.pid1Quiet source exactNr
      (inv.endpoint.pid1Process.seccomp ref) answers
    have step := edge.step
    obtain rfl : d = .reply answers := decision
    cases answers with
    | nil =>
      obtain ⟨_,_,actual,_⟩ := effect
      rw [(Step.Result.next.inj (step.symm.trans actual)).2]
      exact .of_quiet rfl
    | cons a rest => rw [effect] at step; contradiction
  | resume answers t entry wait r decision found phase num args handler kernel events =>
    obtain ⟨_,rfl,_,paused,_⟩ := servingWait edge found phase
    have isPause := paused (num.symm.trans nr)
    subst isPause
    have ran := edge.step
    obtain rfl : d = .resume pid1 answers := decision
    have off := pid1_resume_off_cpu found phase ran
    rw [Cleanup.pid1_pause_reject_resume answers found phase off
      (inv.endpoint.pid1Quiet.not_pending found)] at ran
    contradiction

/-- Starting a sleep emits nothing, and neither does its expiry. -/
theorem clockNanosleep_outputs : CallOutputs 230 := by
  intro h s w d u es c ch edge _ seen pid nr
  have inv := edge.inv
  cases Contracts.Reply.parent_dispatch inv seen pid edge.step with
  | reply answers ref r decision source num args handler completed =>
    have exactNr : Engine.syscallNumber ref.entry.context = 230 :=
      BitVec.eq_of_toNat_eq (y := 230) (num.symm.trans nr)
    have actual := args ▸ handler
    exact .of_quiet (by rw [show es = [] from Contracts.Reply.sleep_reply_events inv (exactNr ▸ actual) completed]; rfl)
  | resume answers t entry wait r decision found phase num args handler kernel events =>
    obtain ⟨_,rfl,_,_,asleep⟩ := servingWait edge found phase
    obtain ⟨sl,rfl⟩ := asleep (num.symm.trans nr)
    have ran := edge.step
    obtain rfl : d = .resume pid1 answers := decision
    have off := pid1_resume_off_cpu found phase ran
    obtain ⟨sec,ns,time,rfl,fits,sample,due⟩ := Cleanup.pid1_sleep_resume_packet inv.endpoint.noKvm
      found phase off (inv.endpoint.pid1Quiet.not_pending found) ran
    have empty := (Cleanup.pid1_sleep_expiry_parked inv.endpoint.noKvm found phase off fits sample due ran).2
    exact .of_quiet (by rw [empty]; rfl)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
