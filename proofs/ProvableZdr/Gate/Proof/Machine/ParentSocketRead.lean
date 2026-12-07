import ProvableZdr.Gate.Contracts.Wire.ReceiveResult
import ProvableZdr.Gate.Proof.Machine.ResumeTrace
import LinuxUserProofs.Process.CloseFrame

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Socket LinuxUser.Syscalls LinuxUser.Syscalls.Socket
open Contracts.Wire

private theorem vsockHeld_lookup {ctx mid : Context} {file id sock st}
    (ran : (vsockHeld file).run ctx = .ok ((id,sock,st),mid)) :
    mid = ctx ∧ (∃ f, ctx.kernel.openFiles.openFiles.get? file = some f ∧ f.target = .socket id) ∧
      ctx.kernel.socket? id = some sock ∧ sock.protocolState = .vsock st := by
  unfold vsockHeld at ran
  obtain ⟨⟨id', sock'⟩, next, got, tail⟩ := Contracts.Attempt.run_bind_ok ran
  unfold heldSocket at got
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at got
  have socketTarget {t : OpenTarget} {i : SocketId} (test : t.testSocket = .is i) : t = .socket i := by
    cases t <;> simp [OpenTarget.testSocket] at test ⊢
    exact test
  repeat' (split at got <;> try simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure] at got)
  all_goals try contradiction
  cases got
  dsimp only at tail
  try simp only [StateT.run_pure] at tail
  cases tail
  -- AF_VSOCK is the only protocol, so the protocol match is a projection.
  exact ⟨rfl, ⟨_, by assumption, socketTarget (by assumption)⟩, by assumption, rfl⟩

/-- Any successful VSOCK receive on a disconnected socket returns immediately. A
connected receive has the exact kernel effect of the queue or wait operation. -/
theorem vsock_receive_kernel {ctx after : Context} {it out}
    (resuming : Bool) (ran : (Vsock.receive it resuming).run ctx = .ok (out,after)) :
    ReceiveKernel it ctx.kernel after.kernel out := by
  have body := ran
  unfold Vsock.receive at body
  obtain ⟨⟨id, sock, st⟩, mid, got, rest⟩ := Contracts.Attempt.run_bind_ok body
  obtain ⟨rfl, file, row, state⟩ := vsockHeld_lookup got
  cases st <;> first
    | (cases rest; exact .returned (.refl _))
    | exact (receive_kernel_checked ⟨file, row, state⟩ resuming ran).2

/-- The interrupt branch may complete without reading. A reblocked receive always
records the original iterator. -/
theorem vsock_receive_retry_kernel {ctx after : Context} {it out}
    (interrupt : Bool) (ran : (Vsock.resumeTransfer it false interrupt).run ctx = .ok (out,after)) :
    ReceiveKernel it ctx.kernel after.kernel out := by
  unfold Vsock.resumeTransfer at ran
  obtain ⟨task, mid, found, rest⟩ := Contracts.Attempt.run_bind_ok ran
  have eq := (Contracts.Attempt.getCurrentTask_run found).1
  subst mid
  dsimp only at rest
  split at rest
  · cases interrupt
    · cases rest
    · change (vsockHeld it.file >>= _).run ctx = _ at rest
      obtain ⟨⟨id, sock, st⟩, mid, got, tail⟩ := Contracts.Attempt.run_bind_ok rest
      obtain ⟨rfl, _, _, _⟩ := vsockHeld_lookup got
      dsimp only at tail
      split at tail <;> cases tail <;> exact .returned (.refl _)
  · exact vsock_receive_kernel true rest

/-- A receive retry leaves all peer tasks and descriptor tables intact. If the
reader remains blocked, its wait retains the original iterator. -/
structure ReceiveRetryRows (k u : KernelData) (tid : Tid) (it : SocketTransfer) : Prop where
  tables : u.fileTables = k.fileTables
  opened : u.openFiles = k.openFiles
  kvm : u.drivers.kvm = k.drivers.kvm
  noPending : ∀ task e, u.task? tid = some task → task.phase ≠ .syscall e
  peers : ∀ other, other ≠ tid → u.task? other = k.task? other
  blocked : ∀ task e w, u.task? tid = some task → task.phase = .blocked e w →
    w = .socket (.vsock (.receive it))

private theorem receive_chosen {tid t e it body} {c mid : Context} {out}
    (chosen : Resume.ChosenBody tid t e (.socket (.vsock (.receive it))) body)
    (ran : body.run c = .ok (out, mid)) : ReceiveKernel it c.kernel mid.kernel out := by
  cases chosen with
  | interrupt eq => cases eq; exact vsock_receive_retry_kernel true ran
  | retry eq => cases eq; exact vsock_receive_retry_kernel false ran
  | signal eq => cases eq

theorem receiveRetry_rows {k u : KernelData} {tid t entry it}
    (ref : ∃ id table fd desc, k.fileTable? id = some table ∧
      table.descriptors.get? fd = some desc ∧ desc.openFileId = it.file)
    (trace : Resume.RetryTrace k u tid t entry (.socket (.vsock (.receive it)))) :
    ReceiveRetryRows k u tid it := by
  obtain ⟨body, start, ran, recorded, released⟩ := trace
  have finish {committed : KernelData} {out es}
      (tables : committed.fileTables = k.fileTables)
      (rel : (let final := {committed with current := Resume.restoredSelection k committed out}
        final.releaseOpenFilesChecked ((Wait.socket (.vsock (.receive it))).releaseOrder final.openFileHeld))
        = .ok (u, es)) :
      u = {committed with current := Resume.restoredSelection k committed out} := by
    let final := {committed with current := Resume.restoredSelection k committed out}
    obtain ⟨id, table, fd, desc, tableAt, slot, name⟩ := ref
    have found : final.fileTable? id = some table := by
      simpa only [KernelData.fileTable?, final, tables] using tableAt
    have held : final.openFileHeld it.file = true := name ▸
      LinuxUserProofs.TwoProcessFrame.held_of_descriptor final found slot
    have empty : (Wait.socket (.vsock (.receive it))).releaseOrder final.openFileHeld = [] := by
      simp [Wait.releaseOrder, Wait.references, SocketWait.references, held]
    change final.releaseOpenFilesChecked _ = .ok (u, es) at rel
    rw [empty] at rel
    exact (congrArg Prod.fst (Except.ok.inj rel)).symm
  cases receive_chosen body ran with
  | returned tables =>
    cases recorded with
    | returns caller cur value current hit =>
      have select := tables.current.symm.trans current
      rw [start] at select
      cases Option.some.inj (show some tid = some caller from select)
      have same := tables.descriptors
      rw [start] at same
      have eq := finish (by exact same) released
      rw [eq]
      have files := tables.openFiles
      have devices := tables.kvm
      rw [start] at files devices
      refine ⟨same, files, devices, ?_, ?_, ?_⟩
      · intro task e row pending
        change ((_: KernelData).setTask tid _).task? tid = some task at row
        rw [task?_setTask, ite_eq_left rfl] at row
        cases row
        dsimp only [Resume.returnedTask] at pending
        split at pending <;> cases pending
      · intro other ne
        change ((_: KernelData).setTask tid _).task? other = _
        rw [task?_setTask, ite_eq_right (Ne.symm ne)]
        exact (congrArg (fun ts => ts.get? other) tables.tasks).trans (by
          change (_ : KernelData).task? other = k.task? other
          rw [start, Resume.started, task?_setTask, ite_eq_right (Ne.symm ne)]
          rfl)
      · intro task e w row block
        change ((_: KernelData).setTask tid _).task? tid = some task at row
        rw [task?_setTask, ite_eq_left rfl] at row
        cases row
        dsimp only [Resume.returnedTask] at block
        split at block <;> cases block
  | @blocked caller cur saved selected hit phase update =>
    cases recorded
    rw [start] at selected update
    cases Option.some.inj (show some tid = some caller from selected)
    have eq := finish (by rw [update]; rfl) released
    rw [eq]
    simp only [update]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro task e row pending
      change ((Resume.started k tid t entry).setTask tid _).task? tid = some task at row
      rw [task?_setTask, ite_eq_left rfl] at row
      cases row
      cases pending
    · intro other ne
      change ((Resume.started k tid t entry).setTask tid _).task? other = _
      simp only [task?_setTask, Resume.started, ite_eq_right (Ne.symm ne)]
      rfl
    · intro task e w row blocked
      change ((Resume.started k tid t entry).setTask tid _).task? tid = some task at row
      rw [task?_setTask, ite_eq_left rfl] at row
      cases row
      exact (Task.Phase.blocked.inj blocked).2.symm

/-- The descriptor and call-site facts after a PID 1 receive retry, and the
pipe read waits of its children. No KVM resources can be swept on this path. -/
theorem pid1_receive_resume_facts {s u : KernelState} {es answers task entry it}
    (mi : MachineInv s) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    (Pid1OutstandingWrite u ∧ (∀ n, Pid1NsmIoctl u n) ∧ ForkPipeStatuses u) ∧ ChildFds.BlockedReadPipe u := by
  obtain ⟨result, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨g, m, original, saved, wait, pre, post, lookup, was, history, trace, around⟩ :=
    Resume.resume_trace_full (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
      mi.sockets (fun t e w => facts.waits pid1 t e w) ran
  cases Option.some.inj (found.symm.trans lookup)
  cases phase.symm.trans was
  have retained := mi.fds.blockedSession found (.inl phase)
  have kept := receiveRetry_rows (by
    simpa only [Pid1DescriptorRetains, KernelData.fileTable?, pre.tables] using retained) trace
  have tables := post.tables.trans (kept.tables.trans pre.tables)
  have peer {other} (ne : other ≠ pid1) : result.kernel.task? other = s.external.task? other := by
    simpa only [KernelData.task?, post.tasks, pre.tasks] using kept.peers other ne
  have mKvm := Contracts.Attempt.noKvm_of_tables mi.pid1.noKvm
    (kept.opened.trans around.before.openFiles) (kept.kvm.trans around.before.kvm)
  have final := around.after mKvm
  have files := (congrArg KernelData.openFiles final).trans (kept.opened.trans around.before.openFiles)
  have off (sel : result.kernel.current = some pid1) : False := around.away (history.current _ sel)
  have session : Pid1BlockedSessionDescriptor {s with external := result.kernel} := by
    intro new e next hit waiting
    have mid : m.task? pid1 = some new := by simpa only [KernelData.task?, post.tasks] using hit
    rcases waiting with read | write
    · have eq := kept.blocked new e _ mid read
      cases eq
      simpa only [Pid1DescriptorRetains, KernelData.fileTable?, tables] using retained
    · cases kept.blocked new e _ mid write
  constructor
  · refine ⟨⟨?_, ?_⟩, fun n => ⟨?_, session⟩, fun selected => (off selected.1).elim⟩
    · rintro e n ⟨b, row, pending, _⟩
      exact (kept.noPending b e (final ▸ row) pending).elim
    · rintro e ⟨b, w, oldId, row, waiting, number, _⟩
      have midrow : m.task? pid1 = some b := final ▸ row
      have src := kept.blocked b e w midrow waiting
      have saved := (history.self b row).2.2.1 e (.inl ⟨w, waiting⟩)
      subst e
      subst w
      obtain ⟨id, target, view, classify⟩ := mi.fds.writeBlocked
        ⟨task, _, it.file, found, phase, number, rfl⟩
      have held := view.blocked task _ found phase
      have opened := view.opened
      refine ⟨id, target, ⟨?_, ?_, ?_⟩, classify⟩
      · simpa only [files] using opened
      · intro caller was pending
        cases Option.some.inj (row.symm.trans was)
        cases waiting.symm.trans pending
      · intro caller reason was blocked
        cases Option.some.inj (row.symm.trans was)
        cases waiting.symm.trans blocked
        exact held
    · intro pending _ _
      exact (off (pendingSyscall_lookup pending).1).elim
  · intro id new e w child engine row blocked number
    have prior := (peer child).symm.trans row
    have exe := childExecutable_of_task (s := s) (u := {s with external := result.kernel})
      history.exe row prior rfl
    obtain ⟨file, wait, slot⟩ := mi.childFds.readWaits child (exe.symm.trans engine) prior blocked number
    refine ⟨file, wait, ?_⟩
    simpa only [descriptorId, row, prior, Option.bind_eq_bind, Option.bind_some, KernelData.fileTable?, tables] using slot

/-- A PID 1 receive retry preserves its session descriptor and the pipe read
wait of every blocked engine child, including across growth and driver release. -/
theorem pid1_receive_resume {s u : KernelState} {es answers task entry it}
    (mi : MachineInv s) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry (.socket (.vsock (.receive it))))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    Pid1BlockedSessionDescriptor u ∧ ChildFds.BlockedReadPipe u := by
  obtain ⟨calls, children⟩ := pid1_receive_resume_facts mi found phase step
  exact ⟨(calls.2.1 0).2, children⟩

end ProvableZdr.Gate.Proof
