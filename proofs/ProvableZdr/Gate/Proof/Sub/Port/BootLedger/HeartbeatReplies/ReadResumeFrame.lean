import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadFrame
import ProvableZdr.Gate.Proof.Machine.ParentSocketRead
import ProvableZdr.Gate.Contracts.Wire.ReadResumeDispatch

namespace ProvableZdr.Gate.Proof.Boot.K2d
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts.Wire Contracts.Attempt

private theorem receive_body_frame {k : KernelData} {t entry it id sock peer queue}
    {body : SysM Outcome} {ctx last : Context} {out}
    (quiet : t.signalPending = false)
    (conn : Connected {ctx with kernel := resumeKernel k t entry} it id sock peer queue)
    (started : ctx.kernel = Resume.started k pid1 t entry)
    (chosen : Resume.ChosenBody pid1 t entry (.socket (.vsock (.receive it))) body)
    (ran : body.run ctx = .ok (out, last)) :
    SockFrame ctx.kernel last.kernel ∧ out ≠ .exits := by
  have active : ctx.kernel.currentTask? = some {t with phase := .syscall entry} := by
    rw [started]
    simp [Resume.started, KernelData.currentTask?, task?_setTask]
  have current : getCurrentTask.run ctx = .ok ({t with phase := .syscall entry}, ctx) := by
    simp [getCurrentTask, StateT.run_bind, StateT.run_get, active, StateT.run_pure]
    rfl
  have conn' : Connected ctx it id sock peer queue := by
    have eq : {ctx with kernel := resumeKernel k t entry} = ctx := by
      cases ctx
      simp_all [Resume.started, resumeKernel]
    rwa [eq] at conn
  have walk (intr : Bool) (run : (Socket.Vsock.resumeTransfer it false intr).run ctx = .ok (out, last)) :
      SockFrame ctx.kernel last.kernel ∧ out ≠ .exits := by
    unfold Socket.Vsock.resumeTransfer at run
    rw [StateT.run_bind, current, ok_bind] at run
    change ((if t.signalPending then _ else Socket.Vsock.receive it true) : SysM Outcome).run ctx = _ at run
    simp only [quiet, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨frame, effect⟩ := receive_frame conn' true run
    exact ⟨frame, fun e => by subst out; cases effect⟩
  cases chosen with
  | retry eq => cases eq; exact walk false ran
  | interrupt eq => cases eq; exact walk true ran
  | signal eq => cases eq

private theorem receive_trace_frame {k m : KernelData} {t entry it id sock peer queue}
    (quiet : t.signalPending = false)
    (held : DescriptorRetains k it.file)
    (connection : ∀ ctx : Context, Connected {ctx with kernel := resumeKernel k t entry} it id sock peer queue)
    (trace : Resume.RetryTrace k m pid1 t entry (.socket (.vsock (.receive it)))) : SockFrame k m := by
  cases trace with
  | @intro body ctx mid out committed es chosen start ran recorded released =>
    obtain ⟨frame, noExit⟩ := receive_body_frame quiet (connection ctx) start chosen ran
    have tables : mid.kernel.fileTables = k.fileTables := frame.tables.trans (by rw [start]; rfl)
    let final := { committed with current := Resume.restoredSelection k committed out }
    change final.releaseOpenFilesChecked _ = .ok (m, _) at released
    have finalTables : final.fileTables = k.fileTables := by
      dsimp only [final]
      cases recorded <;> exact tables
    have retain := (held.of_tables finalTables).held
    have release : (Wait.socket (.vsock (.receive it))).releaseOrder final.openFileHeld = [] := by
      simp [Wait.releaseOrder, Wait.references, SocketWait.references, retain]
    rw [release] at released
    have eq : m = final := (congrArg Prod.fst (Except.ok.inj released)).symm
    rw [eq]
    dsimp only [final]
    have same : ctx.kernel.sockets = k.sockets := by rw [start]; rfl
    have quietNsm : ctx.kernel.drivers.nsmRequests = k.drivers.nsmRequests := by rw [start]; rfl
    refine ⟨finalTables, ?_, ?_, ?_, ?_, ?_⟩
    · cases recorded <;> exact frame.files.trans (by rw [start]; rfl)
    · cases recorded <;> first | rfl | contradiction
    · cases recorded <;> exact frame.kvm.trans (by rw [start]; rfl)
    · cases recorded <;> exact same ▸ frame.peers
    · cases recorded <;> exact frame.nsm.trans quietNsm

/-- A VSOCK receive retry keeps descriptors, socket peers, the NSM log and each other task.
The descriptor-retention premise prevents releasing the socket after a successful retry. -/
theorem read_resume_frame {s u : KernelState} {answers es t entry it id sock peer queue}
    {args : Files.Read.Arguments} {file flags}
    (mi : MachineInv s) (found : s.external.task? pid1 = some t)
    (blocked : t.phase = .blocked entry (.socket (.vsock (.receive it))))
    (away : s.external.current ≠ some pid1)
    (shape : it = Socket.Stream.scalar file flags args.buffer (min args.count.toNat Files.maxRwCount))
    (range : args.buffer.toNat + args.count.toNat ≤ AddressSpace.userAddressLimit)
    (retained : DescriptorRetains s.external it.file)
    (conn : Connected ⟨resumeKernel s.external t entry, answers, [], none, Engine.cpuInfo P⟩
      it id sock peer queue)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    es = [] ∧ ReadResumeResult args entry it u.external ∧
      (∀ n, descriptorFile? u pid1 n = descriptorFile? s pid1 n) ∧
      PN s.external u.external ∧
      (∀ tid, tid ≠ pid1 → u.external.task? tid = s.external.task? tid) := by
  let k := s.external
  let Pre (g : KernelData) := g.task? pid1 = some t ∧ g.current ≠ some pid1 ∧
    g.tasks = k.tasks ∧ Files.DeliveryReady g ∧ OnlyVsockSockets g ∧
    VM.NoKvm g ∧ g.sockets = k.sockets ∧ SockFrame k g
  let Post (g : KernelData) := ReadResumeResult args entry it g ∧
    (∀ n, descriptorFile? {s with external := g} pid1 n = descriptorFile? s pid1 n) ∧
    PN k g ∧ (∀ tid, tid ≠ pid1 → g.task? tid = k.task? tid)
  have quiet := mi.pid1.pid1Quiet.not_pending found
  obtain ⟨r, ran, _⟩ := Resume.resume_cases step
  obtain ⟨uEq, ev⟩ := accepted_resume_state ran step
  obtain ⟨v, last, run, kernel⟩ := syscalls_run_ok ran
  have start : Pre k := ⟨found, away, rfl, .of_process mi.pid1.pid1Process mi.defaultActions, mi.sockets,
    ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩, rfl, SockFrame.refl _⟩
  have result := (privconst% ProvableZdr.Gate.Contracts.Wire.ReadResumeDispatch
      ProvableZdr.Gate.Contracts.Wire.growing_completion) (pre := Pre) (post := Post) start (by
    intro g i a n perm kind old
    rcases old with ⟨hit, off, tasks, ready, sockets, noKvm, same, fr⟩
    have safe := noKvm_of_tables (k' := StackGrowth.grow g i a n perm kind) noKvm
      (sameTables_grow ..).openFiles (sameTables_grow ..).kvm
    have grown := (Handled.of_quiet (Quiet.grow g i a n perm kind)).ready ready
    have frame := fr.trans ((privconst% ProvableZdr.Gate.Proof.Sub.Port.BootLedger.HeartbeatReplies.ReadFrame
      ProvableZdr.Gate.Proof.Boot.K2d.grow_frame) g i a n perm kind)
    refine ⟨?_, ?_, ?_, grown, ?_, safe, ?_, frame⟩ <;>
      unfold StackGrowth.grow <;> split <;> assumption) (by
    intro ctx z after old finished
    obtain ⟨hit, off, oldTasks, ready, sockets, noKvm, same, fr⟩ := old
    have held := retained.of_tables fr.tables
    have linked (c : Context) : Connected {c with kernel := resumeKernel ctx.kernel t entry}
        it id sock peer queue := by
      obtain ⟨opened, atFile, target⟩ := conn.file
      refine ⟨⟨opened, ?_, target⟩, ?_, conn.connection⟩
      · change ctx.kernel.openFiles.openFiles.get? it.file = _
        rw [fr.files]
        exact atFile
      · change ctx.kernel.sockets.socket? id = _
        rw [same]
        exact conn.socket
    apply (privconst% ProvableZdr.Gate.Contracts.Wire.ReadResumeDispatch
      ProvableZdr.Gate.Contracts.Wire.driver_completion) hit _ finished
    intro v mid retry
    obtain ⟨events, safe, outcome⟩ :=
      read_resume_step hit blocked off quiet shape range held noKvm (linked ctx) retry
    obtain ⟨t', e, w, found', phase', _, resumed, trace⟩ := Resume.resumeStep_trace ready sockets
      (by intro task entry wait ht hp; cases Option.some.inj (hit.symm.trans ht); rw [blocked] at hp;
          cases hp; trivial) retry
    obtain rfl := Option.some.inj (hit.symm.trans found')
    obtain ⟨rfl, rfl⟩ := Task.Phase.blocked.inj (blocked.symm.trans phase')
    have frame := fr.trans (receive_trace_frame quiet held linked trace)
    have keep := receiveRetry_rows held trace
    refine ⟨events, safe, outcome, ?_, PN.of_frame frame, fun tid ne => ?_⟩
    · obtain ⟨new, present, _⟩ := outcome
      intro n
      unfold descriptorFile?
      simp only [present, found, Option.bind_eq_bind, Option.bind_some, (resumed.self new present).2.1,
        KernelData.fileTable?, frame.tables, frame.files, k]
    · simpa only [KernelData.task?, oldTasks] using keep.peers tid ne) run
  have events : r.events = last.events := by
    unfold Syscalls.run runOutcome at ran
    rw [StateT.run_map, run] at ran
    simp only [bind, Except.bind, Functor.map, Except.map] at ran
    split at ran <;> cases ran <;> rfl
  rw [uEq]
  exact ⟨ev.trans (events.trans result.1), kernel ▸ result.2⟩

end ProvableZdr.Gate.Proof.Boot.K2d
