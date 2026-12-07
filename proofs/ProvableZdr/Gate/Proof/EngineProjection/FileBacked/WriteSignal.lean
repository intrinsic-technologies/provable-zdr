import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Fatal

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Extra.EngineReplay
open BufferAction

private theorem prepare {base} (target : Tid) (t : Task) :
    BufferAction base (SendSignal.prepare target t Signal.SIGPIPE Signal.SI_USER) := by
  have discard_ (p : ProcessId) : BufferAction base (SendSignal.discardInitStop p Signal.SIGPIPE) := ret false
  have act (g : Process) : BufferAction base (SendSignal.action g Signal.SIGPIPE) := by
    unfold SendSignal.action; repeat' buffer_step
  have ignored (k p b a) : BufferAction base (SendSignal.ignored k p b a Signal.SIGPIPE) := by
    unfold SendSignal.ignored; repeat' buffer_step
  -- lean-x86: `queueEntry` reads `__sigqueue_alloc`'s outcome (`QueueAllocation.read`).
  have alloc : BufferAction base SendSignal.QueueAllocation.read := by
    unfold SendSignal.QueueAllocation.read readSucceedsOr; repeat' buffer_step
  have info (t p proc user) : BufferAction base (SendSignal.queueEntry t p proc user Signal.SIGPIPE Signal.SI_USER) := by
    unfold SendSignal.queueEntry; repeat' first | with_reducible exact alloc | buffer_step
  unfold SendSignal.prepare
  repeat' first | with_reducible apply discard_ | with_reducible apply act | with_reducible apply ignored
                | with_reducible apply info | with_reducible exact quietPacket (fun _ => Sub.IoRetry.GrewWalk.Own.process)
                | buffer_step

private theorem fatalExits (pid : ProcessId) (st : ExitStatus) :
    (privconst% ProvableZdr.Gate.Proof.Files.ExecInstall ProvableZdr.Gate.Proof.Files.ExecInstall.Returns)
      (Exit.fatal pid st) (· = .exits) := by
  unfold Exit.fatal
  repeat' first | (rintro _ _ _ ⟨⟩; rfl)
                | (with_reducible apply (privconst% ProvableZdr.Gate.Proof.Files.ExecInstall ProvableZdr.Gate.Proof.Files.ExecInstall.tail); intro x)
                | dsimp only | split

private theorem sigpipe {base tid c} (old : SoloRaw tid c.kernel) (prior : CopyStep base c.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (cur : c.kernel.current = some tid)
    (pending : ∀ t, c.kernel.task? tid = some t → FatalSource t.phase) (who : Tid) (task : Task) :
    Attempt base c (Tkill.send who task Signal.SIGPIPE Signal.SI_USER) := by
  unfold Tkill.send
  apply Attempt.bindAt (prepare ..) prior
  intro delivery mid prep
  have eq := io_prepare_kernel (.inl rfl) who task Signal.SI_USER c mid delivery prep
  have kept : CopyStep base mid.kernel := eq ▸ prior
  cases delivery with
  | dropped => exact Attempt.ofAction (.ret _) kept
  | queued info =>
    apply Attempt.ofAction _ kept
    dsimp only
    refine BufferAction.bind ?_ ?_
    · unfold SendSignal.queue; apply BufferAction.update; intro _; exact .tables rfl
    intro _; exact .ret _
  | fatal =>
    apply Attempt.bindAt (quietPacket (fun _ => Sub.IoRetry.GrewWalk.Own.task)) kept
    intro caller next read
    obtain ⟨same,atTask⟩ := run_getCurrentTask read
    subst next
    rw [eq] at atTask
    have row : c.kernel.task? tid = some caller := by simpa only [KernelData.currentTask?,cur,Option.bind_some] using atTask
    have pid := (old.1.1.owner _ _ row).2
    obtain ⟨proc,pg,_⟩ := old.1.1.group _ row
    constructor
    · intro last out ran live
      exact (live (fatalExits _ _ _ _ _ ran)).elim
    · intro i a n r bad
      exact (fatalNoGrowth (c := mid) _ (eq ▸ row) (eq ▸ old.1.1.singleton row)
        (pending caller row) (eq ▸ (pid ▸ pg)) (pid ▸ ordinary)
        (eq ▸ SoloNonSocket.terminal (tid := tid) old.2 row) bad).elim

theorem notifyAfter {base : KernelData} (id : PipeId) (first : Bool) : BufferAction base
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | with_reducible apply notifyReaders | with_reducible apply notifyWriters | buffer_step

private theorem notifyQuiet (id : PipeId) (first : Bool) : Files.NoGrowth
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' first | (with_reducible apply Files.NoGrowth.bind; rotate_left; intro _)
                | (rintro _ _ _ _ _ ⟨⟩) | with_reducible apply Files.NoGrowth.get | (try dsimp only); split

theorem brokenPipe {base tid c} (old : SoloRaw tid c.kernel) (prior : CopyStep base c.kernel)
    (ordinary : tid.toProcessId ≠ .namespaceInit) (cur : c.kernel.current = some tid)
    (pending : ∀ t, c.kernel.task? tid = some t → FatalSource t.phase) (who : Tid) (task : Task)
    (id : PipeId) (first : Bool) (value : BitVec 64) :
    Attempt base c (Tkill.send who task Signal.SIGPIPE Signal.SI_USER >>= fun sent =>
      (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first >>= fun _ =>
      if sent matches .exits then pure .exits else pure (.returns value)) := by
  have signal := sigpipe old prior ordinary cur pending who task
  constructor
  · intro last out ran active
    obtain ⟨sent,mid,one,tail⟩ := run_bind_ok ran
    obtain ⟨_,u,notified,done_⟩ := run_bind_ok tail
    cases sent <;> cases done_ <;> first
      | exact (active rfl).elim
      | exact (notifyAfter id first).ok (signal.1 one (by intro h; cases h)) notified
  · intro i a n r bad
    rcases KWalk.run_bind_error bad with err | ⟨sent,mid,one,tail⟩
    · exact signal.2 err
    · rcases KWalk.run_bind_error tail with err | ⟨_,_,_,e⟩
      · exact (notifyQuiet id first _ _ _ _ _ err).elim
      · cases sent <;> cases e

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
