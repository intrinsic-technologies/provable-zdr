import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.IoFatal

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers

/-- The fatal path stops after committing a process group to staged teardown. -/
def Staged (k u : KernelData) : Prop :=
  ∃ pid proc status, u = VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)

/-- At a gate I/O site a successful SIGPIPE exit can only be the fatal branch. -/
theorem signal {c last : Context} {tid t} (ready : Files.DeliveryReady c.kernel)
    (ran : (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER).run c = .ok (.exits,last)) :
    Staged c.kernel last.kernel := by
  unfold Tkill.send at ran
  obtain ⟨delivery,mid,prep,tail⟩ := Walk.run_bind_ok ran
  have same := io_prepare_kernel (Or.inl rfl) tid t Signal.SI_USER c mid delivery prep
  cases delivery with
  | dropped v => cases tail
  | queued i =>
    obtain ⟨_,_,_,returned⟩ := Walk.run_bind_ok tail
    cases returned
  | fatal =>
    unfold SendSignal.killCaller at tail
    obtain ⟨caller,next,read,called⟩ := Walk.run_bind_ok tail
    obtain ⟨rfl,_⟩ := run_getCurrentTask read
    obtain ⟨p,_,eq⟩ := staged_fatal (same ▸ ready) called
    exact ⟨_,p,_,same ▸ eq⟩

private theorem after_notify {c last : Context} {id first}
    (usable : usableFiles c.kernel)
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first).run c = .ok ((),last)) :
    last.kernel = c.kernel := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  intro ran
  have readers (v : Context) (id : PipeId) (ok : usableFiles v.kernel) :
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id).run v = .ok ((),v) := by
    change Except.ok ((),{v with kernel := {v.kernel with openFiles := v.kernel.openFiles.mapEpolls _}}) = _
    rw [epoll_fixed ok]
  have writers (v : Context) (id : PipeId) (ok : usableFiles v.kernel) :
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id).run v = .ok ((),v) := by
    change Except.ok ((),{v with kernel := {v.kernel with openFiles := v.kernel.openFiles.mapEpolls _}}) = _
    rw [epoll_fixed ok]
  obtain ⟨_,mid,notified,tail⟩ := Walk.run_bind_ok ran
  cases (readers c id usable).symm.trans notified
  have tail := Transfers.run_get_bind tail
  try dsimp only at tail
  split at tail
  · cases (writers c id usable).symm.trans tail
    rfl
  · cases tail
    rfl

set_option quotPrecheck false
local notation "Notify" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
local notation "WriteResult" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writeResult

private def Fatal (op : SysM Outcome) : Prop :=
  ∀ {c last : Context}, Files.DeliveryReady c.kernel → usableFiles c.kernel →
    op.run c = .ok (.exits,last) → Staged c.kernel last.kernel

private theorem broken (id : PipeId) (first : Bool) (written : Nat) : Fatal (do
    let sent ← Tkill.send (← getCurrent) (← getCurrentTask) Signal.SIGPIPE Signal.SI_USER
    Notify id first
    if sent matches .exits then return .exits
    return .returns (WriteResult written Errno.EPIPE)) := by
  intro c last ready usable ran
  obtain ⟨_,c1,cur,t1⟩ := Walk.run_bind_ok ran
  obtain ⟨rfl,_⟩ := run_getCurrent cur
  obtain ⟨_,c2,task,t2⟩ := Walk.run_bind_ok t1
  obtain ⟨rfl,_⟩ := run_getCurrentTask task
  obtain ⟨sent,mid,sig,t3⟩ := Walk.run_bind_ok t2
  obtain ⟨_,next,wake,end_⟩ := Walk.run_bind_ok t3
  cases sent <;> cases end_
  obtain ⟨pid,p,st,eq⟩ := signal ready sig
  have usable' : usableFiles mid.kernel := by
    rw [eq]
    exact fun id f found => by
      let base := c2.kernel
      let staged := VM.startGroupExitMembers base pid p st (base.threadsInOrder pid)
      have fields := (KernelFrame.Stored.groupExit base pid p st (base.threadsInOrder pid)).fields
      have files : staged.openFiles = base.openFiles := by exact (congrArg KernelData.openFiles fields : _)
      have samePipes : staged.pipes = base.pipes := by exact (congrArg KernelData.pipes fields : _)
      have sockets : staged.sockets = base.sockets := by exact (congrArg KernelData.sockets fields : _)
      change staged.openFiles.openFiles.get? id = some f at found
      change (match f.target with | .pipe p => (staged.pipe? p).isSome = true | .socket i => (staged.socket? i).isSome = true | .epoll _ => False | _ => True)
      have old := usable id f (by simpa only [files] using found)
      cases tag : f.target <;> simp only [tag,KernelData.pipe?,KernelData.socket?,samePipes,sockets] at old ⊢ <;> exact old
  exact ⟨pid,p,st,(after_notify usable' wake).trans eq⟩

private theorem pass (file opened id buffers count written first) :
    Fatal ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  intro c last ready usable ran
  cases readers : c.kernel.pipeHasReader id with
  | true =>
    rcases SetterFrame.PipeIO.write_pass_results _ _ _ _ _ _ _ readers ran with ⟨_,bad⟩ | bad <;> cases bad
  | false =>
    rw [Contracts.Reply.pipe_write_pass_def] at ran
    obtain ⟨pipe,mid,look,tail⟩ := Walk.run_bind_ok ran
    obtain ⟨rfl,_⟩ := Good.pipeOf_run look
    have tail := Transfers.run_get_bind tail
    simp only [readers,Bool.not_false,ite_true] at tail
    exact broken id first written ready usable tail

theorem pipe (file opened id buffer count) : Fatal (Pipe.write file opened id buffer count) := by
  intro c last ready usable ran
  unfold Pipe.write at ran
  dsimp +zetaHave only at ran
  split at ran
  · cases ran
  · exact pass _ _ _ _ _ _ _ ready usable ran

theorem vector (file opened id addr count) : Fatal (Pipe.vector file opened id addr count true) := by
  intro c last ready usable ran
  unfold Pipe.vector at ran
  obtain ⟨v,mid,read,tail⟩ := Walk.run_bind_ok ran
  have eq := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs _ _ read
  cases v <;> simp only [↓reduceIte] at tail <;> first | cases tail | exact eq ▸ pass _ _ _ _ _ _ _ (eq ▸ ready) (eq ▸ usable) tail

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
