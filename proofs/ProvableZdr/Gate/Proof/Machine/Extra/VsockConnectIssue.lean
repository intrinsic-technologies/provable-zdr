import ProvableZdr.Gate.Proof.Machine.Extra.VsockConnectHolder
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

namespace ProvableZdr.Gate.Proof.VsockConnect
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket

/-- A connect can install a wait only for its selected task and its argument file. -/
private def MayInstall (base : KernelData) (file : OpenFileId) (k : KernelData) : Prop :=
  k.current = base.current ∧ ∀ id f, Holds k id f → Holds base id f ∨ base.current = some id ∧ f = file

private theorem mayInstall (file : OpenFileId) (id : SocketId) (sock : LinuxUser.Socket)
    (state : LinuxUser.Socket.VsockState) (bytes : List UInt8) (nb : Bool) {base : KernelData} :
    Files.WriteActions.KernelKeeps (MayInstall base file) (Vsock.connect file id sock state bytes nb) := by
  let R := MayInstall base file
  have read {α} {act : SysM α} (r : Reads act) : Files.WriteActions.KernelKeeps R act := fun h ran => r ran ▸ h
  have setState (st) : Files.WriteActions.KernelKeeps R
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    intro c last v h ran; cases ran; exact ⟨h.1, h.2⟩
  have emit (ev) : Files.WriteActions.KernelKeeps R (Socket.Network.emit id ev) := by
    rintro _ _ _ h ⟨⟩; exact h
  have orGap (es us gap) : Reads (readErrorAnswerOrGap? es us gap) := by
    unfold readErrorAnswerOrGap? noAnswerLeft
    repeat' reads_step
  have block : Files.WriteActions.KernelKeeps R (Syscalls.block (.socket (.vsock (.connect file)))) := by
    intro c last v h ran
    obtain ⟨_,tid,t,e,sel,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
    rw [eq]
    refine ⟨h.1,?_⟩
    rintro i f ⟨a,hit,held⟩
    rw [task?_setTask] at hit
    split at hit
    · rename_i same; subst i; cases hit; cases held; exact .inr ⟨h.1.symm.trans sel,rfl⟩
    · exact h.2 _ _ ⟨a,hit,held⟩
  unfold Vsock.connect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' (try dsimp only) <;> first
    | with_reducible apply setState
    | with_reducible apply emit
    | with_reducible exact read (orGap _ _ _)
    | with_reducible exact block
    | with_reducible exact read (Walk.Reads.errors _)
    | with_reducible exact read Walk.Reads.task
    | with_reducible exact read Walk.Reads.getState
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | with_reducible apply Files.WriteActions.KernelKeeps.branch
    | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
    | split

private def Nonblocked (op : SysM Outcome) : Prop :=
  ∀ {c last : Context} {out}, out ≠ .blocked → op.run c = .ok (out,last) → last.kernel.tasks = c.kernel.tasks

private theorem unchanged_before {α} {act : SysM α} {tail : α → SysM Outcome}
    (unchanged : ∀ {c last : Context} {v}, act.run c = .ok (v,last) → last.kernel.tasks = c.kernel.tasks)
    (next : ∀ v, Nonblocked (tail v)) : Nonblocked (act >>= tail) := by
  intro c last out other ran
  obtain ⟨v,mid,first,second⟩ := run_bind_ok ran
  exact (next v other second).trans (unchanged first)

private theorem connect_nonblocked (file id sock state bytes nb) : Nonblocked (Vsock.connect file id sock state bytes nb) := by
  have read {α} {act : SysM α} (r : Reads act) {cont : α → SysM Outcome} (rest : ∀ x, Nonblocked (cont x)) :
      Nonblocked (act >>= cont) := unchanged_before (fun ran => congrArg KernelData.tasks (r ran)) rest
  have block : Nonblocked (Syscalls.block (.socket (.vsock (.connect file)))) := by
    intro c last out other ran
    exact (other (Contracts.Attempt.block_run_frame ran).1).elim
  have emit (ev) {cont : Unit → SysM Outcome} : (∀ x, Nonblocked (cont x)) →
      Nonblocked (Socket.Network.emit id ev >>= cont) := unchanged_before (fun ran => by cases ran; rfl)
  have orGap (es us gap) : Reads (readErrorAnswerOrGap? es us gap) := by
    unfold readErrorAnswerOrGap? noAnswerLeft
    repeat' reads_step
  have set (st) {cont : Unit → SysM Outcome} : (∀ x, Nonblocked (cont x)) →
      Nonblocked (((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) >>= cont) :=
    unchanged_before (fun ran => by cases ran; rfl)
  have ret (out : Outcome) : Nonblocked (pure out) := by rintro _ _ _ _ ⟨⟩; rfl
  have impossible {α} (why : Stop) (cont : α → SysM Outcome) : Nonblocked ((throw why : SysM α) >>= cont) := by
    intro c last out _ ran
    obtain ⟨_,_,bad,_⟩ := run_bind_ok ran
    cases bad
  have tail {op : SysM Outcome} (one : Nonblocked op) : Nonblocked (op >>= fun v => pure v) := by
    intro c last out other ran
    obtain ⟨_,_,left,right⟩ := run_bind_ok ran
    cases right
    exact one other left
  have branch (test : Prop) [Decidable test] (a b : SysM Outcome) (yes : Nonblocked a) (no : Nonblocked b) :
      Nonblocked (if test then a else b) := by split <;> assumption
  unfold Vsock.connect
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.awaitConnection))))
  repeat' (try dsimp only) <;> (try simp only [Bool.false_eq_true,ite_false,ite_true,pure_bind]) <;> first
    | with_reducible apply branch
    | with_reducible exact block
    | with_reducible exact tail block
    | with_reducible apply ret
    | with_reducible apply impossible
    | with_reducible refine emit _ (fun _ => ?_)
    | with_reducible refine set _ (fun _ => ?_)
    | with_reducible refine read Walk.Reads.getState (fun _ => ?_)
    | with_reducible refine read Walk.Reads.task (fun _ => ?_)
    | with_reducible refine read (Walk.Reads.errors _) (fun _ => ?_)
    | with_reducible refine read (orGap _ _ _) (fun _ => ?_)
    | split

/-- On a blocking connect the overlap test excludes prior holders of the file.
On all other returns the task table is unchanged. -/
theorem connectUnique {c last : Context} {file id sock state bytes nb out}
    (old : VsockConnectHolderUnique c.kernel)
    (ran : (Vsock.connect file id sock state bytes nb).run c = .ok (out,last)) :
    VsockConnectHolderUnique last.kernel := by
  by_cases blocked : out = .blocked
  · cases blocked
    have clear := connect_excludes_old ran
    have initial : MayInstall c.kernel file c.kernel := ⟨rfl,fun _ _ h => .inl h⟩
    have kept := mayInstall file id sock state bytes nb initial ran
    intro f i j hi hj
    rcases kept.2 i f hi with a | ⟨x,rfl⟩
    · rcases kept.2 j f hj with b | ⟨_,rfl⟩
      · exact old _ _ _ a b
      · exact (clear i a).elim
    · rcases kept.2 j _ hj with b | ⟨y,_⟩
      · exact (clear j b).elim
      · exact Option.some.inj (x.symm.trans y)

  · exact old.of_kept (Kept.tables (connect_nonblocked file id sock state bytes nb blocked ran))

private def CanConnect (k : KernelData) := VsockConnectHolderUnique k ∧ OnlyVsockSockets k

private theorem handler (args : Connect.Arguments) : Files.WriteActions.KernelKeeps CanConnect (Connect.execute args) := by
  have read {α} {act : SysM α} (r : Reads act) : Files.WriteActions.KernelKeeps CanConnect act :=
    fun h ran => r ran ▸ h
  have call (file id sock st bytes nb) : Files.WriteActions.KernelKeeps CanConnect (Vsock.connect file id sock st bytes nb) :=
    fun h ran => ⟨connectUnique h.1 ran,Files.vsock_connect_protocols file id sock st bytes nb h.2 ran⟩
  have desc (fd) : Reads (LinuxUser.Syscalls.Files.openDescription? fd) := by
    unfold LinuxUser.Syscalls.Files.openDescription?
    repeat' first | with_reducible exact Walk.Reads.table | with_reducible apply Walk.Reads.descriptor | reads_step
  have optional (c : Prop) [Decidable c] (addr n) :
      Reads (if c then pure (some []) else readUserBytes addr n) := by
    split <;> first | apply Walk.Reads.ret | apply Walk.Reads.readBytes
  have socket_case (file : OpenFile) {f : Except Errno (SocketId × LinuxUser.Socket) → SysM Outcome}
      (bad : ∀ err, Files.WriteActions.KernelKeeps CanConnect (f (.error err)))
      (good : ∀ id sock st, sock.protocolState = .vsock st → Files.WriteActions.KernelKeeps CanConnect (f (.ok (id,sock)))) :
      Files.WriteActions.KernelKeeps CanConnect (socketFromFile file >>= f) := by
    intro ctx last value prior ran
    rw [StateT.run_bind] at ran
    unfold socketFromFile at ran
    cases target : file.target <;> simp only [target,OpenTarget.testSocket,StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind] at ran <;>
      first | contradiction | exact bad _ prior ran | skip
    split at ran
    · rename_i sock lookup
      obtain ⟨st,kind⟩ := prior.2 _ sock lookup
      exact good _ sock st kind prior ran
    · contradiction
  unfold Connect.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind,Bool.false_eq_true,ite_false,ite_true]) <;> first
    | with_reducible exact call ..
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (call ..) (fun _ => Files.WriteActions.KernelKeeps.ret _)
    | with_reducible apply Files.WriteActions.KernelKeeps.ret
    | with_reducible apply Files.WriteActions.KernelKeeps.stop
    | rw [‹LinuxUser.Socket.protocolState _ = .vsock _›]
    | with_reducible refine socket_case _ (fun _ => ?_) (fun _ _ _ kind => ?_)
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (read (desc _)) (fun _ => ?_)
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (read (Walk.Reads.readBytes _ _)) (fun _ => ?_)
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (read (optional _ _ _)) (fun _ => ?_)
    | with_reducible refine Files.WriteActions.KernelKeeps.seq (read (Walk.Reads.errors _)) (fun _ => ?_)
    | split

/-- An accepted connect call tests outstanding holders before installing a new wait.
Stack growth and the driver's final sweep keep the task table. -/
theorem dispatched_connect {k raw answers cpu r} (old : VsockConnectHolderUnique k) (net : OnlyVsockSockets k)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) : VsockConnectHolderUnique r.kernel := by
  apply (Walk.dispatch_rel (R := VsockConnectHolderUnique) (post := fun _ => True)
    (handler := fun a => growingStacks (Connect.execute (.decode a))) rfl ?_ ?_ ran).1
  · intro last out body
    refine ⟨?_,trivial⟩
    apply Installs.retry_fields (P := CanConnect) (Q := VsockConnectHolderUnique) _ _ ⟨old,net⟩ body
    · intro g id a n p b prior
      unfold StackGrowth.grow
      split <;> exact ⟨prior.1.of_kept (Kept.tables rfl),prior.2⟩
    · intro ctx next v h accepted
      exact (handler _ h accepted).1
  · exact fun h quiet => h.of_kept (Kept.tables quiet.tasks)

end ProvableZdr.Gate.Proof.VsockConnect
