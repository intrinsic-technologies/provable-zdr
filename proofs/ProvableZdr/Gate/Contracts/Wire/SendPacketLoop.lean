import ProvableZdr.Gate.Contracts.Wire.SendPacket

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket LinuxUser.Socket
open LinuxUser.Syscalls.Socket.Message

/-- An errno check (packet allocation) consumes
one answer. A malformed answer stops before stack growth or any kernel effect. -/
theorem error_answer_cases (ctx : Context) (errors : List Errno) :
    (∃ rest, ctx.answers = .value 0 :: rest ∧ (readErrorAnswer? errors).run ctx =
      .ok (none,{ctx with answers := rest})) ∨
    (∃ err rest, err ∈ errors ∧ ctx.answers = .error err :: rest ∧ (readErrorAnswer? errors).run ctx =
      .ok (some err,{ctx with answers := rest})) ∨
    (∃ err, (err = ReplyError.missing ∨ err = .invalid) ∧ (readErrorAnswer? errors).run ctx = .error (.input err)) := by
  cases ctx with
  | mk k answers events growths cpu =>
    cases answers with
    | nil => exact .inr (.inr ⟨_,.inl rfl,rfl⟩)
    | cons head tail =>
      cases head with
      | value n =>
        cases n with
        | zero => exact .inl ⟨tail,rfl,rfl⟩
        | succ n => exact .inr (.inr ⟨_,.inr rfl,rfl⟩)
      | error err =>
        by_cases member : err ∈ errors
        · refine .inr (.inl ⟨err,tail,member,rfl,?_⟩)
          simp [readErrorAnswer?,readAnswer,member,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,
            StateT.get,set,MonadStateOf.set,StateT.set,pure,StateT.pure,Except.bind,Except.pure]
        · refine .inr (.inr ⟨_,.inr rfl,?_⟩)
          simp [readErrorAnswer?,readAnswer,member,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,
            StateT.get,set,MonadStateOf.set,StateT.set,pure,StateT.pure,Except.bind,Except.pure]
          rfl
      | _ => exact .inr (.inr ⟨_,.inr rfl,rfl⟩)

abbrev SendAcc := Option Outcome × SocketTransfer × Nat

/-- One iteration of the VSOCK send loop. The saved iterator and remaining
credit advance only after allocation and a successful user copy. -/
def sendChunk (id : SocketId) (peer : VsockAddress) (q : VsockStream) (_ : Nat) (a : SendAcc) :
    SysM (ForInStep SendAcc) := do
  let next := a.2.1
  let space := a.2.2
  let n := min vsockMaxPacket (min next.remaining space)
  let stop := fun (err : Errno) => ForInStep.done (some (.returns
    (if next.completed == 0 then err.result else BitVec.ofNat 64 next.completed)),next,space)
  if let some err ← readErrorAnswer? [.ENOMEM] then return stop err
  let some bytes ← gather next.buffers n | return stop .ENOMEM
  Network.emit id (.stream bytes)
  let credit := space-n
  modifyKernel fun k => k.modifySocket id ({· with protocolState := .vsock (.connected peer {q with sendSpace := credit})})
  return .yield (none,advance next n,credit)

/-- The continuation of a live send after it has resolved the held socket. -/
theorem send_retry_loop {ctx it id sock peer q} (conn : Connected ctx it id sock peer q)
    (openWrite : sock.shutdown.write = false)
    (openPeer : q.peerReadShut = false) (port : peer.port ≠ -1) :
    (Vsock.send it).run ctx = (do
      let a ← forIn [:(min it.remaining q.sendSpace + vsockMaxPacket - 1) / vsockMaxPacket]
        ((none,it,q.sendSpace) : SendAcc) (sendChunk id peer q)
      match a.1 with
      | some out => pure out
      | none => if a.2.1.remaining == 0 then pure (.returns (BitVec.ofNat 64 a.2.1.completed))
                else waitForCredit a.2.1).run ctx := by
  unfold Vsock.send
  change (vsockHeld it.file >>= _).run ctx = _
  rw [StateT.run_bind,conn.held,ok_bind]
  have dest : (peer.port == -1) = false := beq_eq_false_iff_ne.mpr port
  simp only [openWrite,openPeer,Bool.or_self,Bool.false_eq_true,ite_false,
    anyPort_def,dest]
  congr 2
  · congr 1
    funext i a
    simp only [sendChunk,openPeer]
    rfl
  · funext a
    obtain ⟨out,it,space⟩ := a
    cases out <;> rfl


end ProvableZdr.Gate.Contracts.Wire
