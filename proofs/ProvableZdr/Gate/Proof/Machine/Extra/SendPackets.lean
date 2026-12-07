import ProvableZdr.Gate.Contracts.Wire.SendPacketLoop
import ProvableZdr.Gate.Proof.Machine.Extra.GatherStop
import ProvableZdr.Gate.Proof.Machine.Extra.TransferReturn

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts.Wire

/-- Packet emission updates the socket table and preserves the connected endpoint
that the waiter will release or retain. -/
structure SendRows (k u : KernelData) (id : SocketId) : Prop where
  core : u = {k with sockets := u.sockets}
  endpoint : ∃ sock peer q, u.socket? id = some sock ∧ sock.protocolState = .vsock (.connected peer q)

private structure SendProgress (k : KernelData) (t : Task) (it : SocketTransfer) (a : SendAcc) : Prop where
  ranges : copyRanges k t .read a.2.1.buffers a.2.1.completed a.2.1.remaining
  flags : a.2.1.flags = it.flags
  file : a.2.1.file = it.file
  stopped : ∀ out, a.1 = some out → ∃ v, out = .returns v ∧ Errno.restartCode? v = none

private def WalkSend {α} (k : KernelData) (id : SocketId) (post : α → Prop) (op : SysM α) : Prop :=
  ∀ c, SendRows k c.kernel id → c.failedGrowths ≠ none →
    match op.run c with
    | .error why => ReadStop k c why
    | .ok (value,last) => post value ∧ SendRows k last.kernel id ∧ last.failedGrowths ≠ none ∧ last.answers.length ≤ c.answers.length

private theorem WalkSend.pure {α k id} {post : α → Prop} (v : α) (h : post v) :
    WalkSend k id post (pure v) := fun _ rows growth => ⟨h,rows,growth,Nat.le_refl _⟩

private theorem WalkSend.bind {α β k id} {pre : α → Prop} {post : β → Prop} {op : SysM α} {f : α → SysM β}
    (first : WalkSend k id pre op) (rest : ∀ x, pre x → WalkSend k id post (f x)) : WalkSend k id post (op >>= f) := by
  intro c rows growth
  have h := first c rows growth
  rw [StateT.run_bind]
  cases ran : op.run c with
  | error why => simpa only [ran,Bind.bind,Except.bind] using h
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [ran] at h
    have tail := rest v h.1 mid h.2.1 h.2.2.1
    dsimp only [Bind.bind,Except.bind]
    cases more : (f v).run mid with
    | error why =>
      rw [more] at tail
      exact ⟨tail.toCopyStop,fun sid a n left eq => List.length_pos_iff.mp
        (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr (tail.packet _ _ _ _ eq)) h.2.2.2)⟩
    | ok pair =>
      obtain ⟨v,last⟩ := pair
      rw [more] at tail
      exact ⟨tail.1,tail.2.1,tail.2.2.1,Nat.le_trans tail.2.2.2 h.2.2.2⟩

private theorem WalkSend.alloc (k : KernelData) (id : SocketId) (errs : List Errno) :
    WalkSend k id (fun val => ∀ e, val = some e → e ∈ errs) (readErrorAnswer? errs) := by
  intro c rows growth
  rcases error_answer_cases c errs with ⟨rest,answers,ran⟩ | ⟨err,rest,member,answers,ran⟩ | ⟨err,kind,ran⟩
  · rw [ran]; exact ⟨(fun _ nope => by cases nope),rows,growth,by simp [answers]⟩
  · rw [ran]; exact ⟨fun _ eq => Option.some.inj eq ▸ member,rows,growth,by simp [answers]⟩
  · rw [ran]
    rcases kind with rfl | rfl <;> exact ⟨⟨.input _,fun _ _ _ _ eq => by cases eq⟩,fun _ _ _ _ eq => by cases eq⟩

private theorem WalkSend.gather {k id t sp bs done left}
    (row : k.currentTask? = some t) (space : k.currentSpace? = some sp)
    (ranges : copyRanges k t .read bs done left) (n : Nat) :
    WalkSend k id (fun _ => True) (Socket.Message.gather bs n) := by
  intro c before activeGrowth
  have sameTask : c.kernel.currentTask? = k.currentTask? := by rw [before.core]; rfl
  have sameSpace : c.kernel.currentSpace? = k.currentSpace? := by rw [before.core]; rfl
  have safe : copyRanges c.kernel t .read bs done left := by rw [before.core]; exact ranges
  have copy := ReadStep.gather (sameTask.trans row) (sameSpace.trans space) safe n c rfl activeGrowth
  cases r : (Socket.Message.gather bs n).run c with
  | error why =>
    rw [r] at copy
    exact ⟨⟨copy.quiet,fun sid a len rem eq => by
      obtain ⟨m,atM⟩ := copy.upper sid a len rem eq
      refine ⟨m,?_⟩
      rw [before.core] at atM; exact atM⟩,copy.packet⟩
  | ok pair =>
    obtain ⟨v,last⟩ := pair; rw [r] at copy
    exact ⟨trivial,copy.kernel ▸ before,copy.activeGrowth,copy.length⟩

private def stepValue {α} : ForInStep α → α
  | .done a | .yield a => a

private theorem SendProgress.error {k t it a} (prior : SendProgress k t it a) (err : Errno)
    (ordinary : Errno.restartCode? err.result = none) :
    SendProgress k t it (some (.returns (if a.2.1.completed == 0 then err.result else BitVec.ofNat 64 a.2.1.completed)),
      a.2.1,a.2.2) := by
  refine ⟨prior.ranges,prior.flags,prior.file,?_⟩
  intro out same
  cases Option.some.inj same
  refine ⟨_,rfl,?_⟩
  split <;> first | exact ordinary | exact transfer_count_ordinary prior.ranges.1

private theorem WalkSend.chunk {k t sp it id} (peer : LinuxUser.Socket.VsockAddress) (q : LinuxUser.Socket.VsockStream)
    (row : k.currentTask? = some t) (space : k.currentSpace? = some sp) (i a)
    (prior : SendProgress k t it a) :
    WalkSend k id (fun v => SendProgress k t it (stepValue v)) (sendChunk id peer q i a) := by
  unfold sendChunk
  apply WalkSend.bind (WalkSend.alloc k id _)
  intro ans allowed
  cases ans with
  | some err =>
    apply WalkSend.pure
    apply prior.error
    have mem := allowed _ rfl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> decide
  | none =>
    dsimp only
    apply WalkSend.bind (WalkSend.gather row space prior.ranges _)
    intro bytes _
    cases bytes with
    | none => exact WalkSend.pure _ (prior.error .ENOMEM (by decide))
    | some bytes =>
      let n := min LinuxUser.Socket.vsockMaxPacket (min a.2.1.remaining a.2.2)
      let credit := a.2.2-n
      let st := LinuxUser.Socket.VsockState.connected peer {q with sendSpace := credit}
      have small : n ≤ a.2.1.remaining := Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)
      intro c before growth
      change SendProgress k t it (none,Contracts.Wire.advance a.2.1 n,credit) ∧
        SendRows k (c.kernel.modifySocket id ({· with protocolState := .vsock st})) id ∧ _ ∧ _
      obtain ⟨sock,_,_,found,_⟩ := before.endpoint
      refine ⟨⟨advance_copy_ranges prior.ranges n small,prior.flags,prior.file,fun _ eq => by cases eq⟩,
        ⟨?_,⟨{sock with protocolState := .vsock st},peer,{q with sendSpace := credit},?_,rfl⟩⟩,growth,Nat.le_refl _⟩
      · unfold KernelData.modifySocket; rw [before.core]
      · exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ConnectRetry ProvableZdr.Gate.Proof.Extra.KernelStop.at_modified)
          c.kernel.sockets found _

private theorem WalkSend.chunks {k t sp it id} (peer : LinuxUser.Socket.VsockAddress) (q : LinuxUser.Socket.VsockStream)
    (row : k.currentTask? = some t) (space : k.currentSpace? = some sp) (xs : List Nat) (a : SendAcc)
    (prior : SendProgress k t it a) :
    WalkSend k id (SendProgress k t it) (forIn xs a (sendChunk id peer q)) := by
  induction xs generalizing a with
  | nil => exact WalkSend.pure _ prior
  | cons i xs ih =>
    rw [List.forIn_cons]
    apply WalkSend.bind (WalkSend.chunk peer q row space i a prior)
    rintro (v | v) good
    · exact WalkSend.pure _ good
    · exact ih v good

/-- A live send either returns an ordinary value or blocks again on the same
open file after consuming a prefix. -/
inductive SendEnd (k : KernelData) (t : Task) (entry : SyscallEntry) (it : SocketTransfer) (id : SocketId)
    (last : KernelData) : Outcome → Prop where
  | returned {v} : SendRows k last id → Errno.restartCode? v = none → SendEnd k t entry it id last (.returns v)
  | blocked {u} (next : SocketTransfer) : SendRows k u id → next.file = it.file →
    last = u.setTask pid1 {t with phase := .blocked entry (.socket (.vsock (.send next)))} →
    SendEnd k t entry it id last .blocked

theorem send_packets_walk {it id sock peer q t sp entry} (c : Context)
    (conn : Connected c it id sock peer q)
    (openWrite : sock.shutdown.write = false) (openPeer : q.peerReadShut = false) (port : peer.port ≠ -1)
    (flags : it.flags &&& Socket.Message.MSG_DONTWAIT = 0) (current : c.kernel.current = some pid1)
    (row : c.kernel.currentTask? = some t) (phase : t.phase = .syscall entry) (quiet : t.signalPending = false)
    (space : c.kernel.currentSpace? = some sp) (ranges : copyRanges c.kernel t .read it.buffers it.completed it.remaining)
    (activeGrowth : c.failedGrowths ≠ none) :
    match (Socket.Vsock.send it).run c with
    | .error why => ReadStop c.kernel c why
    | .ok (out,last) => SendEnd c.kernel t entry it id last.kernel out := by
  let num := (min it.remaining q.sendSpace + LinuxUser.Socket.vsockMaxPacket - 1) / LinuxUser.Socket.vsockMaxPacket
  let initial : SendAcc := (none,it,q.sendSpace)
  let loop := forIn [:num] initial (sendChunk id peer q)
  let finish (a : SendAcc) : SysM Outcome :=
    match a.1 with
    | some out => pure out
    | none => if a.2.1.remaining == 0 then pure (.returns (BitVec.ofNat 64 a.2.1.completed)) else waitForCredit a.2.1
  have action : (Socket.Vsock.send it).run c = (loop >>= finish).run c :=
    send_retry_loop conn openWrite openPeer port
  rw [action,StateT.run_bind]
  have init : SendProgress c.kernel t it initial := ⟨ranges,rfl,rfl,fun _ eq => by cases eq⟩
  have walk : WalkSend c.kernel id (SendProgress c.kernel t it) loop := by
    unfold loop
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact WalkSend.chunks peer q row space _ initial init
  have h := walk c ⟨rfl,⟨sock,peer,q,conn.socket,conn.connection⟩⟩ activeGrowth
  cases ran : loop.run c with
  | error why =>
    rw [ran] at h
    exact h
  | ok pair =>
    obtain ⟨⟨out,next,credit⟩,mid⟩ := pair
    rw [ran] at h
    obtain ⟨progress,rows,_,_⟩ := h
    dsimp only [Bind.bind,Except.bind,finish]
    cases out with
    | some o =>
      obtain ⟨v,rfl,ordinary⟩ := progress.stopped o rfl
      exact .returned rows ordinary
    | none =>
      by_cases done : next.remaining == 0
      · simp only [done,ite_true]
        exact .returned rows (transfer_count_ordinary progress.ranges.1)
      · have freshRow : mid.kernel.currentTask? = some t := by rw [rows.core]; exact row
        have selected : mid.kernel.current = some pid1 := by rw [rows.core]; exact current
        have fl : next.flags &&& Socket.Message.MSG_DONTWAIT = 0 := progress.flags ▸ flags
        let wait := Wait.socket (.vsock (.send next))
        have again : (waitForCredit next).run mid = .ok (.blocked,
            {mid with kernel := mid.kernel.setTask pid1 {t with phase := .blocked entry wait}}) := by
          simp [waitForCredit,wait,fl,quiet,freshRow,getCurrentTask,getSyscallEntry,block,modifyCurrentTask,selected,
            getCurrent,phase,modifyKernel,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,StateT.pure,pure,
            StateT.run,Except.bind,Except.pure]
          rfl
        simp only [done,Bool.false_eq_true,ite_false,again]
        exact .blocked next rows progress.file rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop
