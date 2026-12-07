import ProvableZdr.Gate.Proof.Machine.Extra.SendPackets
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.RetryHandler

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Contracts.Wire

set_option quotPrecheck false
local notation "Progress" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.SendPackets ProvableZdr.Gate.Proof.Extra.KernelStop.SendProgress
local notation "Walk" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.SendPackets ProvableZdr.Gate.Proof.Extra.KernelStop.WalkSend

/-- Classify every initial connected send packet, including a short queue
followed by a nonblocking return, an interrupt, or a blocked caller. -/
theorem initialSendPackets {it id sock peer q t tid sp entry} (c : Context)
    (conn : Connected c it id sock peer q)
    (openWrite : sock.shutdown.write = false) (openPeer : q.peerReadShut = false)
    (port : peer.port ≠ -1)
    (on : c.kernel.current = some tid) (row : c.kernel.currentTask? = some t)
    (phase : t.phase = .syscall entry) (space : c.kernel.currentSpace? = some sp)
    (ranges : copyRanges c.kernel t .read it.buffers it.completed it.remaining)
    (clean : VM.NoKvm c.kernel) (active : c.failedGrowths ≠ none) :
    AttemptResult c ((Socket.Vsock.send it).run c) := by
  let num := (min it.remaining q.sendSpace + LinuxUser.Socket.vsockMaxPacket - 1) / LinuxUser.Socket.vsockMaxPacket
  let initial : SendAcc := (none,it,q.sendSpace)
  let loop := forIn [:num] initial (sendChunk id peer q)
  let finish (a : SendAcc) : SysM Outcome :=
    match a.1 with
    | some out => pure out
    | none => if a.2.1.remaining == 0 then pure (.returns (BitVec.ofNat 64 a.2.1.completed)) else waitForCredit a.2.1
  have eq : (Socket.Vsock.send it).run c = (loop >>= finish).run c := send_retry_loop conn openWrite openPeer port
  rw [eq,StateT.run_bind]
  have init : Progress c.kernel t it initial :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SendPackets ProvableZdr.Gate.Proof.Extra.KernelStop.SendProgress.mk) ranges rfl rfl (fun _ eq => by cases eq)
  have walk : Walk c.kernel id (Progress c.kernel t it) loop := by
    unfold loop
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SendPackets
      ProvableZdr.Gate.Proof.Extra.KernelStop.WalkSend.chunks) peer q row space _ initial init
  have h := walk c ⟨rfl,⟨sock,peer,q,conn.socket,conn.connection⟩⟩ active
  cases ran : loop.run c with
  | error why => rw [ran] at h; exact h
  | ok pair =>
    obtain ⟨⟨out,next,credit⟩,mid⟩ := pair
    rw [ran] at h
    obtain ⟨progress,rows,_,_⟩ := h
    have atMid : mid.kernel.currentTask? = some t := by rw [rows.core]; exact row
    have selected : mid.kernel.current = some tid := by rw [rows.core]; exact on
    have vm : VM.NoKvm mid.kernel := by rw [rows.core]; exact ⟨clean.files,clean.vms⟩
    dsimp only [Bind.bind,Except.bind,finish]
    cases out with
    | some o =>
      obtain ⟨v,rfl,_⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SendPackets ProvableZdr.Gate.Proof.Extra.KernelStop.SendProgress.stopped) progress o rfl
      exact ⟨t,atMid,vm⟩
    | none =>
      by_cases done : next.remaining == 0
      · simp only [done,ite_true]; exact ⟨t,atMid,vm⟩
      simp only [done,Bool.false_eq_true,ite_false]
      unfold waitForCredit
      split
      · exact ⟨t,atMid,vm⟩
      have getTask : getCurrentTask.run mid = .ok (t,mid) := by simp [getCurrentTask,StateT.run_bind,atMid]; rfl
      rw [StateT.run_bind,getTask,ok_bind]
      dsimp only
      split
      · exact ⟨t,atMid,vm⟩
      have sleep (wait : Wait) : (block wait).run mid = .ok (.blocked,
          {mid with kernel := mid.kernel.setTask tid {t with phase := .blocked entry wait}}) := by
        simp [block,getCurrentTask,getSyscallEntry,getCurrent,modifyCurrentTask,modifyKernel,
          selected,atMid,phase,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,StateT.pure,pure,StateT.run,Except.bind,Except.pure]
        rfl
      rw [sleep]
      trivial

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
