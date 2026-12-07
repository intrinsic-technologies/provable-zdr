import ProvableZdr.Gate.Contracts.Reply.Packet
import ProvableZdr.Gate.Contracts.Wire.WritePolicy
import ProvableZdr.Gate.Contracts.Wire.FrameNonblock
import ProvableZdr.Gate.Contracts.Wire.ClassifiedDecision
import ProvableZdr.Gate.Contracts.Wire.PublicWrite

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls Wire

/-- Keep the wrapper history from the shared send classifier. For a returning
REP error, the attempt closes even when the event list is empty. -/
theorem classified_outcome {h w e pre issued c ch f}
    (inv : Invariant installed h e.before w) (pc : issued.before.RIP.toNat ∈ ReleasePC.frameWrites)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (result : Wire.WriteOutcome h pre issued e c ch f) :
    (∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true) ∧
      Wire.PacketKernelUpdate e.before e.after ∧ Reply.WriteOutcome h e c ch f := by
  have returned {value events} (ret : Wire.WriteReturnHistory h pre issued e value events) :=
    (privconst% ProvableZdr.Gate.Contracts.Wire.PublicWrite ProvableZdr.Gate.Contracts.Wire.WriteReturnHistory.facts) ret inv pc step
  cases result with
  | wait empty cut issue kernel => exact ⟨issue,kernel,.wait empty cut⟩
  | error ret short =>
    obtain ⟨handler,kernel,machine,issue⟩ := returned ret
    exact ⟨issue,kernel,.failed handler short machine⟩
  | blocked events cut grew short copy issue kernel => exact ⟨issue,kernel,.prefixPacket events cut grew short copy⟩
  | returned ret count grew bound copy =>
    obtain ⟨handler,kernel,machine,issue⟩ := returned ret
    exact ⟨issue,kernel,.returned handler count grew bound copy machine⟩

/-- Consume the handler result for the same reserved frame at its owning site. -/
theorem post_of_write_outcome {h s w d u es c pre issued old ch f next b j site}
    (inv : Invariant installed h s w) (owner : siteAt h s = site)
    (p : PendingSend installed h ⟨s,d,u,es⟩ c w pre issued old ch f next b j)
    (step : Engine.step P s d = .next u es) (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 1) (outcome : Wire.WriteOutcome h pre issued ⟨s,d,u,es⟩ c ch f) :
    Wire.WirePost site h s w d := by
  obtain ⟨issue,kernel,handler⟩ := classified_outcome inv p.pc step outcome
  obtain ⟨v,effect,plan,silent⟩ := packet_effect inv p call pid nr issue step kernel handler
  unfold Wire.WirePost
  rw [step]
  exact ⟨v,effect,plan.imp_right (fun added => ⟨f,added,owner ▸ p.owner⟩),fun ns => (ns silent).elim⟩

/-- The shared reached-decision classifier suffices at either sealed send
site, including the final REP and an error before its first output byte. -/
theorem classified_send {h s w d site} (inv : Invariant installed h s w) (owner : siteAt h s = site)
    (writes : site.writes) (coverage : Wire.DecisionCoverage h s w d (Wire.SendCall h w)) : Wire.WirePost site h s w d := by
  have hist := Wire.nonempty_at_wire_site inv (by
    intro boot
    rw [←owner,boot] at writes
    simp [Site.writes] at writes)
  apply Wire.DecisionCoverage.post site inv coverage
  intro u es
  dsimp only
  intro step ⟨c,call,pid,nr,handler⟩
  obtain ⟨pre,issued,old,ch,f,next,b,j,p⟩ := (inv.endpoint.refined.wire hist).sending _ _ _ _ (by rwa [owner]) call pid nr
  obtain ⟨issue,kernel,result⟩ := classified_outcome inv p.pc step (handler pre issued old ch f next b j p)
  obtain ⟨v,effect,plan,silent⟩ := packet_effect inv p call pid nr issue step kernel result
  exact ⟨v,effect,plan.imp_right (fun added => ⟨f,added,owner ▸ p.owner⟩),silent⟩

/-- The raw nonblocking syscall computation supplies the shared handler
classification before the accepted reply is projected to its successor. -/
theorem nonblocking_classified_on_open {h s c w pre issued old ch f next b j answers u es}
    (inv : Invariant installed h s w)
    (p : PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j)
    (path : ReadyWritePath h pre issued)
    {caller : KernelData.PendingSyscall s.external pid1}
    (selected : s.external.pendingSyscall? pid1 = some caller) (number : Engine.syscallNumber caller.entry.context = 1) (args : Engine.syscallArguments caller.entry.context = c.args)
    {table desc file sock peer q} (tab : s.external.currentFileTable? = some table)
    (lookup : table.descriptors.get? (c.args.arg1.setWidth 32).toNat = some desc)
    (opened : s.external.openFiles.openFiles.get? desc.openFileId = some file) (target : file.target = .socket ch.socket)
    (writable : file.writable?.isSome = true) (nonblock : file.hasFlag Files.OpenFlags.O_NONBLOCK = true)
    (found : s.external.socket? ch.socket = some sock) (connected : sock.protocolState = .vsock (.connected peer q))
    (openWrite : sock.shutdown.write = false)
    (openPeer : q.peerReadShut = false) (port : (peer.port == -1) = false)
    (short : q.sendSpace < f.encode.size)
    (refresh : caller.task.rseqNotify = false)
    (answer : answers = if q.sendSpace = 0 then [] else readyAnswers)
    : Wire.WriteOutcome h pre issued ⟨s,.reply answers,u,es⟩ c ch f := by
  obtain ⟨bytes,copy,run⟩ := frame_nonblocking_write_on_open inv p number args tab lookup opened target writable nonblock
    found connected openWrite openPeer port short
  have initial : (monAt installed h).sentBytes = 0 := p.iterator
  by_cases zero : q.sendSpace = 0
  · simp only [ite_eq_left zero] at run answer
    exact .error (.reply (congrArg Decision.reply answer) path selected run rfl refresh)
      (Int.lt_of_lt_of_le (by decide : Errno.EAGAIN.result.toInt < 0) (Int.natCast_nonneg _))
  · simp only [ite_eq_right zero] at run answer
    have bound := public_frame_bound p.prepared.authorized.public
    have size := wire_size f
    have count : (BitVec.ofNat 64 q.sendSpace).toNat = q.sendSpace := Nat.mod_eq_of_lt (by omega)
    have word : (BitVec.ofNat 64 q.sendSpace).toInt = Int.ofNat q.sendSpace :=
      (BitVec.toInt_eq_toNat_of_lt (by rw [count]; omega)).trans (congrArg Int.ofNat count)
    exact .returned (.reply (congrArg Decision.reply answer) path selected run rfl refresh) word
      (by omega) (Nat.le_of_lt short) (initial ▸ copy)

end ProvableZdr.Gate.Contracts.Reply
