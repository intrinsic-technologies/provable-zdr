import ProvableZdr.Gate.Contracts.Wire.PacketEndpointFields
import ProvableZdr.Gate.Contracts.Wire.AttestParkedWire
import ProvableZdr.Gate.Proof.ReplyTransport

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

private def returnReg (s : KernelState) (tid : Tid) : Option (BitVec 64) := do
  let t ← s.external.task? tid
  match t.phase with
  | .user => return (Machine.ThreadContext.capture s).get .rax
  | .parked ctx => return ctx.get .rax
  | _ => none

private theorem packet_projection {e : Edge} {c} (call : e.call = some c) :
    e.actor = some c.tid ∧ c.result = (returnReg e.after c.tid).map BitVec.toInt := by
  cases d : e.decision <;> try simp [Edge.call,d] at call
  case reply answers =>
    cases cur : e.before.external.current with
    | none => simp [cur] at call
    | some tid =>
      cases pen : e.before.external.pendingSyscall? tid with
      | none => simp [cur,pen] at call
      | some p =>
        simp [cur,pen] at call
        subst c
        exact ⟨by simp [Edge.actor,d,cur],by
          simp [returnReg]
          congr 1⟩
  case resume tid answers =>
    cases ht : e.before.external.task? tid with
    | none => simp [ht] at call
    | some t =>
      cases ph : t.phase <;> simp [ht,ph] at call
      subst c
      exact ⟨by simp [Edge.actor,d],by
          simp [returnReg]
          congr 1⟩

theorem blocked_packet_call {e : Edge} {c task entry reason}
    (call : e.call = some c) (pid : c.tid = pid1)
    (found : e.after.external.task? pid1 = some task) (blocked : task.phase = .blocked entry reason) :
    e.actor = some pid1 ∧ c.result = none := by
  simpa [returnReg,pid,found,blocked] using packet_projection call

/-- The trace reads the returned count from the same live or parked context
as the kernel's completion proof. The recorded syscall also identifies the actor. -/
theorem packet_call_result {e : Edge} {c value} (call : e.call = some c) (pid : c.tid = pid1)
    (cut : ReturningCut e.after 0x400170 value) :
    e.actor = some pid1 ∧ c.result = some value.toInt := by
  have proj := packet_projection call
  rw [pid] at proj
  refine ⟨proj.1,proj.2.trans ?_⟩
  cases cut with
  | live sel _ ax =>
    obtain ⟨t,ht,user⟩ := (Option.any_eq_true _ _).mp sel.2
    have ph : t.phase = .user := by cases ph : t.phase <;> simp_all [Task.Phase.isUser]
    simp [returnReg,ht,ph]
    exact congrArg BitVec.toInt ax
  | parked _ ht ph _ ax => simp [returnReg,ht,ph,ax]

theorem send_record_memory_frame {s t : KernelState} {rx f next old}
    (mem : ∀ a n, memory t pid1 a n = memory s pid1 a n)
    (record : SendRecord s rx f next old) : SendRecord t rx f next old := by
  cases next <;> simp only [SendRecord,RecordMemory,keysAt,bytesAt,mem] at *
  all_goals assumption

/-- Recover both semantic return cuts from the concrete socket return and
PID 1's memory frame, for a full write, a short write, or a parked return. -/
theorem first_packet_return_refinement {h e c w pre issued old ch f next ready i stop bs value}
    (inv : Invariant installed h e.before w)
    (pending : PendingSend installed h e c w pre issued old ch f next ready i)
    (cut : ReturningCut e.after 0x400170 value)
    (call : e.call = some c) (write : c.nr = 1) (parent : c.tid = pid1) (actor : e.actor = some pid1)
    (packet : e.events = [.socketOutput ch.socket (.stream bs)])
    (result : c.result = some value.toInt) (count : value.toInt = Int.ofNat stop)
    (entry : ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true)
    (silent : installed.nsm.observe e = ([],[])) (live : (monAt installed h).terminalKill = false)
    (mem : ∀ a n, memory e.after pid1 a n = memory e.before pid1 a n) :
    SendPendingCut installed (h ++ [e]) ∧
    ∀ v : Cursor, (stop = f.encode.size → v.tail = none ∧ v.ready = ready ∧ v.next = i) →
      WireRefinement installed (h ++ [e]) e.after v := by
  obtain ⟨file,fd,sid,peer⟩ := pending.fd.2.2
  have target : file.target = .socket ch.socket := by
    cases ft : file.target <;> simp [installed,vsockAPI,ft] at sid
    rw [sid]
  have events : e.events.filterMap installed.vsock.output = [.stream ch.socket (octets bs)] := by rw [packet]; rfl
  have input := write_return_inputs (h := h) call write actor packet silent
  have phases : (monAt installed (h ++ [e])).session.phase = next ∨
      (monAt installed (h ++ [e])).session.phase = .truncating := by
    simpa only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil] using
      observed_send_outcome call parent write result fd target sid peer events silent live pending.phase
        (inv.endpoint.memory.sendPending.sending pending.phase)
  have present : h ≠ [] := by
    obtain ⟨rest,split,_⟩ := pending.origin
    rw [split]; simp
  have attest : ∀ key, siteAt (h ++ [e]) e.after ∈ [.attest,.document,.readFrame,.fail] →
      ((monAt installed (h ++ [e])).session.phase = .load key ∨
        ∃ g, (monAt installed (h ++ [e])).session.phase = .sending g (.load key)) →
      AttestedKey installed (h ++ [e]) e.after key := by
    rcases phases with continuation | truncated
    · exact send_return_attested (inv.endpoint.refined.wire present) pending (send_return_site cut)
        continuation input (fun key old => by simpa only [bytesAt,mem] using old)
    · intro key _ loaded
      rw [truncated] at loaded
      rcases loaded with bad | ⟨_,bad⟩ <;> contradiction
  constructor
  · intro _
    simpa only [monAt,monitor,history,List.foldl_append,List.foldl_cons,List.foldl_nil] using
      observed_return_pending call parent write result fd target sid peer events silent live pending.phase
        (inv.endpoint.memory.sendPending.sending pending.phase)
  · intro v cursor
    cases cut with
    | live selected pc ax =>
      have retPC : e.after.RIP.toNat = ReleasePC.writeRet := congrArg BitVec.toNat pc
      refine wire_at_write_return (e := e) (ret := value.toInt) (f := f) (next := next) selected retPC ?_ attest
      apply returned_send_at_write_ret pending entry call parent write result retPC (congrArg BitVec.toInt ax)
        fd target sid peer events silent live inv
      · exact fun full => cursor (Int.ofNat.inj (count.symm.trans full))
      · rw [input]
        exact send_record_memory_frame mem pending.record
    | parked away found parked _ _ => exact wire_at_parked_return away found parked attest

end ProvableZdr.Gate.Contracts.Wire
