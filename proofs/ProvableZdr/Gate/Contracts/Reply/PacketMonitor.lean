import ProvableZdr.Gate.Contracts.Reply.SessionPackets
import ProvableZdr.Gate.Contracts.Reply.PacketSource
import ProvableZdr.Gate.Contracts.Wire.KillHistory

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser
open ProvableZdr.Gate.Contracts.Attempt (modifyAttempt_def)

/-- Packet acceptance updates the offset while the syscall is in flight. -/
private theorem accept_fields {a : Monitor} {f next} (send : a.session.phase = .sending f next) (bs : ByteArray) :
    (acceptBytes a bs).session = a.session ∧ (acceptBytes a bs).terminalKill = a.terminalKill ∧
      (acceptBytes a bs).sentBytes = a.sentBytes + bs.size := by
  unfold acceptBytes
  simp only [send,Id.run]
  repeat' split
  all_goals first | exact ⟨rfl,rfl,rfl⟩ | (rw [modifyAttempt_def]; split <;> exact ⟨rfl,rfl,rfl⟩)

private theorem fold_valid (chunks : List ByteArray) (a : Monitor)
    (valid : (chunks.foldl acceptBytes a).valid = true) : a.valid = true := by
  induction chunks generalizing a with
  | nil => exact valid
  | cons x xs ih => exact valid_before_accept (ih (acceptBytes a x) valid)

private theorem scan_packets {id : Nat} (chunks : List ByteArray) (closed : Bool) {a : Monitor} {f next}
    (phase : a.session.phase = .sending f next) (running : a.terminalKill = false) :
    scanStreams (some id) (some (3,5000)) (chunks.map (.stream id ·) ++ (if closed then [.close id] else [])) a =
      chunks.foldl acceptBytes a := by
  induction chunks generalizing a with
  | nil => cases closed <;> rfl
  | cons bs xs ih =>
    obtain ⟨same,alive,_⟩ := accept_fields phase bs
    simpa [scanStreams,running] using ih (by rw [same]; exact phase) (alive.trans running)

theorem packets_at_write {m h e c w pre issued old ch f next b j}
    (p : PendingSend m h e c w pre issued old ch f next b j) (call : e.call = some c)
    (running : (monAt m h).terminalKill = false) {chunks : List ByteArray} {closed : Bool}
    (ops : e.events.filterMap m.vsock.output = chunks.map (.stream ch.socket ·) ++ (if closed then [.close ch.socket] else [])) :
    packets m (monAt m h) e = chunks.foldl acceptBytes (monAt m h) := by
  obtain ⟨_,_,file,fd,sid,peer⟩ := p.fd
  change scanStreams ((e.call.bind e.callFile).bind m.vsock.socketId)
    ((e.call.bind e.callFile).bind (m.vsock.peer e.before)) _ _ = _
  simpa only [call,Option.bind_some,fd,sid,peer,ops] using
    (show scanStreams (some ch.socket) (some (3,5000)) (chunks.map (.stream ch.socket ·) ++
      (if closed then [.close ch.socket] else [])) (monAt m h) = _ from scan_packets chunks closed p.phase running)

private theorem gathered_slice {f next} (chunks : List ByteArray) (a : Monitor)
    (phase : a.session.phase = .sending f next) (room : a.sentBytes ≤ f.encode.size)
    (valid : (chunks.foldl acceptBytes a).valid = true) :
    let stop := (chunks.foldl acceptBytes a).sentBytes
    a.sentBytes ≤ stop ∧ stop ≤ f.encode.size ∧ joinPackets chunks = f.encode.extract a.sentBytes stop := by
  induction chunks generalizing a with
  | nil => exact ⟨Nat.le_refl _,room,by simp [joinPackets]⟩
  | cons bs xs ih =>
    have one := fold_valid xs (acceptBytes a bs) valid
    obtain ⟨fits,copy⟩ := accepted_slice phase one
    obtain ⟨same,_,count⟩ := accept_fields phase bs
    obtain ⟨ordered,limit,suffix⟩ := ih (acceptBytes a bs) (by rw [same]; exact phase) (by rw [count]; exact fits) valid
    let stop := (xs.foldl acceptBytes (acceptBytes a bs)).sentBytes
    have le : a.sentBytes ≤ (acceptBytes a bs).sentBytes := by rw [count]; omega
    refine ⟨Nat.le_trans le ordered,limit,?_⟩
    change bs ++ joinPackets xs = f.encode.extract a.sentBytes stop
    rw [←count] at copy
    exact (congr (congrArg ByteArray.append copy) suffix).trans
      (ByteArray.extract_eq_extract_append_extract _ le ordered).symm


private def RecordedAt (a : Monitor) (i : Nat) (f : Frame) : Prop :=
  a.active = some i ∧ ∃ q, a.attempts[i]? = some q ∧
    q.emittedReply = (if a.sentBytes = 0 then none else some (f,f.encode.extract 0 a.sentBytes))

private theorem record_chunks {i f next} (kind : f.kind = 0x82) (chunks : List ByteArray)
    (a : Monitor) (phase : a.session.phase = .sending f next) (prior : RecordedAt a i f)
    (valid : (chunks.foldl acceptBytes a).valid = true) : RecordedAt (chunks.foldl acceptBytes a) i f := by
  induction chunks generalizing a with
  | nil => exact prior
  | cons bs xs ih =>
    obtain ⟨active,q,atIndex,old⟩ := prior
    obtain ⟨same,_,count⟩ := accept_fields phase bs
    apply ih (acceptBytes a bs) (by rw [same]; exact phase) _ valid
    by_cases empty : bs.size = 0
    · obtain rfl := ByteArray.size_eq_zero_iff.mp empty
      have fields : (acceptBytes a .empty).active = a.active ∧ (acceptBytes a .empty).attempts = a.attempts := by
        simp [acceptBytes,phase,kind,Id.run,show ByteArray.empty.isEmpty = true from rfl]; exact ⟨rfl,rfl⟩
      exact ⟨fields.1.trans active,q,fields.2 ▸ atIndex,by simpa only [count,ByteArray.size_empty,Nat.add_zero] using old⟩
    · have one := fold_valid xs (acceptBytes a bs) valid
      obtain ⟨limit,copy⟩ := accepted_slice phase one
      have grew : a.sentBytes < a.sentBytes + bs.size := by omega
      have updated := Wire.accept_reply phase kind active atIndex old grew limit
      rw [←copy] at updated
      obtain ⟨_,sent,active',found⟩ := updated
      refine ⟨active',_,found,?_⟩
      simp only [sent,ite_eq_right (by omega : a.sentBytes + bs.size ≠ 0)]

/-- Even for a write observed as several socket operations, the port-5000
parser and the attempt observer advance over the same bytes. The first newly
parsed REP therefore already has its whole encoding in the attempt archive. -/
theorem complete_session_write {m h e c w pre issued old ch g next b j f}
    (inv : Invariant m h e.before w) (p : PendingSend m h e c w pre issued old ch g next b j)
    (call : e.call = some c) (actor : e.actor = some pid1) (write : c.nr = 1)
    (historyOk : (socketHistory m (history (h ++ [e]))).valid = true)
    (valid : (monAt m (h ++ [e])).valid = true)
    (absent : f ∉ framesAt m h) (present : f ∈ framesAt m (h ++ [e])) (kind : f.kind = 0x82) :
    ∃ i, FullRecord i f (monAt m (h ++ [e])).attempts := by
  obtain ⟨chunks,closed,ops,raw⟩ := session_write_bytes p inv call actor write historyOk
  have folded := packets_at_write p call (Wire.sending_no_terminal_kill m h p.phase) ops
  let a := monAt m h
  let last := chunks.foldl acceptBytes a
  have ok : last.valid = true := by
    change (chunks.foldl acceptBytes (monAt m h)).valid = true
    rw [←folded]
    exact valid_before_packets valid
  obtain ⟨ordered,bound,joined⟩ := gathered_slice chunks a p.phase (Nat.le_of_lt p.bounds) ok
  rw [joined] at raw
  have out := Wire.pending_output inv p ordered raw
  have fits := fun f (mem : f ∈ framesAt m h) => Wire.ledger_encodable inv.ledger f (List.mem_append_left _ mem)
  change f ∈ records (rawAt m (h ++ [e])) at present
  rw [out] at present
  by_cases «ends» : last.sentBytes = g.encode.size
  · change f ∈ records (Wire.stream _ ++ g.encode.extract 0 last.sentBytes) at present
    rw [«ends»,ByteArray.extract_zero_size,← Wire.stream_snoc,Wire.records_stream] at present
    · have eq : f = g := List.mem_singleton.mp ((List.mem_append.mp present).resolve_left absent)
      subst f
      obtain ⟨i,q,active,atIndex,oldBytes⟩ := p.replyAttempt kind
      obtain ⟨_,actual,found,bytes⟩ := record_chunks kind chunks a p.phase ⟨active,q,atIndex,oldBytes⟩ ok
      have positive : 0 < g.encode.size := Nat.lt_of_le_of_lt (Nat.zero_le _) p.bounds
      refine ⟨i,full_after_packets valid ?_⟩
      rw [folded]
      refine ⟨actual,found,?_⟩
      change actual.emittedReply = (if last.sentBytes = 0 then none else some (g,g.encode.extract 0 last.sentBytes)) at bytes
      simpa only [«ends»,ite_eq_right (Nat.ne_of_gt positive),ByteArray.extract_zero_size] using bytes
    · intro frame mem
      rcases List.mem_append.mp mem with earlier | final
      · exact fits frame earlier
      · cases List.mem_singleton.mp final
        exact p.prepared.fits
  · have short : last.sentBytes < g.encode.size := Nat.lt_of_le_of_ne bound «ends»
    rw [Wire.records_stream_partial _ _ fits p.prepared.fits short] at present
    exact (absent present).elim

end ProvableZdr.Gate.Contracts.Reply
