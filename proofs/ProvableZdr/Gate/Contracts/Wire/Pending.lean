import ProvableZdr.Gate.Contracts.Wire.Frames
import ProvableZdr.Gate.Contracts.Wire.Accounting
import ProvableZdr.Gate.Contracts.Wire.Monitor

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

/-- Locate the exact prefix preceding the executed CALL, even across nested
calls, scheduling decisions and several blocked sends. -/
private theorem issued_stream {m h s w pre issued} (inv : Invariant m h s w)
    (origin : LastWireCall h pre issued m.vsock)
    (boundary : (rawAt m pre).size = encodedLength (framesAt m pre)) :
    rawAt m pre = stream (framesAt m pre) := by
  obtain ⟨rest, split, _⟩ := origin
  have pos : h[pre.length]? = some issued := by simp [split]
  obtain ⟨u, ep⟩ := inv.archive _ _ pos
  have take : h.take pre.length = pre := by simp [split]
  rw [take] at ep
  exact stream_of_boundary ep boundary

/-- Given the bytes from one event, concatenate them with the verified send
prefix extending from the issuing record boundary. -/
theorem pending_output {m h s w e c pre issued old ch f next ready i endPos}
    (inv : Invariant m h s w)
    (p : PendingSend m h e c w pre issued old ch f next ready i)
    (ordered : (monAt m h).sentBytes ≤ endPos)
    (out : rawAt m (h ++ [e]) = rawAt m h ++ f.encode.extract (monAt m h).sentBytes endPos) :
    rawAt m (h ++ [e]) = stream (framesAt m h) ++ f.encode.extract 0 endPos := by
  rw [out, p.prefixBytes, issued_stream inv p.origin p.oldBoundary, ← p.completeFrames, append_packet _ _ ordered]

private theorem rebase_reserve {a b x i f y j} (sources : SourcesExtend a b)
    (r : Reserve a x i f y j) : Reserve b x i f y j := by
  cases r with
  | fail => exact .fail _ _
  | doc doc => exact .doc (sources.doc _ doc)
  | ready keys sealed => exact .ready (sources.keys _ keys) sealed
  | reply keys sealed => exact .reply (sources.keys _ keys) sealed

/-- The cursor chosen on the first positive send reserves exactly the issuing
frame, both for a partial write and for a one-packet completion. -/
theorem first_packet_reserves_cases {m h s w e c pre issued old ch f next ready i endPos}
    (inv : Invariant m h s w)
    (p : PendingSend m h e c w pre issued old ch f next ready i)
    (sources : SourcesExtend (rxAt m pre) (rxAt m (h ++ [e])))
    (initial : (monAt m h).sentBytes = 0) (positive : 0 < endPos)
    (limit : endPos ≤ f.encode.size)
    (out : rawAt m (h ++ [e]) = rawAt m h ++ f.encode.extract (monAt m h).sentBytes endPos) :
    ∃ v, TailSource m (h ++ [e]) v.tail ∧
      WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v ∧
      planned m (h ++ [e]) v = planned m h w ++ [f] ∧ (siteAt h e.before).output = some f.kind ∧
      (endPos = f.encode.size → v.tail = none ∧ v.ready = ready ∧ v.next = i) ∧
      (endPos < f.encode.size → v.tail = some f ∧ v.ready = ready ∧ v.next = i ∧ framesAt m (h ++ [e]) = framesAt m h) := by
  have emitted := pending_output inv p (by omega) out
  have prior := fun g (hg : g ∈ framesAt m h) => ledger_encodable inv.ledger g (List.mem_append_left _ hg)
  have cur := p.cursor
  rw [if_pos initial] at cur
  obtain ⟨clear,rdy,idx⟩ := cur
  have authorized := rebase_reserve sources p.prepared.authorized
  rw [← rdy, ← idx] at authorized
  by_cases complete : endPos = f.encode.size
  · have valid : ∀ g ∈ framesAt m h ++ [f], g.body.size < 2^32 := by
      intro g hg
      rcases List.mem_append.mp hg with earlier | last
      · exact prior g earlier
      · obtain rfl := List.mem_singleton.mp last
        exact p.prepared.fits
    have raw : rawAt m (h ++ [e]) = stream (framesAt m h ++ [f]) := by
      simpa [complete, stream_snoc] using emitted
    have parse : framesAt m (h ++ [e]) = framesAt m h ++ [f] := by
      change records (rawAt m (h ++ [e])) = _
      rw [raw, records_stream _ valid]
    obtain ⟨tail,delta⟩ := reserve_complete clear valid raw authorized
    exact ⟨_,tail,delta,by simp [planned,parse,clear],p.owner,(fun _ => ⟨rfl,rfl,rfl⟩),fun lt => (Nat.ne_of_lt lt complete).elim⟩
  · have short : endPos < f.encode.size := by omega
    have parse : framesAt m (h ++ [e]) = framesAt m h := by
      change records (rawAt m (h ++ [e])) = _
      rw [emitted, records_stream_partial _ _ prior p.prepared.fits short]
    rw [← complete_stream inv.endpoint clear] at emitted
    obtain ⟨tail,delta⟩ := reserve_partial inv.endpoint clear p.phase prior p.prepared.fits positive short emitted authorized
    exact ⟨_,tail,delta,by simp [planned,parse,clear],p.owner,(fun full => (complete full).elim),fun _ => ⟨rfl,rfl,rfl,parse⟩⟩

theorem first_packet_reserves_cursor {m h s w e c pre issued old ch f next ready i endPos}
    (inv : Invariant m h s w)
    (p : PendingSend m h e c w pre issued old ch f next ready i)
    (sources : SourcesExtend (rxAt m pre) (rxAt m (h ++ [e])))
    (initial : (monAt m h).sentBytes = 0) (positive : 0 < endPos)
    (limit : endPos ≤ f.encode.size)
    (out : rawAt m (h ++ [e]) = rawAt m h ++ f.encode.extract (monAt m h).sentBytes endPos) :
    ∃ v, TailSource m (h ++ [e]) v.tail ∧
      WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v ∧
      planned m (h ++ [e]) v = planned m h w ++ [f] ∧ (siteAt h e.before).output = some f.kind ∧
      (endPos = f.encode.size → v.tail = none ∧ v.ready = ready ∧ v.next = i) := by
  obtain ⟨v,tail,delta,plan,owner,full,_⟩ := first_packet_reserves_cases inv p sources initial positive limit out
  exact ⟨v,tail,delta,plan,owner,full⟩

/-- The actual pending REP carries its attempt at byte zero and through each
credit resumption. The monitor records precisely the new cumulative prefix. -/
theorem pending_reply_monitor {m h e c w pre issued old ch f next b j stop}
    (p : PendingSend m h e c w pre issued old ch f next b j) (rep : f.kind = 0x82)
    (grew : (monAt m h).sentBytes < stop) (bound : stop ≤ f.encode.size) :
    ∃ i q, let a := monAt m h
      let updated := acceptBytes a (f.encode.extract a.sentBytes stop)
      a.active = some i ∧ a.attempts[i]? = some q ∧ updated.valid = a.valid ∧
        updated.sentBytes = stop ∧ updated.active = some i ∧
        updated.attempts[i]? = some {q with emittedReply := some (f, f.encode.extract 0 stop)} := by
  obtain ⟨i,q,active,index,prior⟩ := p.replyAttempt rep
  exact ⟨i,q,active,index,accept_reply p.phase rep active index prior grew bound⟩

end ProvableZdr.Gate.Contracts.Wire
