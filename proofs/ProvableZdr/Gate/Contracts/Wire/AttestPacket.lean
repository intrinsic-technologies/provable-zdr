import ProvableZdr.Gate.Contracts.Wire.Pending

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

/-- A first packet preserves the byte-prefix field of the endpoint at the
same successor cursor as its reservation and tail. -/
theorem first_packet_bytes_cursor {m h s w e c pre issued old ch f next ready i endPos}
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
      (rawAt m (h ++ [e])).toList <+: (planned m (h ++ [e]) v).flatMap (fun g => g.encode.toList) := by
  obtain ⟨v, tail, delta, plan, owner, curAfter⟩ := first_packet_reserves_cursor inv p sources initial positive limit out
  refine ⟨v, tail, delta, plan, owner, curAfter, ?_⟩
  have cur := p.cursor
  rw [if_pos initial] at cur
  have old := inv.endpoint.bytes
  have len := inv.endpoint.tail
  simp only [planned, cur.1, Option.toList_none, List.append_nil] at old
  simp only [TailSource, cur.1] at len
  have eq := old.eq_of_length (by rw [bytes_list]; simpa [encodedLength] using len)
  rw [out, initial, plan, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [bytes_list, ByteArray.toList_data_append, ← bytes_list, ← bytes_list, eq]
  simp only [planned, cur.1, Option.toList_none, List.append_nil, List.prefix_append_right_inj]
  rw [bytes_list, bytes_list]
  simpa [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop] using
    List.take_prefix endPos f.encode.data.toList

theorem first_packet_bytes {m h s w e c pre issued old ch f next ready i endPos}
    (inv : Invariant m h s w)
    (p : PendingSend m h e c w pre issued old ch f next ready i)
    (sources : SourcesExtend (rxAt m pre) (rxAt m (h ++ [e])))
    (initial : (monAt m h).sentBytes = 0) (positive : 0 < endPos)
    (limit : endPos ≤ f.encode.size)
    (out : rawAt m (h ++ [e]) = rawAt m h ++ f.encode.extract (monAt m h).sentBytes endPos) :
    ∃ v, TailSource m (h ++ [e]) v.tail ∧
      WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v ∧
      planned m (h ++ [e]) v = planned m h w ++ [f] ∧ (siteAt h e.before).output = some f.kind ∧
      (rawAt m (h ++ [e])).toList <+: (planned m (h ++ [e]) v).flatMap (fun g => g.encode.toList) := by
  obtain ⟨v,tail,delta,plan,owner,_,bytes⟩ := first_packet_bytes_cursor inv p sources initial positive limit out
  exact ⟨v,tail,delta,plan,owner,bytes⟩

end ProvableZdr.Gate.Contracts.Wire
