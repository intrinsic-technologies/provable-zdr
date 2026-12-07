import ProvableZdr.Gate.Contracts.Wire.AttestPacket

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof

/-- Reserve a new frame once. A partial resume keeps its cursor and a full
resume retires the existing tail. All cases use the same parsed byte prefix. -/
theorem positive_packet_cursor {m h s w e c pre issued old ch f next ready i stop}
    (inv : Invariant m h s w) (p : PendingSend m h e c w pre issued old ch f next ready i)
    (sources : SourcesExtend (rxAt m pre) (rxAt m (h ++ [e])))
    (grew : (monAt m h).sentBytes < stop) (limit : stop ≤ f.encode.size)
    (out : rawAt m (h ++ [e]) = rawAt m h ++ f.encode.extract (monAt m h).sentBytes stop) :
    ∃ v, TailSource m (h ++ [e]) v.tail ∧
      WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v ∧
      planned m (h ++ [e]) v = planned m h w ++ (if (monAt m h).sentBytes = 0 then [f] else []) ∧
      (stop = f.encode.size → v.tail = none ∧ v.ready = ready ∧ v.next = i) ∧
      (stop < f.encode.size → v.tail = some f ∧ v.ready = ready ∧ v.next = i ∧ framesAt m (h ++ [e]) = framesAt m h) ∧
      (rawAt m (h ++ [e])).toList <+: (planned m (h ++ [e]) v).flatMap (fun g => g.encode.toList) := by
  have emitted := pending_output inv p (Nat.le_of_lt grew) out
  have positive : 0 < stop := by omega
  by_cases initial : (monAt m h).sentBytes = 0
  · obtain ⟨v,tail,delta,plan,_,full,unfinished⟩ := first_packet_reserves_cases inv p sources initial positive limit out
    obtain ⟨u,_,_,other,_,bytes⟩ := first_packet_bytes inv p sources initial positive limit out
    rw [other,← plan] at bytes
    exact ⟨v,tail,delta,by simpa [initial] using plan,full,unfinished,bytes⟩
  · have cur := p.cursor
    rw [if_neg initial] at cur
    obtain ⟨held,rdy,idx⟩ := cur
    have prior : ∀ g ∈ framesAt m h, g.body.size < 2^32 :=
      fun g hg => ledger_encodable inv.ledger g (List.mem_append_left _ hg)
    have bytes : (rawAt m (h ++ [e])).toList <+: (planned m h w).flatMap (fun g => g.encode.toList) := by
      rw [emitted,planned,held]
      simp only [Option.toList_some,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rw [bytes_list,ByteArray.toList_data_append,← bytes_list,stream_list,← bytes_list,List.prefix_append_right_inj]
      rw [bytes_list,bytes_list]
      simpa [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop] using List.take_prefix stop f.encode.data.toList
    simp only [initial,ite_false,List.append_nil]
    by_cases full : stop = f.encode.size
    · have valid : ∀ g ∈ framesAt m h ++ [f], g.body.size < 2^32 := by
        intro g member
        rcases List.mem_append.mp member with old | last
        · exact prior g old
        · obtain rfl := List.mem_singleton.mp last
          exact p.prepared.fits
      have raw : rawAt m (h ++ [e]) = stream (framesAt m h ++ [f]) := by simpa [full,stream_snoc] using emitted
      have parsed : framesAt m (h ++ [e]) = framesAt m h ++ [f] := by
        change records (rawAt m (h ++ [e])) = _
        rw [raw,records_stream _ valid]
      obtain ⟨tail,delta⟩ := finish_reserved held valid raw
      have plan : planned m (h ++ [e]) {w with tail := none} = planned m h w := by simp [planned,parsed,held]
      exact ⟨_,tail,delta,plan,fun _ => ⟨rfl,rdy,idx⟩,fun lt => (Nat.ne_of_lt lt full).elim,plan ▸ bytes⟩
    · have short : stop < f.encode.size := by omega
      have parsed : framesAt m (h ++ [e]) = framesAt m h := by
        change records (rawAt m (h ++ [e])) = _
        rw [emitted,records_stream_partial _ _ prior p.prepared.fits short]
      have tail := inv.endpoint.tail
      rw [held] at tail
      obtain ⟨newTail,delta⟩ := extend_partial tail held prior p.prepared.fits short positive emitted
      have plan : planned m (h ++ [e]) w = planned m h w := by simp only [planned,parsed]
      exact ⟨_,newTail,delta,plan,fun eq => (full eq).elim,fun _ => ⟨held,rdy,idx,parsed⟩,plan ▸ bytes⟩

end ProvableZdr.Gate.Contracts.Wire
