import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentDocAuthorization
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameArrival

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUserProofs Pid1Entries.Reply

/-- Once the continuation record is known, the sending phase authorizes the frame.
READY reserves the initial nonce. A REP that exhausts the counter has a terminal
continuation, so its input key and index come from the preceding serving state. -/
theorem reserve_of_record {h s u w f next} (inv : Invariant installed h s w)
    (phase : (monAt installed h).session.phase = .sending f next)
    (record : SendRecord u (rxAt installed h) f next w)
    (beforeReady : f.kind = 0x85 → w.ready = false)
    (last : ∀ k i plain, sealRep k i plain = some f → next = .paused →
      HasKeys (rxAt installed h) k ∧ w.ready = true ∧ w.next = i) :
    ∃ b j, Reserve (rxAt installed h) w.ready w.next f b j := by
  have proven := prov_monAt h
  rw [phase] at proven
  rcases proven with ⟨rfl,_⟩ | ⟨tag,sk,rfl⟩ | ⟨k,sealedAt,rfl⟩ | ⟨k,i,plain,sealedAt,rfl⟩
  · exact ⟨_,_,.fail ..⟩
  · obtain ⟨_,_,_,_,ready,index⟩ := record
    rw [ready,index]
    exact ⟨_,_,.doc (isDoc_of_sending inv phase tag)⟩
  · have tag := sealReady_kind sealedAt
    have data : RecordMemory u (rxAt installed h) (.ready k 0) true 0 := by simpa [SendRecord,tag] using record
    have index := inv.index.next 0 (by rw [phase]; rfl)
    rcases index with index | ⟨g,nx,other,tag',_⟩
    · rw [beforeReady tag,index]
      exact ⟨_,_,.ready data.2.1 sealedAt⟩
    · rw [phase] at other
      cases other
      rw [tag] at tag'; contradiction
  · have tag := Contracts.Attempt.sealRep_kind sealedAt
    by_cases limit : i+1 == 2^64
    · simp only [limit,ite_true] at phase record last
      obtain ⟨keys,ready,index⟩ := last k i plain sealedAt True.intro
      rw [ready,index]
      exact ⟨_,_,.reply keys sealedAt⟩
    · simp only [limit] at phase record last
      have data : RecordMemory u (rxAt installed h) (.ready k w.next) true w.next ∧ i+1 = w.next+1 := by
        simpa [SendRecord,tag] using record
      have ready := inv.index.ready (.inr ⟨_,_,phase,True.intro,by rw [tag]; decide⟩)
      have index : w.next = i := Nat.add_right_cancel data.2.symm
      rw [ready,index]
      exact ⟨_,_,.reply data.1.2.1 sealedAt⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
