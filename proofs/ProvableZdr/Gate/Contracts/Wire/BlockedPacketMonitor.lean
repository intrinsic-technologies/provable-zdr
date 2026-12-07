import ProvableZdr.Gate.Contracts.Wire.PacketAttempts
import ProvableZdr.Gate.Contracts.Wire.AttestEvents

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

/-- The byte observation either retains the attempts or updates the emitted
prefix of the active REP. In both cases its prior child window is intact. -/
theorem blocked_packet_monitor {h e c w pre issued old ch f next b j stop}
    (p : PendingSend installed h e c w pre issued old ch f next b j)
    (grew : (monAt installed h).sentBytes < stop) (bound : stop ≤ f.encode.size)
    (obs : let a := monAt installed h
      monAt installed (h ++ [e]) = {acceptBytes a (f.encode.extract a.sentBytes stop) with pos := a.pos+1}) :
    (monAt installed (h ++ [e])).valid = (monAt installed h).valid ∧
    (monAt installed (h ++ [e])).session = (monAt installed h).session ∧
    (monAt installed (h ++ [e])).sentBytes = stop ∧ PacketAttemptWindows (history h) (history (h ++ [e])) := by
  dsimp only at obs
  by_cases rep : f.kind = 0x82
  · obtain ⟨i,q,active,pos,prior⟩ := p.replyAttempt rep
    rw [accept_reply_update p.phase rep active pos prior grew bound] at obs
    refine ⟨by rw [obs],by rw [obs],by rw [obs],?_⟩
    intro n fresh index
    change (monAt installed (h ++ [e])).attempts[n]? = some fresh at index
    rw [obs] at index
    dsimp only at index
    by_cases eq : i = n
    · subst n
      simp only [Array.getElem?_modify,↓reduceIte,pos,Option.map_some,Option.some.injEq] at index
      subst fresh
      exact ⟨q,_,_,pos,rfl,rfl⟩
    · simp [Array.getElem?_modify,eq] at index
      exact ⟨fresh,fresh.emittedReply,fresh.finishAt,index,rfl,rfl⟩
  · rw [accept_public p.phase rep (Nat.le_of_lt grew) bound] at obs
    refine ⟨by rw [obs],by rw [obs],by rw [obs],?_⟩
    intro n q pos
    have before := congrArg Monitor.attempts obs
    exact ⟨q,q.emittedReply,q.finishAt,before ▸ pos,rfl,rfl⟩

end ProvableZdr.Gate.Contracts.Wire
