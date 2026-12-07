import ProvableZdr.Spec.Gate.Observation

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate

/-- Non-REP stream output advances the monitor by precisely the LinuxUser
packet size. The last packet may stop exactly on the frame boundary. -/
theorem accept_public {a : Monitor} {f next} (sending : a.session.phase = .sending f next)
    (kind : f.kind ≠ 0x82) {stop : Nat} (lo : a.sentBytes ≤ stop) (hi : stop ≤ f.encode.size) :
    acceptBytes a (f.encode.extract a.sentBytes stop) = {a with sentBytes := stop} := by
  have len : a.sentBytes + (f.encode.extract a.sentBytes stop).size = stop := by
    simp [ByteArray.size_extract]; omega
  simp [acceptBytes, sending, kind, hi, Nat.add_sub_of_le lo]

/-- A positive REP emission changes exactly the active attempt's emitted prefix. -/
theorem accept_reply_update {a : Monitor} {f next} (sending : a.session.phase = .sending f next)
    (kind : f.kind = 0x82) {i q} (active : a.active = some i) (atIndex : a.attempts[i]? = some q)
    (old : q.emittedReply = if a.sentBytes = 0 then none else some (f, f.encode.extract 0 a.sentBytes))
    {stop : Nat} (grew : a.sentBytes < stop) (hi : stop ≤ f.encode.size) :
    acceptBytes a (f.encode.extract a.sentBytes stop) =
      {a with sentBytes := stop, attempts := a.attempts.modify i (fun x => {x with emittedReply := some (f, f.encode.extract 0 stop)})} := by
  have len : a.sentBytes + (f.encode.extract a.sentBytes stop).size = stop := by
    simp [ByteArray.size_extract]; omega
  have nonempty : (f.encode.extract a.sentBytes stop).isEmpty = false := by
    change ((f.encode.extract a.sentBytes stop).size == 0) = false
    simp [ByteArray.size_extract]; omega
  have prefixLen : (f.encode.extract 0 a.sentBytes).size = a.sentBytes := by
    simp [ByteArray.size_extract]; omega
  have append := ByteArray.extract_eq_extract_append_extract (a := f.encode) a.sentBytes (Nat.zero_le _) (Nat.le_of_lt grew)
  have endpoints : a.sentBytes + (stop - a.sentBytes) = stop := by omega
  have equal : (f != f) = false := by
    change (!((f.kind == f.kind) && (f.body == f.body))) = false
    simp
  by_cases first : a.sentBytes = 0
  · simp [first] at old
    rw [first] at nonempty
    simp [acceptBytes, sending, active, atIndex, kind, old, nonempty, hi, first]
    rfl
  · simp [first] at old
    simp [acceptBytes, sending, active, atIndex, kind, old, nonempty, hi, prefixLen,
      endpoints, equal, ← append]
    rfl

/-- The attempt log stores the same cumulative prefix as the stream. The old
entry is absent for the first packet and present for each later packet. -/
theorem accept_reply {a : Monitor} {f next} (sending : a.session.phase = .sending f next)
    (kind : f.kind = 0x82) {i q} (active : a.active = some i) (atIndex : a.attempts[i]? = some q)
    (old : q.emittedReply = if a.sentBytes = 0 then none else some (f, f.encode.extract 0 a.sentBytes))
    {stop : Nat} (grew : a.sentBytes < stop) (hi : stop ≤ f.encode.size) :
    let after := acceptBytes a (f.encode.extract a.sentBytes stop)
    after.valid = a.valid ∧ after.sentBytes = stop ∧ after.active = some i ∧
      after.attempts[i]? = some {q with emittedReply := some (f, f.encode.extract 0 stop)} := by
  dsimp only
  rw [accept_reply_update sending kind active atIndex old grew hi]
  refine ⟨rfl,rfl,active,?_⟩
  simp [Array.getElem?_modify,atIndex]

end ProvableZdr.Gate.Contracts.Wire
