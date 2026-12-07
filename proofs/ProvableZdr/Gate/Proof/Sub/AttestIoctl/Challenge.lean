import ProvableZdr.Gate.Contracts.Reply.ReceivedPrefix

/-! # The challenge along a history extension

`challenge_extends`: a transcript's challenge is unchanged when frames are appended;
`challenge_of_prefix`: so is a history's along an extension (`received_prefix`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl
open Spec Spec.Gate LinuxUser

set_option quotPrecheck false
local notation "Next" => privconst% ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame

/-- Copy of the private `Contracts.Reply.next_append`. -/
private theorem next_append {phase tag fs f rest} (next : Next phase tag fs = some (f,rest)) (extra) :
    Next phase tag (fs ++ extra) = some (f,rest ++ extra) := by
  induction fs with
  | nil => rw [Contracts.Reply.nextFrame_def] at next; contradiction
  | cons g gs ih =>
    rw [Contracts.Reply.nextFrame_def] at next
    rw [List.cons_append,Contracts.Reply.nextFrame_def]
    dsimp only at next ⊢
    by_cases len : lengthOk phase g.kind g.body.size = true
    · by_cases kind : g.kind = tag
      · subst tag
        have equal : (g,gs) = (f,rest) := Option.some.inj (by simpa [len] using next)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
        simp [len]
      · have earlier : Next phase tag gs = some (f,rest) := by simpa [len,kind] using next
        simpa [len,kind] using ih earlier
    · simp [len] at next

theorem challenge_extends {a b : Received} (frames : a.frames <+: b.frames) {n}
    (got : challenge a = some n) : challenge b = some n := by
  obtain ⟨extra,eq⟩ := frames
  unfold challenge at got ⊢
  rw [← eq]
  cases found : Next .attest 1 a.frames with
  | none => simp [found] at got
  | some fr =>
    obtain ⟨f,rest⟩ := fr
    rw [next_append found extra]
    simpa [found] using got
/-- The challenge of a prefix's transcript is the challenge of the history's. -/
theorem challenge_of_prefix {pre post : List Edge} {n}
    (got : challenge (rxAt installed pre) = some n) : challenge (rxAt installed (pre ++ post)) = some n :=
  challenge_extends (Contracts.Reply.received_prefix installed pre post).1 got

end ProvableZdr.Gate.Proof.Sub.AttestIoctl
