import ProvableZdr.Gate.Contracts.Reply.SessionStep

/-! Reading the authenticated inputs off a serving parse stage: LOAD keys,
the WEIGHTS fold with its exact suffix, and the request path. -/
namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate
open ProvableZdr.Gate.Proof (RequestPath)

set_option quotPrecheck false
local notation "Next" => privconst% ProvableZdr.Spec.Gate.Statements ProvableZdr.Spec.Gate.nextFrame

theorem loadKeys_of_loaded {g kw keys cs cs2 R} {rx : Received} (l : Loaded g kw keys cs cs2)
    (frames : rx.frames = cs ++ R)
    (key : ∀ sk, g = some sk → Spec.Gate.sk rx = some sk)
    (doc : ∃ raw d, rx.nsm.head? = some raw ∧ document raw = some d) :
    loadKeys rx = some (kw, keys, cs2 ++ R) := by
  obtain ⟨a, cs1, ld, sk, ghost, attest, load, opened⟩ := l
  obtain ⟨raw, d, head, decoded⟩ := doc
  unfold loadKeys
  simp only [Option.bind_eq_bind, frames]
  rw [attest R]
  simp only [Option.bind_some, key sk ghost, head, decoded, load sk R, opened]
  rfl

theorem weightsOf_of_loop {kw keys fs rest w} {rx : Received}
    (loaded : loadKeys rx = some (kw, keys, fs))
    (loop : chunkLoop kw keys chunkCount fs = some (rest, w)) :
    weightsOf rx = some (w, rest) := by
  unfold weightsOf
  rw [loaded]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  change (forIn (List.range' 0 chunkCount) (fs, ByteArray.empty) (chunkStep kw keys)).bind _ = _
  rw [forIn_loopFrom]
  change (chunkLoop kw keys chunkCount fs).bind _ = _
  rw [loop]
  rfl

/-- At a serving stage over the received records, the inputs are authenticated. -/
theorem inputs_of_serving {g keys i cs R} {rx : Received} (stage : Stage g (.serving keys i) cs)
    (frames : rx.frames = cs ++ R)
    (key : ∀ sk, g = some sk → Spec.Gate.sk rx = some sk)
    (doc : ∃ raw d, rx.nsm.head? = some raw ∧ document raw = some d) :
    ∃ kw rest weights reqs req, loadKeys rx = some (kw, keys, rest) ∧
      weightsOf rx = some (weights, reqs) ∧ RequestPath keys i 0 reqs req := by
  obtain ⟨kw, cs2, cs4, w, loaded, loop, ⟨req, path⟩, _⟩ := stage
  have l := loadKeys_of_loaded loaded frames key doc
  exact ⟨kw, cs2 ++ R, w, cs4 ++ R, req, l, weightsOf_of_loop l (loop R), path R⟩

end ProvableZdr.Gate.Contracts.Reply
