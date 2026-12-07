import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.Walk
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SrcRead.ReadEdgeSrc

/-! # The walk and the LOAD entry key from the source facts, closed

`walk_of_src` and `loadEntryKey_src` with the read edge `readEdgeAt_of_src`
(`SrcRead/ReadEdgeSrc.lean`). Nothing here reads the global history induction.

* `walk_src`: the read-section walk at a state with source facts.
* `loadEntryKey_of_src`: the conclusion of `Receive.LoadEntry` at a selected `0x400fb8` with
  source facts. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup
open Contracts.Wire Contracts.Reply

/-- The read-section walk at a state with source facts. -/
theorem walk_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : Walk h s :=
  walk_of_src @readEdgeAt_of_src inv src

/-- **The LOAD entry's key facts** (`Receive.LoadEntry`) at a selected `0x400fb8` with source
facts. -/
theorem loadEntryKey_of_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400fb8) :
    ∃ key body, key.size = 32 ∧ body.size = 97 ∧ bytesAt s 0x451040 key ∧ bytesAt s 0x4510c0 body ∧
      (monAt installed h).session.phase =
        (match openLoad key body with
         | some (kw, keys) => .creating kw keys
         | none => .sending fail .paused) ∧
      (∀ k, Receive.HistKey installed h k → sk (rxAt installed h) = some k) ∧
      (∃ raw d, (rxAt installed h).nsm.head? = some raw ∧ document raw = some d) ∧
      w.ready = false ∧ w.next = 0 ∧ sk (rxAt installed h) = some key :=
  loadEntryKey_src @readEdgeAt_of_src inv src sel pc

end ProvableZdr.Gate.Proof.Pid1Entries
