import ProvableZdr.Gate.Contracts.Receive.LoadPremises

/-! `LoadOutcome` from LOAD's entry and LOAD's crypto chain.

At LOAD's entry (0x400fb8, gate_main's LOAD arm) the gate holds the session key at 0x451040 and
the 97-byte LOAD body in the body buffer 0x4510c0, and the monitor has already dispatched that
frame under that key (`LoadEntry`). The gate reaches the creating open's CALL (0x400fdc) only when
its own `openLoad` succeeds, with the derived keys and model key stored (`LoadCrypto`), and no
edge in between changes the monitor's session or the received inputs. The monitor is then in
`.creating kw keys`, and `loadKeys_of_creating` gives the spec's `loadKeys`.

Named premises:
* `LoadEntry` (readFrame site, with `AttestedKey`);
* `LoadCrypto` (the twelve certified calls of `openLoad_chain` and their stores). -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude

private theorem bytes_unique {s : KernelState} {a : Nat} {x y : ByteArray}
    (hx : bytesAt s a x) (hy : bytesAt s a y) (size : x.size = y.size) : x = y := by
  unfold bytesAt at hx hy
  rw [size] at hx
  exact Option.some.inj (hx.symm.trans hy)

/-- A position in `pre ++ x :: mid` is inside `pre`, or at an extension of `pre` into `x :: mid`. -/
private theorem split_prefix {α : Type} {pre mid pre' post : List α} {x e : α}
    (split : pre ++ x :: mid = pre' ++ e :: post) :
    (∃ rest, pre = pre' ++ e :: rest) ∨ ∃ j, pre' = pre ++ (x :: mid).take j := by
  rcases List.append_eq_append_iff.mp split with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · right
    refine ⟨a'.length, ?_⟩
    rw [h1, h2, List.take_left]
  · cases c' with
    | nil =>
      right
      exact ⟨0, by simpa using h1.symm⟩
    | cons c0 cs =>
      left
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      exact ⟨cs, h1⟩

/-- The edge that entered the creating open lies before LOAD's entry: from there on the session
no longer changes, and no LOAD-key phase is `.creating`. -/
private theorem histKey_before {pre : List Edge} {x : Edge} {mid : List Edge} {k : ByteArray}
    (same : ∀ j, (monAt installed (pre ++ (x :: mid).take j)).session = (monAt installed pre).session)
    (creating : ∃ kw keys, (monAt installed pre).session.phase = .creating kw keys)
    (hk : HistKey installed (pre ++ x :: mid) k) : HistKey installed pre k := by
  obtain ⟨pre', e', post', split, lp, cr⟩ := hk
  rcases split_prefix split with ⟨rest, eq⟩ | ⟨j, eq⟩
  · exact ⟨pre', e', rest, eq, lp, cr⟩
  · subst eq
    change LoadPhase k (monAt installed (pre ++ (x :: mid).take j)).session.phase at lp
    rw [same j] at lp
    obtain ⟨kw, keys, ph⟩ := creating
    rw [ph] at lp
    exact lp.elim

theorem load_outcome (entry : LoadEntry) (crypto : LoadCrypto) : LoadOutcome := by
  intro h s w inv active pc
  obtain ⟨pre, x, mid, key, body, cursor, split, invX, activeX, entryPC, keySize, bodySize, keyAt,
    bodyAt, same, inputs, cursorSame, kw, keys, opened, kwSize, stored, kwAt⟩ := crypto inv active pc
  obtain ⟨key', body', keySize', bodySize', keyAt', bodyAt', phase, secret, doc, ready, next, _⟩ :=
    entry invX activeX entryPC
  have k1 : key' = key := bytes_unique keyAt' keyAt (by rw [keySize, keySize'])
  have b1 : body' = body := bytes_unique bodyAt' bodyAt (by rw [bodySize, bodySize'])
  subst k1 b1
  simp only [opened] at phase
  have phaseH : (monAt installed h).session.phase = .creating kw keys := by
    have all := same (mid.length + 1)
    rw [List.take_of_length_le (by simp)] at all
    rw [split, all]
    exact phase
  have secretH : ∀ k, HistKey installed h k → sk (received installed ⟨h, none⟩) = some k := by
    intro k hk
    rw [split] at hk
    have old := secret k (histKey_before same ⟨kw, keys, phase⟩ hk)
    change sk (rxAt installed h) = some k
    rw [inputs]
    exact old
  have docH : ∃ raw d, (received installed ⟨h, none⟩).nsm.head? = some raw ∧ document raw = some d := by
    change ∃ raw d, (rxAt installed h).nsm.head? = some raw ∧ document raw = some d
    rw [inputs]
    exact doc
  exact ⟨kw, keys, phaseH, kwSize, stored, kwAt,
    loadKeys_of_creating (m := installed) (es := h) phaseH secretH docH, cursorSame ⟨ready, next⟩⟩

end ProvableZdr.Gate.Proof.Receive
