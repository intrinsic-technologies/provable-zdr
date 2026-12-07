import ProvableZdr.Gate.Contracts.Receive.LoadMonitor
import ProvableZdr.Gate.Contracts.Reply.ObserveShape
import ProvableZdr.Gate.Proof.Sub.MTruncate.Terminal

/-! # The monitor before a creating open

An accepted history ending in the LOAD family has stayed in that family.
Once it entered the creating phase it retained the same keys throughout
the remaining prefix. A truncating open cannot belong to such a history.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt (advance_def reading_def emit_def sendFrame_def pause_def step_eq_advance)

set_option quotPrecheck false
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance

private def Through (a b : Session) : Prop := Receive.Fam b.phase →
  Receive.Fam a.phase ∧ ∀ kw keys, a.phase = .creating kw keys → b.phase = .creating kw keys

private theorem chain {a b c : Session} (ab : Through a b) (bc : Through b c) : Through a c := by
  intro fam
  obtain ⟨mid,last⟩ := bc fam
  obtain ⟨first,next⟩ := ab mid
  exact ⟨first,fun k ks ph => last k ks (next k ks ph)⟩

private theorem through_step (s : Session) (i : Input) : Through s (step s i) := by
  intro last
  have fam := Receive.drain_fam _ (Advance s i) last
  refine ⟨Receive.advance_fam s i fam,?_⟩
  intro kw keys phase
  have next : (Advance s i).phase = .creating kw keys := by
    cases s with
    | mk lifetime old pending actions =>
      cases phase
      clear last
      cases i <;> try rfl
      all_goals try (rename_i ok; cases ok <;> first | rfl | contradiction | cases fam)
      all_goals cases fam
  rw [step_eq_advance _ _ (by rw [next,reading_def]), next]

private theorem through_inputs (s : Session) (ins : List Input) : Through s (ins.foldl step s) := by
  induction ins generalizing s with
  | nil => exact fun f => ⟨f,fun _ _ ph => ph⟩
  | cons i rest ih => exact chain (through_step s i) (ih _)

private theorem through_edge (pre : List Edge) (e : Edge) :
    Through (monAt installed pre).session (monAt installed (pre ++ [e])).session := by
  obtain ⟨ins,after,_⟩ := Contracts.Reply.observe_shape (monAt installed pre) e
  have fold : (monAt installed (pre ++ [e])).session = (observe installed (monAt installed pre) e).session := by
    simp [monAt,monitor,List.foldl_append]
  rw [fold,after]
  exact through_inputs _ _

/-- Each prefix of a history ending in the LOAD family also lies in that family.
A prefix at the creating open already has the final creating phase and keys. -/
theorem creating_prefix (pre suffix : List Edge) (fam : Receive.Fam (monAt installed (pre ++ suffix)).session.phase) :
    Receive.Fam (monAt installed pre).session.phase ∧ ∀ kw keys,
      (monAt installed pre).session.phase = .creating kw keys →
      (monAt installed (pre ++ suffix)).session.phase = .creating kw keys := by
  suffices thru : Through (monAt installed pre).session (monAt installed (pre ++ suffix)).session from thru fam
  clear fam
  induction suffix generalizing pre with
  | nil => simpa using (show Through (monAt installed pre).session (monAt installed pre).session from
      fun f => ⟨f,fun _ _ ph => ph⟩)
  | cons e tail ih => simpa using chain (through_edge pre e) (ih (pre ++ [e]))

private theorem terminal_outside_load {p : Phase} (term : Launch.isTerminalPhase p = true) (fam : Receive.Fam p) : False := by
  cases p <;> simp_all [Launch.isTerminalPhase, Receive.Fam]

/-- A successful truncating open cannot precede a LOAD-family source. -/
theorem no_truncate_in_load {h : List Edge} (valid : (monAt installed h).valid = true)
    (fam : Receive.Fam (monAt installed h).session.phase) {e} (mem : e ∈ h) {c n}
    (seen : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 2)
    (flags : c.args.arg2 = 0x80201) (returned : c.result = some n) : False := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  have family := (creating_prefix (pre ++ [e]) post (by simpa using fam)).1
  have accepted := Launch.monAt_valid_prefix installed (pre ++ [e]) post (by simpa using valid)
  have terminal := Sub.MTruncate.observe_truncate_terminal (m := installed) (a := monAt installed pre)
    seen pid nr flags returned (by simpa [monAt,monitor,List.foldl_append] using accepted)
  have family : Receive.Fam (observe installed (monAt installed pre) e).session.phase := by
    simpa [monAt,monitor,List.foldl_append] using family
  exact terminal_outside_load terminal family

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
