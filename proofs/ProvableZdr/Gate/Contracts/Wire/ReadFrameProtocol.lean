import ProvableZdr.Gate.Contracts.Wire.Input
import ProvableZdr.Gate.Contracts.Attempt.Session

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Contracts.Attempt

set_option quotPrecheck false
local notation "Drain" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.drain
local notation "Advance" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance
local notation "Dispatch" => privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch

/-- One read ends at or before the requested header/body boundary. In the
complete case the frozen dispatcher sees exactly the declared payload. -/
inductive ReadParse (s : Session) (bs : ByteArray) (after : Session) : Prop where
  | buffer (short : (s.pending ++ bs).size < 8 ∨
        (s.pending ++ bs).size < 8 + Hpke.fromBE ((s.pending ++ bs).extract 4 8))
      (same : after = {s with pending := s.pending ++ bs}) : ReadParse s bs after
  | reject (header : 8 ≤ (s.pending ++ bs).size)
      (bad : (s.pending ++ bs).extract 0 3 ≠ "ZG1".toUTF8 ∨
        handlerAccepts (lengthHandler (s.pending ++ bs)[3]!) s.phase
          (Hpke.fromBE ((s.pending ++ bs).extract 4 8)) = false)
      (phase : after.phase = .truncating) (cleared : after.pending = .empty) : ReadParse s bs after
  | dispatch (header : 8 ≤ (s.pending ++ bs).size)
      (magic : (s.pending ++ bs).extract 0 3 = "ZG1".toUTF8)
      (valid : handlerAccepts (lengthHandler (s.pending ++ bs)[3]!) s.phase
        (Hpke.fromBE ((s.pending ++ bs).extract 4 8)) = true)
      (full : (s.pending ++ bs).size = 8 + Hpke.fromBE ((s.pending ++ bs).extract 4 8))
      (run : after = Dispatch {s with pending := .empty}
        ⟨(s.pending ++ bs)[3]!, (s.pending ++ bs).extract 8 (s.pending ++ bs).size⟩) : ReadParse s bs after

expose_eqn ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.dispatch as read_dispatch_eq

private theorem dispatch_empty {s : Session} (reading : Receiving s.phase) (f : Frame) :
    (Dispatch {s with pending := .empty} f).pending = .empty := by
  obtain ⟨life,phase,pending,actions⟩ := s
  cases reading <;> rw [read_dispatch_eq]
  all_goals repeat' first | rfl | split

theorem ReadParse.pending_after {s bs after} (parsed : ReadParse s bs after) (reading : Receiving s.phase)
    (leaves : ¬ Receiving after.phase) : after.pending.size < 8 := by
  cases parsed with
  | buffer _ same => subst after; exact (leaves reading).elim
  | reject _ _ _ empty => rw [empty]; decide
  | dispatch _ _ _ _ run => rw [run,dispatch_empty reading]; decide

private theorem drain_empty (fuel : Nat) (s : Session) (empty : s.pending = .empty) : Drain fuel s = s := by
  cases fuel <;> rw [drain_def]
  simp [empty]

theorem read_parse {s : Session} (reading : Receiving s.phase) (bs : ByteArray)
    (bound : (s.pending ++ bs).size ≤ 8 + Hpke.fromBE ((s.pending ++ bs).extract 4 8)) :
    ReadParse s bs (step s (.wire bs)) := by
  let data := s.pending ++ bs
  by_cases short : data.size < 8
  · exact .buffer (.inl short) (partial_header reading bs short)
  have header : 8 ≤ data.size := Nat.le_of_not_gt short
  by_cases magic : data.extract 0 3 = "ZG1".toUTF8
  · cases valid : handlerAccepts (lengthHandler data[3]!) s.phase (Hpke.fromBE (data.extract 4 8)) with
    | false =>
      obtain ⟨phase,clear⟩ := invalid_length reading bs header valid
      exact .reject header (.inr valid) phase clear
    | true =>
      by_cases more : data.size < 8 + Hpke.fromBE (data.extract 4 8)
      · exact .buffer (.inr more) (partial_body reading bs header magic valid more)
      have full : data.size = 8 + Hpke.fromBE (data.extract 4 8) := Nat.le_antisymm bound (Nat.le_of_not_gt more)
      apply ReadParse.dispatch header magic valid full
      have adv : Advance s (.wire bs) = {s with pending := data} := by
        obtain ⟨_,_,_,_⟩ := s
        cases reading <;> rfl
      have yes := valid
      rw [header_length] at yes
      have active : (privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.reading) s.phase = true := by
        obtain ⟨_,_,_,_⟩ := s
        cases reading <;> rfl
      have empty : data.extract data.size data.size = .empty := ByteArray.extract_eq_empty_iff.mpr (by simp)
      unfold step
      rw [adv,drain_def]
      simp only [active,Bool.not_true,Bool.false_or,short,decide_false,Bool.false_eq_true,ite_false,
        magic,bne_self_eq_false,yes,← full,Nat.lt_irrefl,
        empty,Id.run_pure]
      exact drain_empty _ _ (dispatch_empty reading _)
  · obtain ⟨phase,clear⟩ := invalid_magic reading bs header magic
    exact .reject header (.inl magic) phase clear

/-- Only the accepted REQ dispatch can start an attempt. Its index is the
one already present in the receiving READY phase. -/
theorem ReadParse.start_index {s bs after k i} (parsed : ReadParse s bs after)
    (receiving : Receiving s.phase) (started : after.phase = .starting k i) :
    s.phase = .ready k i := by
  cases parsed with
  | buffer _ eq =>
    rw [eq] at started
    change s.phase = .starting k i at started
    rw [started] at receiving
    cases receiving
  | reject _ _ phase _ => rw [phase] at started; contradiction
  | dispatch _ _ _ _ run =>
    rw [run,read_dispatch_eq] at started
    obtain ⟨ms,ph,pending,actions⟩ := s
    cases receiving <;> simp only at started ⊢
    all_goals repeat' first | contradiction | split at started
    all_goals cases started <;> first | rfl | assumption

end ProvableZdr.Gate.Contracts.Wire
