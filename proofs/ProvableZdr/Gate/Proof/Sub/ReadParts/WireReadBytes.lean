import ProvableZdr.Gate.Proof.CrossTask
import ProvableZdr.Gate.Proof.ReceiveChunks
import ProvableZdr.Gate.Contracts.Wire.ReadFrameControl

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Wire

theorem call_not_run {e : Edge} {c : Call} (call : e.call = some c) :
    ∀ i, e.decision ≠ .run i := by
  intro i run
  obtain ⟨b, d, a, es⟩ := e
  change d = .run i at run
  subst run
  simp [Edge.call] at call

theorem task_of_bytesAt {s : KernelState} {addr : Nat} {b : ByteArray} (old : bytesAt s addr b) :
    ∃ t, s.external.task? pid1 = some t := by
  cases ps : s.external.task? pid1 with
  | none => simp [bytesAt, memory, ps] at old
  | some t => exact ⟨t, rfl⟩

/-- Kept bytes stay readable once PID 1's address space is still present
(any readable PID-1 byte witnesses it). -/
theorem bytesAt_keep {s u : KernelState} {addr : Nat} {b : ByteArray} (old : bytesAt s addr b)
    (anchor : ∃ a, (Control.gateByte u a).isSome = true)
    (kept : ∀ j < b.size, Control.gateByte u (addr + j) = Control.gateByte s (addr + j)) :
    bytesAt u addr b := by
  obtain ⟨a, readable⟩ := anchor
  cases pu : u.external.task? pid1 with
  | none => simp [Control.gateByte, pu] at readable
  | some tu =>
    cases vu : u.external.space? tu.space with
    | none => simp [Control.gateByte, pu, vu] at readable
    | some spu =>
      cases ps : s.external.task? pid1 with
      | none => simp [bytesAt, memory, ps] at old
      | some ts =>
        cases vs : s.external.space? ts.space with
        | none => simp [bytesAt, memory, ps, vs] at old
        | some sps =>
          apply Receive.bytesAt_of_observed_bytes pu vu
          intro i
          have small : i.val < b.size := by
            have bound := i.isLt
            simp only [Array.length_toList] at bound
            exact bound
          rw [kept i.val small]
          exact Receive.observed_bytes_of_bytesAt ps vs old i

theorem lengthOk_bound {p : Phase} {t : UInt8} {n : Nat} (ok : lengthOk p t n = true) : n ≤ 1048592 := by
  have cs (j : Nat) : chunkSize j ≤ 1048576 := by unfold chunkSize; split <;> decide
  unfold lengthOk at ok
  split at ok
  all_goals (try split at ok)
  all_goals (try simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at ok)
  all_goals first
    | omega
    | (subst ok; decide)
    | (have := cs ‹Nat›; omega)
    | (rcases ok with ok | ok <;> (have := cs 0; have := cs (chunkCount - 1); omega))
    | (cases ok)

/-- Where the read buffer lies: the header buffer on the `gate_main` frame, the body buffer
at `0x4510c0`, both inside PID 1's BSS and clear of the scalar slot. -/
structure ReadRegion (p : ReadPart) (base : Nat) : Prop where
  low : 0x408000 < base
  bss : ∀ i < p.capacity, Pid1BssAddress (base + i)
  scalar : base + p.capacity ≤ 0x451040 ∨ 0x451060 ≤ base

theorem read_region {h s pre issued p base copied}
    (baseEq : base = (match p with | .header => (issued.before.regValue .rsp).toNat + 8 | .body .. => 0x4510c0))
    (origin : LastWireCall h pre issued installed.vsock) (pc : issued.before.RIP.toNat = p.pc)
    (cur : ReadCursor installed h s p base copied)
    (headerRsp : ∀ {pre post : List Edge} {issued : Edge}, h = pre ++ issued :: post →
      Control.selected issued.before → issued.before.RIP.toNat = 0x400b79 →
      (issued.before.regValue .rsp).toNat = 0x44bfa0) :
    ReadRegion p base := by
  cases p with
  | header =>
    obtain ⟨rest, split, user, _⟩ := origin
    have rsp := headerRsp split user pc
    simp only at baseEq
    rw [rsp] at baseEq
    subst baseEq
    refine ⟨by decide, fun i hi => ?_, Or.inl (by decide)⟩
    change i < 8 at hi
    exact ⟨by omega, by omega⟩
  | body t n =>
    simp only at baseEq
    subst baseEq
    have bound := lengthOk_bound (cur.header t n rfl).1
    refine ⟨by decide, fun i hi => ?_, Or.inr (by decide)⟩
    change i < n at hi
    exact ⟨by omega, by omega⟩

end ProvableZdr.Gate.Proof.ReadParts
