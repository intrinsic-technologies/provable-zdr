import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.R14Rows
import ProvableZdr.Gate.Proof.Sub.Kept.R14Steps

/-! # Row, stack and arithmetic facts for the request body length -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.Kept

/-! ## Premises -/

/-- The kernel writes and crypto outputs of every call PID 1 makes inside `gate_phase` (under
`record_phase`'s CALL at `0x400020`) miss `gate_phase`'s saved-`%r14` slot `[0x447fe0, 0x447fe8)`. -/
def PhaseSaveApart : Prop := ∀ p ∈ phaseR14Slot.live, CallMisses phaseR14Slot p

/-! ## Small facts -/

theorem rip_of_on {h : List Edge} {ctx : ThreadContext} {pc : Nat} {chain : List Nat}
    (on : onSpan h ctx ⟨pc, pc, chain⟩) : ctx.RIP.toNat = pc ∧ chain <+: callSites h := by
  obtain ⟨lo, hi, ch⟩ := on
  exact ⟨by dsimp only at lo hi; omega, ch⟩

theorem not_on_of_all {L : List Span} {pc : Nat}
    (ok : L.all (fun p => !(decide (p.lo ≤ pc) && decide (pc ≤ p.hi))) = true)
    {h : List Edge} {ctx : ThreadContext} (ip : ctx.RIP.toNat = pc) :
    ¬ ∃ p ∈ L, onSpan h ctx p := by
  rintro ⟨p, mem, lo, hi, _⟩
  have := List.all_eq_true.mp ok p mem
  rw [ip] at lo hi
  simp [lo, hi] at this

/-- The edge after an anchor edge starts where the anchor edge ends, or the history ends there. -/
theorem after_edge {h0 rest : List Edge} {e0 : Edge} {s : KernelState}
    (reach : Reached installed (h0 ++ e0 :: rest) s) :
    Engine.step P e0.before e0.decision = .next e0.after e0.events ∧
    ((rest = [] ∧ s = e0.after) ∨ ∃ x post, rest = x :: post ∧ x.before = e0.after) := by
  obtain ⟨st, path⟩ := last_segment reach
  refine ⟨st, ?_⟩
  cases rest with
  | nil => cases path; exact .inl ⟨rfl, rfl⟩
  | cons x post => cases path; exact .inr ⟨_, _, rfl, rfl⟩

/-- Right after an anchor edge whose target is selected and in the measured text, PID 1 is on the
row: by the stay clause when the history goes on, by the live position of the endpoint else. -/
theorem after_anchor_on {r : Row} {h : List Edge} {s : KernelState} {w : Cursor}
    {ctx : ThreadContext} (inv : Invariant installed h s w) (here : Here s ctx)
    (on : ∃ p ∈ r.live, onSpan h ctx p) {h0 rest : List Edge} {e0 : Edge}
    (hEq : h = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p)
    (selU : Control.selected e0.after) (reachedU : ReleasePC.reached e0.after.RIP.toNat = true) :
    ∃ g, ∃ p ∈ r.live ++ r.anchors, onSpan g (ThreadContext.capture e0.after) p := by
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  rcases (after_edge reach).2 with ⟨rfl, rfl⟩ | ⟨x, post, rfl, xb⟩
  · obtain ⟨p, mem, onp⟩ := on
    rw [here_selected selU here] at onp
    exact ⟨h, p, List.mem_append_left _ mem, onp⟩
  · have hx : Here x.before (ThreadContext.capture x.before) := here_capture (xb ▸ selU)
    obtain ⟨p, mem, onp⟩ := stay [] x post rfl _ hx (by rw [xb]; exact reachedU)
    rw [xb] at onp
    exact ⟨_, p, mem, onp⟩

/-- PID 1 selected at a PC with a one-point `rspRange` has exactly that `%rsp`. -/
theorem rsp_exact {h : List Edge} {s : KernelState} {pc v : Nat} (parts : Parts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = pc)
    (range : Sub.Pid1Stack.rspRange pc = some (v, v)) : (stackPtr s).toNat = v := by
  have ok := (parts.frames.2.1.visible _ (Control.activeContext sel.1 sel.2)).1 v v
    (by change Sub.Pid1Stack.rspRange s.RIP.toNat = _; rw [ip]; exact range)
  change v ≤ (stackPtr s).toNat ∧ (stackPtr s).toNat ≤ v at ok
  omega

theorem rsp_4011a3 : Sub.Pid1Stack.rspRange 0x4011a3 = some (0x447fe8, 0x447fe8) := by
  decide +kernel

theorem rsp_4057f0 : Sub.Pid1Stack.rspRange 0x4057f0 = some (0x447fe0, 0x447fe0) := by
  decide +kernel

theorem reached_401174 : ReleasePC.reached 0x401174 = true := by decide +kernel
theorem reached_400c16 : ReleasePC.reached 0x400c16 = true := by decide +kernel

theorem bound_off_401174 :
    (r14Bound.live ++ r14Bound.anchors).all
      (fun p => !(decide (p.lo ≤ 0x401174) && decide (0x401174 ≤ p.hi))) = true := by
  decide +kernel

theorem bound_off_400c16 :
    (r14Bound.live ++ r14Bound.anchors).all
      (fun p => !(decide (p.lo ≤ 0x400c16) && decide (0x400c16 ≤ p.hi))) = true := by
  decide +kernel

theorem setWidth_toNat_of_lt {x : BitVec 64} (lt : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt lt]

theorem on_bound_main {h : List Edge} {s : KernelState} {lo hi : Nat}
    (mem : (⟨lo, hi, []⟩ : Span) ∈ r14Bound.live) (ge : lo ≤ s.RIP.toNat) (le : s.RIP.toNat ≤ hi) :
    ∃ p ∈ r14Bound.live, onSpan h (ThreadContext.capture s) p :=
  ⟨_, mem, ge, le, List.nil_prefix⟩

end Sub.Kept
end ProvableZdr.Gate.Proof
