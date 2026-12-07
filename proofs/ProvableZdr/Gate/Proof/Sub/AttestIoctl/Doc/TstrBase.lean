import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TstrWalk
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TakeSteps

/-! # Snapshots for the tstr walks

`snap x` is what PID 1 sees of a state: `RIP`, the registers, the status flags and its bytes.
A walk predicate of the form `fun x => Q (snap x)` is kept by every edge that keeps PID 1's
view (`snap_of_view`). `AW m a v`: the word `v` at `a` in the byte map `m` (`AttestWord`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup X86 X86Proofs X86.UserProcess X86.Helpers

abbrev Snap := Take.Snap
abbrev snap := Take.snap
theorem snap_of_view {x y : KernelState} (v : SameProcessView x y) : snap y = snap x := Take.snap_of_view v

@[simp] theorem snap_rip (x : KernelState) : (snap x).rip = x.RIP := rfl
@[simp] theorem snap_reg (x : KernelState) (r : X86.Syntax.Reg) : (snap x).reg r = x.regValue r := rfl
@[simp] theorem snap_mem (x : KernelState) (z : Nat) : (snap x).mem z = Control.gateByte x z := rfl

/-- The word `v` at `a` in the byte map `m`. -/
def AW (m : Nat → Option UInt8) (a : Nat) (v : BitVec 64) : Prop :=
  ∀ j < 8, m (a + j) = some (storedByte v j)

theorem AW.mono {m m' : Nat → Option UInt8} {a : Nat} {v : BitVec 64}
    (same : ∀ z, a ≤ z → z < a + 8 → m' z = m z) (w : AW m a v) : AW m' a v :=
  fun j hj => (same _ (by omega) (by omega)).trans (w j hj)

/-- The edges before a walk's stop keep the call stack. -/
theorem front_keeps {Pst : KernelState → Prop} {stops : List (BitVec 64)} {front : List Edge}
    (pf : ∀ y ∈ front, Pst y.before ∧ ∀ k, y.decision = .run k → y.before.RIP ∉ stops)
    (keepPC : ∀ x, Pst x → x.RIP ∉ stops → gateKeepsFrames x.RIP.toNat = true) :
    ∀ y ∈ front, stackChange y = .keep := by
  intro y mem
  obtain ⟨py, ns⟩ := pf y mem
  by_cases ran : ∃ k, y.decision = .run k
  · obtain ⟨k, hk⟩ := ran
    exact stackChange_of_keepPC (keepPC _ py (ns k hk))
  · exact stackChange_of_nonrun (fun k eq => ran ⟨k, eq⟩)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Tstr
