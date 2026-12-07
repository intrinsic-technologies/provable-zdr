import ProvableZdr.Gate.Proof.Sub.MTruncate.RbxRows
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoObjects

/-! # Crypto output bounds for the saved RBX word

The phase-local output object ends at the first byte of the saved word. The
session object and both caller buffers start above its last byte. Check this
against the same object table used to prove output placement at each CALL.
-/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser CallSetup
open Sub.Pid1Stack.ClaimsJCopy

private def objectMissesRbx (pc : Nat) : Bool := Id.run do
  let some obj := outputObject pc | return false
  let some start := objStart obj | return false
  return decide (start + obj.capacity ≤ 0x447fc8 ∨ 0x447fd0 ≤ start)

private theorem outputObjectsMissRbx :
    ReleasePC.cryptoCalls.all (fun row => objectMissesRbx row.1) = true := by
  decide +kernel

/-- At every measured crypto CALL, placement in its output object suffices
to preserve the saved RBX word, including its first byte. -/
theorem rbxCrypto_of_object {h : List Edge} {im e ret} (call : CryptoCall im e ret)
    (placement : OutputInObject h e.before e.after im) :
    ∀ a, phaseRbxSlot.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  have ok := List.all_eq_true.mp outputObjectsMissRbx _ call.call
  change objectMissesRbx e.before.RIP.toNat = true at ok
  cases objEq : outputObject e.before.RIP.toNat with
  | none => simp [objectMissesRbx, objEq] at ok
  | some obj =>
    cases startEq : objStart obj with
    | none => simp [objectMissesRbx, objEq, startEq] at ok
    | some start =>
      have apart : start + obj.capacity ≤ 0x447fc8 ∨ 0x447fd0 ≤ start := by
        simpa [objectMissesRbx, objEq, startEq] using ok
      obtain ⟨base, atBase, bounds⟩ := placement obj objEq
      have baseEq := objStart_at startEq atBase
      intro a saved output
      obtain ⟨p, mem, lo, hi⟩ := saved
      have pair : p = (0x447fc8, 0x447fd0) := List.mem_singleton.mp mem
      obtain rfl := pair
      obtain ⟨lower, upper⟩ := bounds a output
      change 0x447fc8 ≤ a at lo
      change a < 0x447fd0 at hi
      omega

/-- The dispatcher already supplies placement at the scalar CALL. A
placement supplier for the remaining sites suffices at the source edge. -/
theorem rbxCrypto_of_nonScalar {h w im e ret} (inv : Invariant installed h e.before w)
    (call : CryptoCall im e ret)
    (other : e.before.RIP ≠ 0x401547 → OutputInObject h e.before e.after im) :
    ∀ a, phaseRbxSlot.Q a → ¬ CryptoBridge.inRange (im.output e.after) a := by
  apply rbxCrypto_of_object (h := h) call
  by_cases scalar : e.before.RIP = 0x401547
  · obtain ⟨s, d, u, es⟩ := e
    obtain ⟨i, hd, _⟩ := call.run
    change d = .run i at hd
    subst d
    exact placement_401547 inv call scalar
  · exact other scalar

end ProvableZdr.Gate.Proof.Sub.MTruncate
