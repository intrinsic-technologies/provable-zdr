import ProvableZdr.Gate.CryptoBridge.Body.Hkdf
import Hkdf.Proofs.Common.SHA256.Compression.Execution

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open ProvableZdr.Gate.CryptoBridge
open Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

def memoryComponents (e : X86Proofs.Effect) := (e.writes.map Write.component).filter Component.isMem

def RowLink (ins : CheckedInstruction) : Prop :=
  (∀ r m, ins.access r m → m.RIP = ins.address) ∧
  ∃ row, HkdfBody.table.lookup ins.address.toNat = some row ∧
    ∀ (r : RamState) (k : KernelState) (i : StepInputs),
      memoryComponents (row.effect (attemptState k i.bits)) = memoryComponents (ins.effect {r with GPR := k.GPR}) ∧
      memoryComponents (row.ramEffect r) = memoryComponents (ins.effect r)

theorem checkCons {α : Type} {P : α → Prop} {a : α} {as : List α}
    (h : P a) (t : ∀ x ∈ as, P x) : ∀ x ∈ a::as, P x := by
  intro x mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact h
  · exact t x m

macro "check_compression_head" : tactic => `(tactic| (
  constructor
  · intro r m h
    first | exact h | exact h.1
  · refine ⟨_, rfl, ?_⟩
    intro r k i
    exact ⟨rfl, rfl⟩))


/-- Reduce the concrete instruction and the lookup only when checking its own row. -/
macro "check_compression_part" : tactic => `(tactic| (
  repeat' (apply checkCons; case h => check_compression_head)
  simp))

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
