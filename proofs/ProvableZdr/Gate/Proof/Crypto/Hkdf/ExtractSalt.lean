import ProvableZdr.Gate.Proof.Crypto.Hkdf.Entry
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites
import ProvableZdr.Gate.Proof.Crypto.KeyImage

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.ExtractCaller
open Hkdf.Proofs.Common.ExtractCaller.Prepare Spec.Gate
attribute [local instance] bodyBindings

private theorem saltRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites?
    (middleRows 0x20001445 296) := by
  check_block_rows middleRows

/-- After the four argument spills the extract wrapper clears 32 salt bytes
and selects the salt pointer and length. This trace begins at raw tick eleven. -/
theorem extractSaltSites {initial args e ret} (v : EntryView e.after initial)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args) :
    ∃ s t, Advances (returnBoundary initial) 11 initial s ∧
      Advances (returnBoundary initial) 9 s t ∧ (middleEffect 0x20001445 296 s).Holds s t ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict (middleRows 0x20001445 296) HkdfBody.table.guardedRamWrites?) (returnBoundary initial) s 9
        (fun a => Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
          (stackPtr e.after).toNat (stackPtr e.after).toNat a.toNat) := by
  obtain ⟨_, pre⟩ := valid
  let ctx : Hkdf.Proofs.Standard.Context initial _ _ := ⟨machine.1, machine.2, pre⟩
  obtain ⟨allocated, prefixRun, _, running, ip, sp, _, _⟩ := standard_prologue ctx
  have outside := (Hkdf.Proofs.Standard.returnBoundary_valid ctx).2.2
  obtain ⟨s, spills, ready, runningS, _, sameSP, pc, _, _⟩ :=
    (Spill.standardWithStates pre running outside sp ip).2
  have base := sameSP.trans sp
  have raw := middle_pre_of_stack false pre.stack (pre.stackSeparation.2 _ (by simp)).2 runningS
    (by decide) pc base
  have code := programText_slice (programLoaded_codeIn runningS.loaded) 0x1445 (middleBytes 296)
    (by decide) (by decide +kernel)
  have away (j : Nat) (hj : j ≤ 72) : (0x20001445 : BitVec 64) + BitVec.ofNat 64 j ≠ (returnBoundary initial).rip := by
    apply boundary_ne_program outside
    simpa only [Extracted.textAddress, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
      using inProgram_of_textOffset (0x1445 + j) (by omega)
  obtain ⟨t, steps, _, _, held, trace⟩ := middle_checked (returnBoundary initial) 0x20001445 296
    (.inr rfl) away _ saltRows.restrict s ready code raw
  refine ⟨s, t, prefixRun.trans spills, steps, held, trace.mono ?_⟩
  rintro a ⟨w, hw, hit⟩
  have within := middle_writesBelowEntry false pre.stack (by decide) base
  have listed : w.component ∈ (middleEffect 0x20001445 296 s).components :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
  have bounds := within _ listed _ hit
  have rsp : stackPtr initial = stackPtr e.after := v.registers .rsp
  rw [rsp] at bounds
  exact Or.inr (Or.inl bounds)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
