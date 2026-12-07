import ProvableZdr.Gate.Proof.Crypto.Hkdf.Entry
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites
import ProvableZdr.Gate.CryptoBridge.Walk.BlockRegistration
import ProvableZdr.Gate.Proof.Crypto.KeyImage
import Hkdf.Proofs.ExpandFromPrk.EnterKey

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.ExpandFromPrk Spec.Gate
attribute [local instance] bodyBindings

private theorem prepareRows : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? prepareKeyCallRows := by
  check_block_rows prepareKeyCallRows

/-- Every observed expand call passes the PRK length test. At tick twelve it
enters the five-instruction setup, where both output-argument spills are bounded. -/
theorem expandPrepareSites {initial args e ret} (v : EntryView e.after initial) (call : CryptoCall .hkdf e ret)
    (observed : expandOp.observed e.after args) (machine : MachineReady initial) (valid : expandOp.valid initial args) :
    ∃ s t, Advances (returnBoundary initial) 12 initial s ∧ s.RIP = 0x20001246 ∧
      Advances (returnBoundary initial) 5 s t ∧ (prepareEffect s).Holds s t ∧
      _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict prepareKeyCallRows HkdfBody.table.guardedRamWrites?) (returnBoundary initial) s 5
        (fun a => Wrapper.expand.writeFootprint (CryptoImage.hkdf.output e.after)
          (stackPtr e.after).toNat (stackPtr e.after).toNat a.toNat) := by
  obtain ⟨_, pre⟩ := valid
  have supported := Hkdf.Proofs.Program.SupportedMachine.of_root bodyBindings initial machine.2 machine.1
  have outside := (returnBoundary_valid (supportedMachine_readyToStep supported) pre.stack pre.returnAddress).2.2
  obtain ⟨s, entry, running, _, sp, _, _, branch⟩ := dispatch_with_arguments_exact pre supported outside
  have len : args.prk.size = 32 := observed.2.1
  have pc : s.RIP = 0x20001246 := by simpa only [len, Nat.lt_irrefl, ite_false] using branch
  obtain ⟨raw, within⟩ := prepare_stack_entry pre running sp pc
  have code := programText_slice (programLoaded_codeIn running.loaded) 0x1246 prepareBytes
    (by decide) (by decide +kernel)
  obtain ⟨t, steps, _, _, held, trace⟩ := prepareKeyCall_checked (returnBoundary initial) outside _
    prepareRows.restrict s (supportedMachine_readyToStep running.machine) code raw
  refine ⟨s, t, entry, pc, steps, held, trace.mono ?_⟩
  rintro a ⟨w, hw, hit⟩
  have listed : w.component ∈ (prepareEffect s).components :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩))
  have bounds := within _ listed _ hit
  have rsp : stackPtr initial = stackPtr e.after := v.registers .rsp
  rw [rsp] at bounds
  exact Or.inr (Or.inl bounds)

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
