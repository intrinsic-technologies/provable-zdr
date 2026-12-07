import P256.Proofs.EcdhWrapper.Finish.Return.Zero
import ProvableZdr.Gate.CryptoBridge.Walk.StackOffsetStore
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Input

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.EcdhWrapper.Finish.Return
attribute [local instance] bodyBindings

private def scrubPC (i : Nat) : BitVec 64 := Extracted.textAddress + BitVec.ofNat 64 (zeroOffset i)
private def scrubStore (i : Nat) : ScalarStore :=
  ⟨scrubPC i, if i = 0 then 4 else 5, .sib 4 none 0 (zeroDisp i), 8, .move (.imm 0)⟩

set_option maxHeartbeats 1600000 in
private theorem scrubRows : ∀ i : Fin 32,
    (scrubStore i).Registered table ∧ RegisterEffect.PreservesStack table (scrubPC i) := by
  intro i
  iterate 32
    refine Fin.cases ?_ ?_ i
    · exact ⟨ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl,
        ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩⟩
    intro i
  exact Fin.elim0 i

private theorem scrubNext : ∀ i : Fin 32,
    (scrubStore i).pc + BitVec.ofNat 64 (scrubStore i).length = scrubPC (i.val+1) := by decide +kernel

set_option maxRecDepth 2048 in
/-- Execute the 32 byte stores that scrub the ECDH temporary after copying the output. -/
theorem ecdh_scrub {h e ret state initial args f g n m tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106c0c live) (path : Advances (returnBoundary initial) tick initial s)
    (rip : s.RIP = 0x106c0c) (rsp : stackPtr s = stackPtr initial-504) :
    EcdhAt v (tick+32) 0x106cab live := by
  have key : (operation .ecdh).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have stack := raw.stackAvailable.1
  have start : StackPush.Located table _ _ _ _ _ _ tick live (scrubPC 0) 504 :=
    ⟨base.paired,fun here => (show _root_.Crypto.RawPrefix (returnBoundary initial) initial tick
      (fun r => r.RIP = 0x106c0c ∧ stackPtr r = stackPtr initial-504) from
      ⟨s,path,rip,rsp⟩).atState here.rawAdvances.1⟩
  have loop : ∀ j ≤ 32, StackPush.Located table (Wrapper.ecdh.writeFootprint (CryptoImage.p256.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+j) live (scrubPC j) 504 := by
    intro j hj
    induction j with
    | zero => exact start
    | succ j ih =>
      have short : j < 32 := by omega
      let i : Fin 32 := ⟨j,short⟩
      have before := ih (by omega)
      obtain ⟨reg,keeps⟩ := scrubRows i
      have fits : 504-j ≤ 4104 := by omega
      have top : 1 ≤ 504-j+8 := by omega
      have writable : MemWritable initial (stackPtr initial - BitVec.ofNat 64 (504-j)) 1 := by
        have rd := stack_sub_readable stack (len := 1) fits top
        apply MemWritable.of_not_reserved (by decide) rd.low rd.mem
        intro x hx reserved
        exact call_stack_avoids raw _ (by
          apply memoryRegion_contains_add stack.1 (len := 1) _ _ hx
          · rw [stack_sub_toNat stack fits]
            change (stackPtr initial).toNat-4104 ≤ _
            omega
          · rw [stack_region_end,stack_sub_toNat stack fits]
            have := stack_bounds stack
            omega) (.inr reserved)
      have step := RegisterEffect.AtPC.stackMoveWritable key v rc ep call machine valid fp src
        (scrubStore j) ⟨before.paired,fun here => (before.position here).1⟩ reg rfl
        (offset := 504-j) (fun {r p k} here => by
          change stackPtr r + (zeroDisp j).value = _
          rw [(zero_code i).2.2,(before.position here).2,
            ← BitVec.ofNat_sub_ofNat_of_le 504 j (by omega) (by omega)]
          simp only [BitVec.sub_eq_add_neg,BitVec.neg_add,BitVec.neg_neg,BitVec.add_assoc,i])
        (by simpa [scrubStore] using writable) fits (by simpa [scrubStore] using (show 1 ≤ 504-j by omega))
      exact scrubNext i ▸ RegisterEffect.AtPC.withStack src before step keeps
  have doneRows := loop 32 (by decide)
  exact ⟨doneRows.paired,fun here => (doneRows.position here).1⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
