import AesGcm.Proofs.Machine.Entry.InPlaceEncrypt.Execution
import AesGcm.Proofs.Machine.Entry.InPlaceDecrypt.Authenticated
import AesGcm.Proofs.Machine.Entry.InPlaceDecrypt.Prefix
import AesGcm.Proofs.Machine.Entry.InPlaceDecrypt.Result
import AesGcm.Proofs.Machine.Entry.InPlaceDecrypt.Finish
import AesGcm.Proofs.Machine.Entry.InPlaceDecrypt.ValidCall
import AesGcm.Proofs.Machine.Runtime.Root.Program
import AesGcm.Proofs.Machine.Runtime.Root.Output
import AesGcm.Proofs.Machine.Runtime.Execution
import AesGcm.Spec
import AesGcm.Contracts

namespace AesGcm.Statements

open AesGcm.Spec AesGcm.Spec.Program Prelude X86
open _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift AesGcm.CFG.Refine _root_.X86Proofs
open AesGcm.Proofs AesGcm.Proofs.Machine AesGcm.Proofs.Machine.Runtime
open AesGcm.Proofs.Machine.Entry.InPlaceDecrypt

theorem aes128gcm_decrypt_in_place_writes_plaintext_or_rejects :
    AesGcm.Contracts.aes128gcm_decrypt_in_place_writes_plaintext_or_rejects := by
  intro bindings initial key nonce associatedData sealed hBindings hMachine hCall
  obtain ⟨ret, hframe⟩ := entryFrame hCall
  let fr := Activation.ofEntry initial aes128gcmDecryptInPlace.minStackBytes ret
  let pc : LIR.Label := .l101240
  let result := GCM.authenticPlaintextOfCiphertextWithTag .aes128 key nonce associatedData sealed
  have hentry : Rel Extracted.programImage LIR.lifted
      ⟨LIR.lifted.locationOf pc initial, []⟩ initial :=
    root_lifted_entry hMachine hBindings hCall.programLoaded (fun _ h => h) hCall.entry
  have near := nearReturn64Boundary_eq initial hentry.ready.dataReady hMachine.integer.ss
    hframe.memReadable
  have sim := root_simulation hBindings (boundary := returnBoundary initial) (by
    intro hp
    exact hframe.retOutside _ hp.choose_spec (by exact hframe.returnBoundary.1))
  obtain ⟨output, execution, htag, hdone, hpost⟩ :
      ∃ output, LIR.program.Exec (dialect Extracted.programImage)
        ⟨LIR.lifted.locationOf pc initial, []⟩ output ∧
        resultPost Extracted.programImage fr (sealed.size - 16)
          result output := by
    obtain ⟨args, mem, reaches, hinit⟩ := reaches_length_check hCall hframe
    by_cases hsize : 16 ≤ sealed.size
    · obtain ⟨out, exec, post⟩ := exec_with_tag hCall hframe args mem hinit hsize
      exact ⟨out, Program.Exec.of_sem (reaches.exec exec.sem), post⟩
    · obtain ⟨working, _, _, hw, typed⟩ := hinit
      have hshort : fr.r9.toNat < 16 := by
        change (initial.regValue .r9).toNat < 16
        rw [hCall.lengthArgumentMatchesBuffer]
        omega
      obtain ⟨out, exec, htag, doneAtoms, _, hmem, hstatus⟩ :=
        reject_exec false Extracted.programImage fr args mem typed working hshort
      refine ⟨out, Program.Exec.of_sem (reaches.exec exec.sem), htag, doneAtoms, ?_⟩
      simp only [result, GCM.authenticPlaintextOfCiphertextWithTag, dite_eq_right hsize]
      exact ⟨hstatus, hmem ▸ hw⟩
  have hsp : output.values[4] = ⟨64, (returnBoundary initial).rsp⟩ := by
    rw [hframe.returnBoundary.2]
    exact hdone.1
  obtain ⟨fuel, final, hu, hm, hb, hr⟩ := run_of_lifted_execution hBindings near sim
    hentry execution (hframe.returnBoundary.1 ▸ htag) hsp (by decide)
  obtain ⟨hcallee, hdf⟩ := calleeSaved_of_doneAtoms hframe hr hdone rfl
    (by decide) (by decide)
  refine ⟨fuel, final, hu, hm, hb, hcallee, hdf, ?_⟩
  have hrax : output.values[0] = ⟨64, final.regValue .rax⟩ := hr.regs 0 (by decide) (by decide)
  generalize hmodel : GCM.authenticPlaintextOfCiphertextWithTag .aes128 key nonce associatedData sealed = model
  change result = model at hmodel
  cases model with
  | none =>
    rw [hmodel] at hpost
    obtain ⟨status, frame⟩ := hpost
    rw [hr.store] at frame
    refine ⟨?_, frame.memoryWriteFrame ?_⟩
    · have he := Value.eq_bits (hrax.symm.trans status)
      exact congrArg (BitVec.setWidth 32) he
    · intro x hx r hrgn
      rcases List.mem_singleton.mp hrgn with rfl
      exact fun hc => hx _ (by simp) (Activation.ofEntry_region_within x hc)
  | some plaintext =>
    rw [hmodel] at hpost
    obtain ⟨status, frame, bytes⟩ := hpost
    rw [hr.store] at frame bytes
    refine ⟨?_, frame.memoryWriteFrame ?_, inplace_readOutput_of_hasBytes bytes⟩
    · have he := Value.eq_bits (hrax.symm.trans status)
      exact congrArg (BitVec.setWidth 32) he
    · intro x hx r hrgn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrgn
      rcases hrgn with rfl | rfl
      · exact fun hc => hx _ (by simp) (Activation.ofEntry_region_within x hc)
      · exact hx (InPlace.outputRegion initial (sealed.size - 16)) (by simp)

open AesGcm.Proofs.Machine.Entry.InPlaceEncrypt (execute entryActivation stack_contains)


theorem aes128gcm_encrypt_in_place_writes_ciphertext_and_tag_or_fails_without_room :
    AesGcm.Contracts.aes128gcm_encrypt_in_place_writes_ciphertext_and_tag_or_fails_without_room := by
  intro bindings initial key nonce associatedData plaintext capacity hBindings hMachine hCall
  obtain ⟨fuel, final, ret, ciphertext, tag, hu, hm, hb, hcallee, hdf, model, eax, frame, bytes⟩ :=
    execute hBindings hMachine (Or.inl hCall)
  refine ⟨fuel, final, hu, hm, hb, hcallee, hdf, ?_⟩
  rw [model]
  rw [hCall.lengthArgumentMatchesBuffer] at eax frame bytes
  have hframe {n : Nat} (h : RamWriteFrame initial.external final.external
      [(entryActivation initial ret).region,
        InPlace.outputRegion initial n]) :
      MemoryWriteFrame initial final
        #v[InPlace.outputRegion initial n, Stack.region initial aes128gcmEncryptInPlace.minStackBytes 16] := by
    apply h.memoryWriteFrame
    intro x hx r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fun hc => hx _ (by simp) (stack_contains hc)
    · exact hx _ (by simp)
  by_cases room : plaintext.size + 16 ≤ capacity
  · simp only [room, ite_true] at eax frame bytes ⊢
    exact ⟨congrArg (BitVec.setWidth 32) eax, hframe frame, inplace_readOutput_of_hasBytes bytes⟩
  · simp only [room, ite_false] at eax frame bytes ⊢
    exact ⟨congrArg (BitVec.setWidth 32) eax, hframe frame, inplace_readOutput_of_hasBytes bytes⟩



end AesGcm.Statements
