import ProvableZdr.Gate.CryptoBridge.Walk.FieldSquareEntry
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldMultiply

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Montgomery P256.Proofs.Field.Montgomery.Wrapper
attribute [local instance] bodyBindings

abbrev FieldSquareRows : Prop := ∀ x, NestedRows 0x113800 32 280 (fun s => [registerRegion s .rsi 32])
  (fun s b => CalleePre s b 0x113800 32 32 280 ∧ MontgomeryAt s (s.regValue .rsi) x)
  (fun s t => MontgomeryAt t (s.regValue .rdi) (x*x%p))

/-- The square wrapper passes the same input twice to the schoolbook routine. -/
theorem fieldSquareRows : FieldSquareRows := by
  intro x w image args h e ret state initial f g n m tick s v key body inside b atRow
  intro rc ep call machine valid fp src entered base hp reads dest
  obtain ⟨pre,input⟩ := hp
  have stack := fun a hit => dest a (.inr hit)
  obtain ⟨child,eight,entry,atChild⟩ := fieldSquareEntry image v rc ep call machine valid fp src entered pre stack base
  have read := reads _ (List.mem_cons_self ..)
  have saved := entered_state pre entry
  have raw := input_of_frame pre saved.frame input.2
  obtain ⟨t,product,st,ip,left,right,dst,bytes,atCall⟩ :=
    Sec1.productOfEntry true image v rc ep call machine valid fp src entered pre stack eight entry
      (by simpa only [registerRegion,entry.left] using read) (by simpa only [registerRegion,entry.right] using read)
      (by rw [entry.left]; exact raw) (by rw [entry.right]; exact raw) atChild
  obtain ⟨final,run,result,value,returned⟩ := Sec1.reduceProduct true image v rc ep call machine valid fp src entered
    pre stack (fun a hit => dest a (.inl hit)) product st ip left right dst bytes atCall
  exact ⟨340,final,run,result,value,returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
