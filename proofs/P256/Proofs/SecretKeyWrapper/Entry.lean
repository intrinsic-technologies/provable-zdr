import P256.Proofs.SecretKeyWrapper.Entry.Call

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem inline_entry_correct [bindings : Bindings] : InlineEntryContract bindings := by
  intro initial input hBindings hMachine hCall
  obtain ⟨slices, hcall⟩ := hCall
  obtain ⟨s, entry⟩ := guards_correct hBindings hMachine hcall
  obtain ⟨u, copy⟩ := copy_correct entry.ready entry.loaded
    (outer_boundary hcall hMachine hBindings) (guarded_copy_pre hcall entry)
  exact ⟨u, decoder_entry_of_copy hBindings hMachine hcall entry copy⟩

end P256.Proofs.SecretKeyWrapper
