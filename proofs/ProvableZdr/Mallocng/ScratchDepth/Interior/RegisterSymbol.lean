import ProvableZdr.Mallocng.ScratchDepth.Interior.Registry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

/-- Identify the actual image registry entry and instruction list before
    applying the symbol's three static certificates. -/
macro "register_symbol" sym:str fn:ident place:ident iseq:ident past:ident first:ident
    tables:term "," localBlocks:term "," liveBlocks:term : tactic => `(tactic|
  (have entryFound : image.entry $sym = some ⟨$fn,$place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn,$place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   constructor
   · exact ⟨_,entryFound⟩
   · intro e found
     cases Option.some.inj (entryFound.symm.trans found)
     rfl
   · intro e found b present
     cases Option.some.inj (entryFound.symm.trans found)
     change BlockCertificate $sym b (List.getD $iseq b ($first $place))
     apply Sequence.atBlock $tables
     apply Nat.lt_of_not_ge
     intro h
     have absent : (Entry.func (⟨$fn,$place⟩ : Entry KernelData)).blocks b = none := $past $place b h
     rw [absent] at present
     contradiction
   · intro e found b present
     cases Option.some.inj (entryFound.symm.trans found)
     exact $liveBlocks b present
   · intro e found b body registered
     cases Option.some.inj (entryFound.symm.trans found)
     exact $localBlocks b body registered))

end ProvableZdr.Mallocng.ScratchDepth.Interior
