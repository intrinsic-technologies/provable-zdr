import ProvableZdr.Llama2c.Certificates.FileReader.Block
import ProvableZdr.Llama2c.Musl.Stdio.Interior
import ProvableZdr.Llama2c.Img.Instrs

/-! Direct per-symbol registration helper for the file-reader union closure,
    producing `ProvableZdr.Llama2c.Musl.Stdio.Interior.RegisteredFor fileDepth fileMaxDepth fileMember`
    directly without intermediate wrapper structures.
-/

namespace ProvableZdr.Llama2c.Certificates.FileReader.Register

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img (image code instrs namesNodup entries)
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Certificates.FileReader.Closure
open ProvableZdr.Llama2c.Certificates.FileReader.Block

/-- Assemble an `Interior.RegisteredFor fileDepth fileMaxDepth fileMember`
    proof directly from a symbol's block sequence, locality table, and
    entry-liveness proof. -/
macro "file_register_symbol" sym:str fn:ident place:ident iseq:term "," past:ident first:ident
    tables:term "," localBlocks:term "," liveBlocks:term : tactic => `(tactic|
  (have entryFound : image.entry $sym = some ⟨$fn, $place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn, $place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   refine RegisteredFor.ofPlain ⟨_, entryFound⟩ ?_ ?_ ?_ ?_
   · intro e found
     cases Option.some.inj (entryFound.symm.trans found)
     rfl
   · intro e found b present
     cases Option.some.inj (entryFound.symm.trans found)
     change FileBlockCertificate (Entry.func (⟨$fn, $place⟩ : Entry KernelData)) $sym b (List.getD $iseq b ($first $place))
     apply FileSequence.atBlock $tables
     apply Nat.lt_of_not_ge
     intro h
     have absent : (Entry.func (⟨$fn, $place⟩ : Entry KernelData)).blocks b = none := $past $place b h
     rw [absent] at present
     contradiction
   · intro e found b present
     cases Option.some.inj (entryFound.symm.trans found)
     exact $liveBlocks b present
   · intro e found b body registered
     cases Option.some.inj (entryFound.symm.trans found)
     exact $localBlocks b body registered))

end ProvableZdr.Llama2c.Certificates.FileReader.Register
