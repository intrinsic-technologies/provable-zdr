import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Guards

namespace ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img

/-- The linked bytes and the guarded operations for a single allocator function. -/
structure Symbol (f : Sym) : Prop where
  decodes : ∀ e, image.entry f = some e → table e = true
  guards : ∀ e (found : image.entry f = some e) b body, e.func.blocks b = some body →
    GuardedBlock ((instrs.fn f e found).instrs b)

theorem Symbol.pc {f e} (cert : Symbol f) (found : image.entry f = some e) (i : Nat) :
    checkedPC (e.place.pc e.fn.code i) = true := by
  apply List.all_eq_true.mp (cert.decodes e found)
  rcases ProvableZdr.Linux.Decode.get_mem_vals e.fn.code.offsets i with zero | present
  · exact zero ▸ List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ present

theorem quickBlocks {blocks : List Start} {first n} (check : ∀ j : Fin n, quick (blocks.getD j.val first) = true)
    (b : Nat) (inside : b < n) : GuardedBlock (blocks.getD b first) :=
  quick_sound (check ⟨b,inside⟩)

macro "check_symbol" sym:str fn:ident place:ident iseq:ident past:ident first:ident
    bound:num decode:term "," blocks:term : tactic => `(tactic|
  (have known : image.entry $sym = some ⟨$fn,$place⟩ :=
     Image.ofList_entry (code := code) namesNodup (e := ⟨$fn,$place⟩)
       (i := entries.findIdx (fun (e : Entry KernelData) => e.fn.name == $sym)) rfl
   constructor
   · intro e found
     cases Option.some.inj (known.symm.trans found)
     exact $decode
   · intro e found b body present
     cases Option.some.inj (known.symm.trans found)
     have inside : b < $bound := by
       apply Nat.lt_of_not_ge
       intro beyond
       have absent : (Entry.func (⟨$fn,$place⟩ : Entry KernelData)).blocks b = none := $past $place b beyond
       rw [absent] at present
       contradiction
     change GuardedBlock (List.getD $iseq b ($first $place))
     exact $blocks b inside))

end ProvableZdr.Mallocng.ScratchDepth.Interior.Observe
