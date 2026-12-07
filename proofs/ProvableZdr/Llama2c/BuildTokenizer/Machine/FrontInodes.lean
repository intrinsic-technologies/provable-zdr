import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Llama2c.ReadCheckpoint.RefillDestination
import LinuxUserProofs.Memory.Regions

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete

/-- The two frozen files have different inode identities. Their declared
    lengths already distinguish them even if both directory names could alias. -/
theorem model_ne_tokenizer (l : Launch) : l.ports.model ≠ l.ports.tokenizer := by
  intro same
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ckpt,_,_⟩ :=
    l.ok.files.regular _ _ (.inl ⟨rfl,rfl⟩)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tok,_,_⟩ :=
    l.ok.files.regular _ _ (.inr ⟨rfl,rfl⟩)
  rw [same] at ckpt
  have lengths : (Llama2c.ckptBytes l.body).length = Llama2c.tokBytes.toList.length :=
    (FileContents.known.inj (Option.some.inj (ckpt.symm.trans tok))).1
  have len (bs : Prelude.Bytes.Chunked) : bs.toList.length = bs.size := by
    simp [Prelude.Bytes.Chunked.toList,Prelude.Bytes.Chunked.toListFrom]
  rw [len,show Llama2c.tokBytes.size = Llama2c.tokLen by decide +kernel] at lengths
  have body := l.ok.bodyOk
  change l.body.length = Llama2c.bodyLen at body
  simp only [Llama2c.ckptBytes,List.length_append,body] at lengths
  have large : Llama2c.tokLen < Llama2c.bodyLen := by decide
  omega

/-- In the physical allocator policy every file-backed mapping belongs to
    the checkpoint. Advancing a region to a page changes only its page index. -/
theorem tokenizerUnmapped {l s} (memory : Calls.AllocatorReplies.PhysicalFacts l s) :
    ReadCheckpoint.UnmappedFile (Memory.space s.external) l.ports.tokenizer := by
  intro x mp pg hit page
  let sp := Memory.space s.external
  let idx := x / BackingStore.pageSize
  change sp.mapping? idx = some mp at hit
  unfold AddressSpace.mapping? at hit
  cases data : sp.pages.get? idx with
  | none => simp only [data,Option.bind_eq_bind,Option.bind_none,reduceCtorEq] at hit
  | some d =>
    cases regionAt : sp.region? idx with
    | none => simp only [data,regionAt,Option.bind_eq_bind,Option.bind_some,Option.bind_none,reduceCtorEq] at hit
    | some pair =>
      obtain ⟨first,r⟩ := pair
      simp only [data,regionAt,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq] at hit
      subst mp
      have get : sp.regions.get? first = some r := by
        rw [Std.TreeMap.get?_eq_getElem?, ← Std.TreeMap.mem_toList_iff_getElem?_eq_some]
        exact (LinuxUserProofs.Memory.Regions.region?_eq_some sp idx (first,r) regionAt).1
      have files := memory.space.regions first r get
      cases kind : r.kind <;> simp [AddressSpace.Region.mapping,kind,AddressSpace.BackingKind.advance,
        AddressSpace.BackingKind.filePage?] at page
      all_goals
        subst pg
        intro same
        have base := files _ (by rw [kind]; rfl)
        exact model_ne_tokenizer l (base.2.1.symm.trans same)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
