import ProvableZdr.Llama2c.BuildTokenizer.BuildRecordFile

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Llama2c.Calls

/-- Stores within an allocated vocabulary table preserve the distinct FILE
    allocation, including the unread bytes, and its fd 4 kernel cursor. -/
theorem RecordFile.afterTable {e pages H m k fp pos left W base n}
    (file : RecordFile e pages H m fp pos left) (inv : HeapInv e.env m H) (sys : HeapSys m)
    (inj : AllInjective m) (code : e.env.code=Img.code)
    (data : FileHeap.Foreign e.env 0x416fa0 0x1220)
    (table : (base,n)∈H.allocs) (separate : NumDisjoint (fp,allocationBytes) (base,n))
    (fr : KeptBytes m k W) (stores : ∀ w∈W,Within w (base,n)) : RecordFile e pages H k fp pos left := by
  obtain ⟨_,own,rep,_⟩ := file.streams.heapFiles ⟨fp,.tokenizer⟩ List.mem_cons_self
  have bound : fp.toNat+allocationBytes≤Memory.userLimit := (FileHeap.allocationAccess inv own).1.1
  have whole := (FileHeap.allocationAccess inv table).2
  have write (w : Range) (hw : w∈W) : Writable Img.code m w.1 w.2 :=
    code ▸ whole.sub (stores w hw).1 (stores w hw).2
  have static := stackApartData inj (ws:=W) (by
    intro w hw; refine ⟨(write w hw).1,?_⟩
    have off := NumDisjoint.within (stores w hw) ⟨Nat.le_refl _,Nat.le_refl _⟩ (alloc_foreign inv table data)
    change w.1.toNat+w.2≤0x416fa0 ∨ 0x416fa0+0x1220≤w.1.toNat at off
    omega)
  have apart (w : Range) (hw : w∈W) : Apart m fp allocationBytes w.1 w.2 :=
    inj.apart bound (write w hw).1 (NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (stores w hw) separate)
  have away : StackApart m [⟨fp,.tokenizer⟩] W := by
    refine ⟨static.cells,?_⟩
    rintro p (a|b|c|⟨f,hf,rfl⟩) w hw
    · exact static.streams _ (.inl a) w hw
    · exact static.streams _ (.inr (.inl b)) w hw
    · exact static.streams _ (.inr (.inr (.inl c))) w hw
    · obtain rfl := List.mem_singleton.mp hf
      exact ((apart w hw).symm.sub bound (Nat.le_refl _) (Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes≤allocationBytes) _)).symm
  have payload : BytesKept m k [(fp,allocationBytes)] := by
    intro a ha i hi; obtain rfl := List.mem_singleton.mp ha
    change i<allocationBytes at hi
    change memByte k (fp+BitVec.ofNat 64 i)=memByte m (fp+BitVec.ofNat 64 i)
    have addr : (fp+BitVec.ofNat 64 i).toNat=fp.toNat+i := toNat_add_ofNat bound hi
    apply fr.bytes _ (by rw [addr]; omega)
    intro w hw
    exact ((apart w hw).symm.sub bound (by rw [addr]; omega) (by rw [addr]; omega)).symm
  obtain ⟨_,eq⟩ := fr.eq
  exact ⟨file.streams.afterStack fr away,file.cursor.ofFileBytes rep own inv payload List.mem_cons_self (file.cursor.kernel.kept fr),
    file.image.kept fr sys.files write,eq ▸ file.tree,file.single.kept fr,fr.space ▸ file.fresh,fr.space ▸ file.zero,
    eq ▸ file.current,eq ▸ file.timer,file.process.kept fr⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
