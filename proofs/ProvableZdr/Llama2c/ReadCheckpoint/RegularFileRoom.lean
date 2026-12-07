import ProvableZdr.Llama2c.ReadCheckpoint.FreadFileRoom

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng

/-- All live ranges at the entry of a one-item regular FILE read. The
    destination may be on the retained stack or in another live allocation. -/
structure RegularFileRoom (c : Call) (above : Nat) (kind : Musl.Stdio.FileKind) : Prop extends FreadFileRoom c above kind where
  destRead : Readable c.mem (Fread.dst c) (Fread.size c).toNat
  destWrite : Writable code c.mem (Fread.dst c) (Fread.size c).toNat
  destStack : NumDisjoint (Fread.dst c,(Fread.size c).toNat) (windowRange c.rsp 2208 8)
  destFile : NumDisjoint (Fread.dst c,(Fread.size c).toNat) (Fread.fp c,allocationBytes)

namespace RegularFileRoom
variable {c : Call} {above : Nat} {kind : Musl.Stdio.FileKind} (h : RegularFileRoom c above kind)
include h

omit h in
theorem ofStack (w : Window c.mem c.rsp 2208 above) (top : 8≤above)
    (regular : kind=.checkpoint ∨ kind=.tokenizer) (file : FileRep c.mem (Fread.fp c) kind)
    (alloc : Readable c.mem (Fread.fp c) allocationBytes)
    (apart : NumDisjoint (Fread.fp c,allocationBytes) (windowRange c.rsp 2208 above))
    (low : c.rsp.toNat+8≤(Fread.dst c).toNat)
    (high : (Fread.dst c).toNat+(Fread.size c).toNat≤c.rsp.toNat+above)
    (write : Writable code c.mem (Fread.dst c) (Fread.size c).toNat) : RegularFileRoom c above kind := by
  have sub : Within (Fread.dst c,(Fread.size c).toNat) (windowRange c.rsp 2208 above) := by
    change (c.rsp-BitVec.ofNat 64 2208).toNat≤(Fread.dst c).toNat ∧
      (Fread.dst c).toNat+(Fread.size c).toNat≤(c.rsp-BitVec.ofNat 64 2208).toNat+(2208+above)
    rw [w.base]; have := w.low; omega
  refine ⟨⟨w,top,regular,file,alloc,apart⟩,w.read.sub sub.1 sub.2,write,.inr ?_,
    NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ apart.symm⟩
  change (c.rsp-BitVec.ofNat 64 2208).toNat+2216≤(Fread.dst c).toNat
  rw [w.base]; have := w.low; omega

omit h in
theorem ofAllocation {E H tp ptr n} (w : Window c.mem c.rsp 2208 above) (top : 8≤above)
    (layout : StdioLayout E tp c.rsp 2208 above) (heap : HeapInv E c.mem H)
    (regular : kind=.checkpoint ∨ kind=.tokenizer) (file : FileRep c.mem (Fread.fp c) kind)
    (owned : (Fread.fp c,allocationBytes)∈H.allocs) (dst : (ptr,n)∈H.allocs) (distinct : ptr≠Fread.fp c)
    (sub : Within (Fread.dst c,(Fread.size c).toNat) (ptr,n)) : RegularFileRoom c above kind := by
  obtain ⟨rd,wr⟩ := FileHeap.allocationAccess heap dst
  have full := alloc_foreign heap dst layout.stackForeign
  have small : Within (windowRange c.rsp 2208 8) (windowRange c.rsp 2208 above) := by
    refine ⟨Nat.le_refl _,?_⟩
    exact Nat.add_le_add_left (Nat.add_le_add_left top 2208) _
  exact ⟨⟨w,top,regular,file,(FileHeap.allocationAccess heap owned).1,alloc_foreign heap owned layout.stackForeign⟩,
    rd.sub sub.1 sub.2,layout.codeEq ▸ wr.sub sub.1 sub.2,NumDisjoint.within sub small full,
    NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ (FileHeap.allocationApart heap dst owned distinct)⟩

theorem entry (items : word c.args 2=1) (positive : Fread.size c ≠ 0) : Fread.Entry c := h.toFreadFileRoom.entry items positive

theorem prefixBounds :
    (Fread.first c=0 ∧ (Fread.takeCount c).toNat=0) ∨
    ((Fread.fp c).toNat+240 ≤ (Fread.first c).toNat ∧
      (Fread.first c).toNat+(Fread.takeCount c).toNat ≤ (Fread.fp c).toNat+1264) := h.toFreadFileRoom.prefixBounds

omit h in
private theorem clippedSize : (Fread.takeCount c).toNat ≤ (Fread.size c).toNat := by
  rw [Fread.takeCount,Fread.clipped_length]; exact Nat.min_le_right ..

theorem reads (a : Fread.Region) : Readable c.mem (a.range c).1 (a.range c).2 :=
  h.toFreadFileRoom.reads (h.destRead.sub (Nat.le_refl _) (Nat.add_le_add_left clippedSize _)) a

theorem layout : Fread.Layout c c.mem := by
  have sub : Within (Fread.dst c,(Fread.takeCount c).toNat) (Fread.dst c,(Fread.size c).toNat) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left clippedSize _⟩
  exact h.toFreadFileRoom.layout (h.destRead.sub sub.1 sub.2) (h.destWrite.sub sub.1 sub.2)
    (NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ h.destStack)
    (NumDisjoint.within sub ⟨Nat.le_refl _,Nat.le_refl _⟩ h.destFile)

end RegularFileRoom
end ProvableZdr.Llama2c.ReadCheckpoint
