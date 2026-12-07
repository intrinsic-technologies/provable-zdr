import ProvableZdr.Mallocng.Public.DedicatedStores

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (NumDisjoint KeptBytes AllInjective)
open ProvableZdr.Llama2c.Img
open AllocSlot (InitArea HasBacking GroupApart)

theorem dedicated_field_sites {g m} (area : InitArea m g) {f} (hf : f∈dedicatedFields g) :
    (Within f.range (g.addr,40) ∧ g.addr.toNat+16≤f.addr.toNat) ∨ f.range=(g.group,8) := by
  have pos (k : Nat) (hk : k≤40) : (g.addr+BitVec.ofNat 64 k).toNat=g.addr.toNat+k :=
    toNat_add_small (by have := area.metaR.1;unfold Memory.userLimit at this;omega)
  have sub (k n : Nat) (lo : 16≤k) (hi : k+n≤40) :
      Within (g.addr+BitVec.ofNat 64 k,n) (g.addr,40) ∧ g.addr.toNat+16≤(g.addr+BitVec.ofNat 64 k).toNat :=
    ⟨struct_sub area.metaR.1 hi,by rw [pos k (by omega)];omega⟩
  simp only [dedicatedFields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact .inl (sub 16 8 (by decide) (by decide))
  · exact .inr rfl
  · exact .inl (sub 28 4 (by decide) (by decide))
  · exact .inl (sub 24 4 (by decide) (by decide))
  · exact .inl (sub 32 8 (by decide) (by decide))

theorem dedicated_written {g m} (area : InitArea m g) (inj : AllInjective m) :
    ∀ f∈dedicatedFields g,Field.Holds (storeFields m (dedicatedFields g)) f := by
  apply storeFields_hold image.code inj
  · intro f hf; rcases dedicated_field_sites area hf with ⟨sub,_⟩|eq
    · have width : f.width≤16 := by
        simp only [dedicatedFields,List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide
      exact ⟨width,area.metaR.sub sub.1 sub.2,area.metaW.sub sub.1 sub.2⟩
    · obtain ⟨loc,width⟩ := Prod.mk.inj eq
      rw [loc,width]
      exact ⟨by decide,area.groupR.sub (Nat.le_refl _) (by omega),area.groupW.sub (Nat.le_refl _) (by omega)⟩
  have pos (k : Nat) (hk : k≤40) : (g.addr+BitVec.ofNat 64 k).toNat=g.addr.toNat+k :=
    toNat_add_small (by have := area.metaR.1;unfold Memory.userLimit at this;omega)
  have a16 : (g.addr+16).toNat=g.addr.toNat+16 := pos 16 (by decide)
  have a24 : (g.addr+24).toNat=g.addr.toNat+24 := pos 24 (by decide)
  have a28 : (g.addr+28).toNat=g.addr.toNat+28 := pos 28 (by decide)
  have a32 : (g.addr+32).toNat=g.addr.toNat+32 := pos 32 (by decide)
  have apart := area.separate
  simp [dedicatedFields,List.pairwise_cons,Field.range,NumDisjoint] at apart ⊢
  omega

private theorem low_read {m : KernelData} {a : BitVec 64} {w : BitVec 64} (full : memLoad m a 64=w)
    (n : Nat) (width : n%8=0) (le : n≤64) : memLoad m a n=w.setWidth n := by
  rw [←full,BitVec.setWidth_eq_extractLsb' le,VM.extractLsb'_memLoad m a 0 n (by decide) width (by omega)]
  simp

/-- The five writes establish the new metadata, back-pointer and its low-width
views. The first 16 metadata bytes and the untouched group bytes come from the callees. -/
theorem dedicated_fields {E H g m} (inv : HeapInv E m H) (area : InitArea m g) (inj : AllInjective m)
    (back : HasBacking H g) (slot : AreaSlot H g.addr)
    (zero : g.prev=0 ∧ g.next=0 ∧ g.avail=0 ∧ g.freed=0 ∧ g.activeByte=0)
    (pair : memLoad m g.addr 128=0)
    (fresh : ∀ a : BitVec 64, InRange g.extent a.toNat → Field.Holds m ⟨a,1,0⟩) :
    let z := storeFields m (dedicatedFields g)
    (∀ f∈HeapState.metaFieldsOf g,Field.Holds z f) ∧ (∀ f∈HeapState.groupFieldsOf g,Field.Holds z f) := by
  intro z
  have kb := storeFields_kept m (dedicatedFields g)
  have written := dedicated_written area inj
  have links := AllocSlot.links_of_zero pair
  have head {f : Field} (old : Field.Holds m f) (sub : Within f.range (g.addr,16)) : Field.Holds z f := by
    apply old.of_kept inj kb;intro w hw;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    rcases dedicated_field_sites area hx with ⟨partMeta,lo⟩|eq
    · exact ⟨Nat.le_trans partMeta.2 area.metaR.1,.inl (Nat.le_trans sub.2 lo)⟩
    · rw [eq];exact ⟨Nat.le_trans (by change g.group.toNat+8≤g.group.toNat+9;omega) area.groupR.1,
        NumDisjoint.within (sub.trans (show Within (g.addr,16) (g.addr,40) from ⟨Nat.le_refl _,by dsimp only;omega⟩)) (show Within (g.group,8) (g.group,9) from ⟨Nat.le_refl _,by dsimp only;omega⟩) area.separate⟩
  have keepByte {a : BitVec 64} (part : Within (a,1) g.extent) (floor : g.group.toNat+8≤a.toNat) :
      Field.Holds z ⟨a,1,0⟩ := by
    apply (fresh a ⟨part.1,by have := part.2;dsimp only at *;omega⟩).of_kept inj kb
    intro w hw;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    rcases dedicated_field_sites area hx with ⟨partMeta,_⟩|eq
    · exact ⟨Nat.le_trans partMeta.2 area.metaR.1,NumDisjoint.within part partMeta (back.apartMeta inv.1.layout slot)⟩
    · rw [eq];exact ⟨by have := area.groupR.1;dsimp only;omega,.inr floor⟩
  constructor
  · have whole : Field.Holds z ⟨g.addr+32,8,g.word⟩ := written _ (by simp [dedicatedFields])
    have rd := (area.kept kb).metaRW
    have full : memLoad z (g.addr+32) 64=g.word := whole.2.trans (BitVec.setWidth_eq _)
    intro f hf;simp only [HeapState.metaFieldsOf,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply head _ ⟨Nat.le_refl _,by dsimp only [Field.range];omega⟩
      exact ⟨(by simpa using (area.metaRW 0 8 (by decide)).1 : Readable m g.addr 8),by change memLoad m g.addr 64=g.prev.setWidth 64;rw [zero.1];exact links.1⟩
    · apply head _ (by have pos : (g.addr+8).toNat=g.addr.toNat+8 := toNat_add_small (c:=8) (by have := area.metaR.1;unfold Memory.userLimit at this;omega);constructor <;> dsimp only [Field.range] <;> omega)
      exact ⟨(area.metaRW 8 8 (by decide)).1,by rw [zero.2.1];exact links.2⟩
    · exact written _ (by simp [dedicatedFields])
    · rw [zero.2.2.1];exact written _ (by simp [dedicatedFields])
    · rw [zero.2.2.2.1];exact written _ (by simp [dedicatedFields])
    · exact whole
    · exact ⟨(rd 32 2 (by decide)).1,low_read full 16 (by decide) (by decide)⟩
    · exact ⟨(rd 32 1 (by decide)).1,low_read full 8 (by decide) (by decide)⟩
  · intro f hf;simp only [HeapState.groupFieldsOf,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range] at hf
    rcases hf with (rfl|rfl)|⟨i,idx,rfl⟩
    · exact written _ (by simp [dedicatedFields])
    · have low := back.low inv.1.layout
      have pos : (g.group+8).toNat=g.group.toNat+8 := toNat_add_small (c:=8) (by unfold Memory.userLimit at low;omega)
      rw [zero.2.2.2.2];exact keepByte (a:=g.group+8) ⟨by change g.group.toNat≤(g.group+8).toNat;omega,by change (g.group+8).toNat+1≤g.group.toNat+_;dsimp only [Meta.extent];omega⟩ (by omega)
    · have le : i≤g.lastIdx+1 := by omega
      have st := AllocSlot.sentinelNat (back.low inv.1.layout) le
      have fit := Nat.mul_le_mul_left g.stride le
      apply keepByte
      · constructor <;> dsimp only [Meta.extent] <;> omega
      · omega

end ProvableZdr.Mallocng.Malloc.Public
