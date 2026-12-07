import ProvableZdr.Mallocng.Free.Footprint
import ProvableZdr.Mallocng.Free.UnmapFrame

namespace ProvableZdr.Mallocng
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint KeptBytes)

/-- A returning allocator path whose only stores are to errno and its stack
keeps the entry heap, caller buffers, allocated pages and all mapping facts. -/
theorem HeapPre.scratchPost {c : HeapCall} {depth o W request} (hp : HeapPre c c.call.args c.call.mem depth request)
    (returns : c.call.Returns o) (df : o.values[22] = c.call.args[22])
    (all : KeptBytes c.call.mem o.store W) (writes : ∀ w∈W, ∃ b∈scratch c depth, Within w b) :
    HeapPost c o c.H depth request ∧ BytesKept c.call.mem o.store c.H.allocs := by
  have wr (w : Range) (h : w ∈ W) : Writable c.E.code c.call.mem w.1 w.2 := by
    obtain ⟨b,hb,incl⟩ := writes w h; rcases List.mem_cons.mp hb with rfl | h'
    · exact hp.errno.2.2.2.sub incl.1 incl.2
    · obtain rfl := List.mem_singleton.mp h'; exact hp.stack.2.2.sub incl.1 incl.2
  have refl (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have outer (a b : Range) (sub : Within a b) (hb : b ∈ scratch c depth) :
      ∀ f ∈ c.H.fields, NumDisjoint f.range a := by
    have ap := hp.scratchApart b (by simp [hb])
    exact fun f hf => NumDisjoint.within (refl _) sub (hp.inv.1.layout.apart_fields ap.2.2 ap.1.symm ap.2.1 f hf)
  have inv : HeapInv c.E o.store c.H := And.intro hp.inv.1 (And.intro (hp.inv.2.1.frame hp.inj all (fun w hw => by
    obtain ⟨b,hb,i⟩ := writes w hw; exact ⟨(wr w hw).1,outer w b i hb⟩)) (hp.inv.2.2.of_kept all))
  have err := hp.errno.of_kept all hp.inj (fun w hw => by
    obtain ⟨b,hb,i⟩ := writes w hw; refine ⟨(wr w hw).1,NumDisjoint.within (refl _) i ?_⟩
    rcases List.mem_cons.mp hb with rfl | h
    · exact Free.self_apart hp.errno
    · obtain rfl := List.mem_singleton.mp h
      have sub : Within (scratchBase c depth,depth) (scratchBase c depth,depth+8) := ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_add_right _ 8) _⟩
      exact NumDisjoint.within (refl _) sub hp.tlsApart.1)
  have fr := HeapFrameW.of_kept (H := c.H) (H' := c.H) (W := ownWrites c depth) all hp.inj hp.sys.files
    (hp.sys.space.imp fun _ h => h.1) wr (fun w hw => by obtain ⟨b,hb,i⟩ := writes w hw; exact .inl ⟨b,List.mem_cons_of_mem _ hb,i⟩)
  have bytes (A : List Range) (low : ∀ a ∈ A, a.1.toNat+a.2 ≤ Memory.userLimit)
      (apart : ∀ a ∈ A, ∀ b ∈ scratch c depth, NumDisjoint a b) : BytesKept c.call.mem o.store A := by
    apply Free.bytes_of_disjoint all hp.inj low
    intro a ha w hw; obtain ⟨b,hb,i⟩ := writes w hw
    exact ⟨(wr w hw).1,NumDisjoint.within (refl _) i (apart a ha b hb)⟩
  refine ⟨⟨returns,inv,hp.inj.of_space all.space,err,
    bytes _ (fun a ha => (hp.keepMapped a ha).1) (fun a ha => (hp.keepApart a ha).2.2),
    ⟨fr.mappings,fr.bytes,fr.files,fr.kernel⟩,hp.sys.of_kept all,rfl,
    fun a ha => ⟨(hp.keepApartAtLeastOne a ha).1,all.readable (hp.keepMappedAtLeastOne a ha)⟩,df ▸ hp.df,?charge,ColdReturn.refl _⟩,?_⟩
  case charge =>
    cases request with
    | none => rfl
    | some _ => exact Budget.unchanged rfl (by omega)
  apply bytes
  · intro a ha; obtain ⟨r,hr,_,_,high⟩ := hp.inv.1.allocsGroup a ha; exact Nat.le_trans high (hp.inv.1.regionsLow r hr)
  · intro a ha b hb; obtain ⟨r,hr,_,lo,hi⟩ := hp.inv.1.allocsGroup a ha
    exact NumDisjoint.within ⟨lo,hi⟩ (refl _) ((hp.scratchApart b (by simp [hb])).2.1 r hr)

end ProvableZdr.Mallocng
