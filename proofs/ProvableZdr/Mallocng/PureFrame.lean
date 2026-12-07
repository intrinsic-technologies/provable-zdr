import ProvableZdr.Mallocng.Free.Header
import ProvableZdr.Mallocng.Free.Stack

namespace ProvableZdr.Mallocng
open X86 X86.Machine X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs
open ProvableZdr.Llama2c (Range NumDisjoint KeptBytes AllInjective)

namespace Free

structure MetaWrite (H : HeapState) (w : Range) : Prop where
  region : ∃ r ∈ H.regions, r.kind.isRW = true ∧ Within w r.range
  allocs : ∀ a ∈ H.allocs, NumDisjoint a w

theorem bytes_of_disjoint {m m' W A} (kb : KeptBytes m m' W) (inj : AllInjective m)
    (low : ∀ a ∈ A, a.1.toNat + a.2 ≤ Memory.userLimit)
    (apart : ∀ a ∈ A, ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint a w) :
    BytesKept m m' A := by
  intro a ha i hi
  have la := low a ha
  have address := toNat_add_ofNat la hi
  apply kb.bytes _ (by omega)
  intro w hw
  have info := apart a ha w hw
  apply inj.apart (by omega) info.1
  exact NumDisjoint.within (x := (a.1 + BitVec.ofNat 64 i,1)) (r := a)
    ⟨by simp only; omega, by simp only; omega⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩ info.2

end Free

/-- A store within the caller's stack, the allocator context or a writable
heap region. Heap-region writes carry separation from every old live allocation. -/
def LocalWrite (c : HeapCall) (depth : Nat) (w : Range) : Prop :=
  Within w (scratchBase c depth,depth) ∨ Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite c.H w

/-- Memory observations of local heap stores, including at intermediate call sites. -/
theorem HeapPre.localEffects {c : HeapCall} {depth H' m W request} (hp : HeapPre c c.call.args c.call.mem depth request)
    (regions : H'.regions=c.H.regions)
    (kb : KeptBytes c.call.mem m W) (writes : ∀ w ∈ W, LocalWrite c depth w) :
    ErrnoOk c.E m c.tp ∧ BytesKept c.call.mem m c.keep ∧ HeapFrameW c.H (ownWrites c depth) c.call.mem m H' ∧
      (∀ k ∈ c.keep, (∀ r ∈ H'.regions, NumDisjoint (keepRange k) r.range) ∧ Readable m k.1 (max 1 k.2)) ∧
      BytesKept c.call.mem m c.H.allocs := by
  have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have wr (w : Range) (hw : w ∈ W) : Writable c.E.code c.call.mem w.1 w.2 := by
    rcases writes w hw with sub | sub | h
    · exact hp.stack.2.2.sub sub.1 sub.2
    · exact hp.inv.2.1.ctxRW.2.sub sub.1 sub.2
    · obtain ⟨r,hr,rw,sub⟩ := h.region; exact (hp.inv.2.1.rw _ hr rw).2.sub sub.1 sub.2
  have cover (w : Range) (hw : w ∈ W) :
      (∃ u ∈ ownWrites c depth, Within w u) ∨ ∃ r ∈ c.H.regions++H'.regions, Within w r.range := by
    rcases writes w hw with sub | sub | h
    · exact .inl ⟨_,by simp [ownWrites,scratch],sub⟩
    · exact .inl ⟨_,List.mem_cons_self,sub⟩
    · obtain ⟨r,hr,_,sub⟩ := h.region; exact .inr ⟨r,List.mem_append_left _ hr,sub⟩
  have separated (a w : Range) (hw : w∈W) (stack : NumDisjoint a (scratchBase c depth,depth))
      (ctx : NumDisjoint a (ctxAddr,ctxSize)) (heap : ∀ r ∈ c.H.regions, NumDisjoint a r.range) : NumDisjoint a w := by
    rcases writes w hw with sub | sub | h
    · exact NumDisjoint.within (same _) sub stack
    · exact NumDisjoint.within (same _) sub ctx
    · obtain ⟨r,hr,_,sub⟩ := h.region; exact NumDisjoint.within (same _) sub (heap r hr)
  have fr := HeapFrameW.of_kept kb hp.inj hp.sys.files (hp.sys.space.imp fun _ h => h.1) wr cover
  have err := hp.errno.of_kept kb hp.inj (fun w hw => by
    have ap := hp.scratchApart (c.tp,8) List.mem_cons_self
    have sub : Within (scratchBase c depth,depth) (scratchBase c depth,depth+8) := ⟨Nat.le_refl _,by dsimp; omega⟩
    exact ⟨(wr w hw).1,separated _ w hw (NumDisjoint.within (same _) sub hp.tlsApart.1) ap.1 (fun r hr => (ap.2.1 r hr).symm)⟩)
  have keep := Free.bytes_of_disjoint kb hp.inj (fun a ha => (hp.keepMapped a ha).1) (fun a ha w hw => by
    have ap := hp.keepApart a ha
    exact ⟨(wr w hw).1,separated a w hw (ap.2.2 _ (by simp [scratch])) ap.2.1 ap.1⟩)
  refine ⟨err,keep,fr,fun a ha => ⟨regions ▸ (hp.keepApartAtLeastOne a ha).1,
    kb.readable (hp.keepMappedAtLeastOne a ha)⟩,?_⟩
  apply Free.bytes_of_disjoint kb hp.inj
  · intro a ha; obtain ⟨r,hr,_,_,hi⟩ := hp.inv.1.allocsGroup a ha; exact Nat.le_trans hi (hp.inv.1.regionsLow r hr)
  · intro a ha w hw
    refine ⟨(wr w hw).1,?_⟩
    obtain ⟨r,hr,_,lo,hi⟩ := hp.inv.1.allocsGroup a ha
    have incl : Within a r.range := ⟨lo,hi⟩
    rcases writes w hw with sub | sub | h
    · exact NumDisjoint.within incl sub ((hp.scratchApart _ (by simp [scratch])).2.1 r hr)
    · exact NumDisjoint.within incl sub (hp.inv.1.regionsCtx r hr)
    · exact h.allocs a ha

theorem HeapPre.localPost {c : HeapCall} {depth H' o W request} (hp : HeapPre c c.call.args c.call.mem depth request)
    (returns : c.call.Returns o) (df : o.values[22]=c.call.args[22]) (inv : HeapInv c.E o.store H')
    (regions : H'.regions=c.H.regions) (base : H'.dataBase=c.H.dataBase)
    (cold : ColdReturn c.H H')
    (charge : Budget.CallCharge request (ProvableZdr.Llama2c.word o.values 0) c.H H')
    (kb : KeptBytes c.call.mem o.store W) (writes : ∀ w ∈ W, LocalWrite c depth w) :
    HeapPost c o H' depth request ∧ BytesKept c.call.mem o.store c.H.allocs := by
  obtain ⟨err,keep,fr,anchors,users⟩ := hp.localEffects regions kb writes
  exact ⟨⟨returns,inv,hp.inj.of_space kb.space,err,keep,⟨fr.mappings,fr.bytes,fr.files,fr.kernel⟩,
    hp.sys.of_kept kb,base,anchors,df ▸ hp.df,charge,cold⟩,users⟩

end ProvableZdr.Mallocng
