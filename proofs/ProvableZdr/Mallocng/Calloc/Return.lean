import ProvableZdr.Mallocng.Calloc.Malloc

/-! Compose the nested allocator's frame with the prologue and the subsequent clearing stores. -/

namespace ProvableZdr.Mallocng.Calloc

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords

set_option maxRecDepth 8192

theorem initial_frame {c u o J} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (site : MallocSite c u) (post : HeapPost (inner c u) o J) :
    HeapFrameW c.H (ownWrites c callocScratch) c.call.mem o.store J ∧
      BytesKept c.call.mem (pushed c.call mallocPC) c.keep ∧ BytesKept c.call.mem (pushed c.call mallocPC) c.H.allocs := by
  obtain ⟨W,kb,slots⟩ := entry_saves hp mallocPC
  have sub w (hw : w ∈ W) : Within w (scratchBase c callocScratch,callocScratch) := by
    obtain ⟨i,nz,rfl⟩ := slots w hw; exact slot_sub hp i nz
  have wr (w : Range) (hw : w ∈ W) := hp.stack.2.2.sub (sub w hw).1 (sub w hw).2
  have fr := HeapFrameW.of_kept (H := c.H) (H' := J) (W := ownWrites c callocScratch) kb hp.inj hp.sys.files
    (hp.sys.space.imp fun _ h => h.1) wr (fun w hw => .inl ⟨_,by simp [ownWrites,scratch],sub w hw⟩)
  have both (a) (ha : a ∈ ownWrites (inner c u)) : ∃ b ∈ ownWrites c callocScratch, Within a b := by
    have bot := calloc_malloc_scratchBase (outer := c) (inner := inner c u) site.sp
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_,List.mem_cons_self,Nat.le_refl _,Nat.le_refl _⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_,by simp [ownWrites,scratch,inner,child],Nat.le_refl _,Nat.le_refl _⟩
    obtain rfl := List.mem_singleton.mp ha; rw [bot]
    exact ⟨(scratchBase c callocScratch,callocScratch),by simp [ownWrites,scratch],Nat.le_refl _,Nat.add_le_add_left (by decide : stackScratch ≤ callocScratch) _⟩
  refine ⟨⟨fun x hx => (post.frame.mappings x hx).trans (fr.mappings x hx),fun x lo off safe => ?_,
    ⟨post.frame.files.1.trans fr.files.1,fun p hp i hi => (post.frame.files.2 p (fr.files.1 ▸ hp) i hi).trans
      (fr.files.2 p hp i hi)⟩,fr.kernel.trans post.frame.kernel⟩,?_,?_⟩
  · apply Eq.trans _ (fr.bytes x lo off safe)
    apply post.frame.bytes x lo off
    intro a ha hit; obtain ⟨b,hb,lo,hi⟩ := both a ha
    exact safe b hb ⟨Nat.le_trans lo hit.1,Nat.lt_of_lt_of_le hit.2 hi⟩
  · apply Free.bytes_of_disjoint kb hp.inj (fun a ha => (hp.keepMapped a ha).1)
    exact fun a ha w hw => ⟨(wr w hw).1,NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ (sub w hw)
      ((hp.keepApart a ha).2.2 _ (by simp [scratch]))⟩
  · apply Free.bytes_of_disjoint kb hp.inj
    · intro a ha; obtain ⟨r,hr,_,_,hi⟩ := hp.inv.1.allocsGroup a ha; exact Nat.le_trans hi (hp.inv.1.regionsLow r hr)
    · intro a ha w hw; obtain ⟨r,hr,_,lo,hi⟩ := hp.inv.1.allocsGroup a ha
      exact ⟨(wr w hw).1,NumDisjoint.within ⟨lo,hi⟩ (sub w hw) ((hp.scratchApart _ (by simp [scratch])).2.1 r hr)⟩

/-- All subsequent stores are either the call instruction's return word, or in the new allocation. -/
def TailWrite (c : HeapCall) (p : BitVec 64) (n : Nat) (w : Range) : Prop :=
  w = (calleeSP c.call,8) ∨ p ≠ 0 ∧ Within w (p,n)

theorem malloc_post {c u o final J rs Rule W} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call)))
    (site : MallocSite c u) (fits : count c.call < 2^64) (trace : HeapTrace (inner c u).call.mem.current Rule rs)
    (post : HeapPost (inner c u) o J) (users : BytesKept (inner c u).call.mem o.store c.H.allocs)
    (result : (word o.values 0 = 0 ∧ J.allocs = c.H.allocs) ∨ NewAlloc c.E o.store c.H J (word o.values 0) (count c.call))
    (kb : KeptBytes o.store final.store W) (writes : ∀ w ∈ W, TailWrite c (word o.values 0) (count c.call) w)
    (back : c.call.Returns final) (ax : word final.values 0 = word o.values 0) (df : final.values[22].get 1 = 0) :
    (callocSpec Rule).post c final rs := by
  let P := (word o.values 0,count c.call)
  have refl (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have sup := slot_sub hp 4 (by decide)
  have old (a) (ha : a ∈ c.keep) : a ∈ (inner c u).keep := List.mem_cons_of_mem _ (List.mem_append_right _ ha)
  have retOff := (post.keepAfter _ (saved_mem c u 4)).1
  have tpOff := (post.keepAfter (c.tp,8) List.mem_cons_self).1
  have success (nz : word o.values 0 ≠ 0) := result.resolve_left (fun h => nz h.1)
  have live (nz : word o.values 0 ≠ 0) : P ∈ J.allocs := (success nz).2.1 ▸ List.mem_cons_self
  have zone (nz : word o.values 0 ≠ 0) : ∃ r ∈ J.regions, Within P r.range := by
    obtain ⟨r,hr,_,lo,hi⟩ := post.inv.1.allocsGroup P (live nz); exact ⟨r,hr,lo,hi⟩
  have wr (w : Range) (hw : w ∈ W) : Writable c.E.code o.store w.1 w.2 := by
    rcases writes w hw with rfl | ⟨nz,i⟩
    · rw [hp.code]; exact child_writable hp post
    · exact (success nz).2.2.2.sub i.1 i.2
  have sf := hp.scratchApart (scratchBase c callocScratch,callocScratch) (by simp [scratch])
  have fields (f : Field) (hf : f ∈ J.fields) (w : Range) (hw : w ∈ W) : NumDisjoint f.range w := by
    rcases writes w hw with rfl | ⟨nz,i⟩
    · exact post.inv.1.layout.apart_fields (fun a ha => NumDisjoint.within (refl _) sup (sf.2.2 a ha))
        (NumDisjoint.within (refl _) sup sf.1.symm) (fun r hr => (retOff r hr).symm) f hf
    · exact NumDisjoint.within (refl _) i (post.inv.1.allocsApart P (live nz) f hf).symm
  have inv : HeapInv c.E final.store J := ⟨post.inv.1,post.inv.2.1.frame post.inj kb
    (fun w hw => ⟨(wr w hw).1,fun f hf => fields f hf w hw⟩),post.inv.2.2.of_kept kb⟩
  have err := post.errno.of_kept kb post.inj (fun w hw => by
    refine ⟨(wr w hw).1,?_⟩
    rcases writes w hw with rfl | ⟨nz,i⟩
    · exact NumDisjoint.within (refl _) (outer_sub hp 4) hp.tlsApart.1
    · obtain ⟨r,hr,sub⟩ := zone nz; exact NumDisjoint.within (refl _) (i.trans sub) (tpOff r hr))
  obtain ⟨fr,initialKeep,initialUsers⟩ := initial_frame hp site post
  have frame := fr.then_kept kb post.inj post.sys.files (post.sys.space.imp fun _ h => h.1) wr (fun w hw => by
    rcases writes w hw with rfl | ⟨nz,i⟩
    · exact .inl ⟨_,by simp [ownWrites,scratch],sup⟩
    · obtain ⟨r,hr,sub⟩ := zone nz; exact .inr ⟨r,List.mem_append_right _ hr,i.trans sub⟩)
  have keep := Free.bytes_of_disjoint kb post.inj (fun a ha => ((post.keepAfter _ (old a ha)).2).1) (fun a ha w hw => by
    refine ⟨(wr w hw).1,?_⟩; rcases writes w hw with rfl | ⟨nz,i⟩
    · exact NumDisjoint.within (refl _) sup ((hp.keepApart a ha).2.2 _ (by simp [scratch]))
    · obtain ⟨r,hr,sub⟩ := zone nz; exact NumDisjoint.within (refl _) (i.trans sub) ((post.keepAfter _ (old a ha)).1 r hr))
  have bytes : BytesKept o.store final.store c.H.allocs := by
    apply Free.bytes_of_disjoint kb post.inj
    · intro a ha; obtain ⟨r,hr,_,_,hi⟩ := hp.inv.1.allocsGroup a ha; exact Nat.le_trans hi (hp.inv.1.regionsLow r hr)
    · intro a ha w hw; refine ⟨(wr w hw).1,?_⟩; rcases writes w hw with rfl | ⟨nz,i⟩
      · obtain ⟨r,hr,_,lo,hi⟩ := hp.inv.1.allocsGroup a ha
        exact NumDisjoint.within ⟨lo,hi⟩ sup (sf.2.1 r hr)
      · exact NumDisjoint.within (refl _) i (new_user_apart post.inv (success nz).2.1 a ha).symm
  obtain ⟨_,k,_⟩ := entry_saves hp mallocPC; obtain ⟨b,hb⟩ := k.eq
  have cur : (inner c u).call.mem.current = c.call.mem.current := by change (pushed c.call mallocPC).current = _; rw [hb]
  refine ⟨cur ▸ trace,J,⟨back,inv,post.inj.of_space kb.space,err,fun a ha i hi => (keep a ha i hi).trans
    ((post.keep a (old a ha) i hi).trans (initialKeep a ha i hi)),
    ⟨frame.mappings,frame.bytes,frame.files,frame.kernel⟩,post.sys.of_kept kb,post.dataBase,
    fun a ha => ⟨(post.keepAfterAtLeastOne _ (old a ha)).1,kb.readable (post.keepAfterAtLeastOne _ (old a ha)).2⟩,df,?charge,post.cold⟩,
    fun a ha i hi => (bytes a ha i hi).trans ((users a ha i hi).trans (initialUsers a ha i hi)),?_⟩
  case charge =>
    change Budget.CallCharge (some (count c.call)) (word final.values 0) c.H J
    rw [ax, ← site.size]
    exact post.charge
  rw [ax]; rcases result with h | ⟨nz,alloc,rd,wr⟩
  · exact .inl h
  · exact .inr ⟨fits,nz,alloc,kb.readable rd,kb.writable wr⟩

end ProvableZdr.Mallocng.Calloc
