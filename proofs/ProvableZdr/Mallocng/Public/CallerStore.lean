import ProvableZdr.Mallocng.Public.MapFrame
import ProvableZdr.Mallocng.Public.MetaFrame

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Range NumDisjoint KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot)

/-- Transfer the malloc caller frame through stores below its saved words,
to the malloc context, or to allocator-owned fields. The cutoff also gives
a byte-exact read frame for any stack word above the scratch writes. -/
theorem caller_stores {c m z H J W} (edge : Nat) (low : 48≤edge) (high : edge≤stackScratch)
    (hp : HeapPre c c.call.args c.call.mem) (caller : CallerMemory c m H) (kb : KeptBytes m z W)
    (writes : ∀ w∈W, Below c edge w ∨ Within w (ctxAddr,ctxSize) ∨ Free.MetaWrite H w)
    (inv : HeapInv c.E z J) (regions : J.regions=H.regions) (allocs : J.allocs=H.allocs) (base : J.dataBase=H.dataBase) :
    CallerMemory c z J ∧ ∀ k n : Nat, k≤edge →
      Within (c.call.rsp-BitVec.ofNat 64 k,n/8) (scratchBase c,stackScratch+8) →
      (c.call.rsp-BitVec.ofNat 64 k).toNat+n/8≤Memory.userLimit →
      memLoad z (c.call.rsp-BitVec.ofNat 64 k) n=memLoad m (c.call.rsp-BitVec.ofNat 64 k) n := by
  have mem := caller.toMemoryState
  have same (a : Range) : Within a a := ⟨Nat.le_refl _,Nat.le_refl _⟩
  have ext {a : Range} (sub : Within a (scratchBase c,stackScratch)) :
      Within a (scratchBase c,stackScratch+8) := ⟨sub.1,by have := sub.2; dsimp only at *; omega⟩
  have wr (w : Range) (hw : w∈W) : Writable image.code m w.1 w.2 := by
    rcases writes w hw with stk|ctx|field
    · exact caller.write.sub (stk.sub hp).1 (stk.sub hp).2
    · exact hp.code ▸ mem.inv.2.1.ctxRW.2.sub ctx.1 ctx.2
    · obtain ⟨r,hr,rw,sub⟩ := field.region
      exact hp.code ▸ (mem.inv.2.1.rw r hr rw).2.sub sub.1 sub.2
  have frame := mem.frame.then_kept kb mem.inj mem.sys.files (mem.sys.space.imp fun _ h => h.1) wr (by
    intro w hw
    rcases writes w hw with stk|ctx|h
    · exact .inl ⟨_,by simp [ownWrites,scratch],stk.sub hp⟩
    · exact .inl ⟨_,List.mem_cons_self,ctx⟩
    · obtain ⟨r,hr,_,sub⟩ := h.region; exact .inr ⟨r,List.mem_append_right _ hr,sub⟩)
  have err := mem.errno.of_kept kb mem.inj (by
    intro w hw; refine ⟨(wr w hw).1,?_⟩
    rcases writes w hw with stk|ctx|h
    · exact NumDisjoint.within (same _) (ext (stk.sub hp)) hp.tlsApart.1
    · exact NumDisjoint.within (same _) ctx (hp.scratchApart _ (.head _)).1
    · obtain ⟨r,hr,_,sub⟩ := h.region; exact NumDisjoint.within (same _) sub (caller.tlsRegions r hr))
  have keeps := Free.bytes_of_disjoint (A:=c.keep) kb mem.inj (fun a ha => (hp.keepMapped a ha).1) (by
    intro a ha w hw; refine ⟨(wr w hw).1,?_⟩
    rcases writes w hw with stk|ctx|h
    · exact NumDisjoint.within (same _) (stk.sub hp) ((hp.keepApart a ha).2.2 _ (by simp [scratch]))
    · exact NumDisjoint.within (same _) ctx (hp.keepApart a ha).2.1
    · obtain ⟨r,hr,_,sub⟩ := h.region
      exact NumDisjoint.within (same _) sub (keepRange_apart ((mem.anchors a ha).1 r hr)))
  have users := Free.bytes_of_disjoint (A:=H.allocs) kb mem.inj (by
    intro a ha; obtain ⟨r,hr,_,_,hi⟩ := mem.inv.1.allocsGroup a ha; exact Nat.le_trans hi (mem.inv.1.regionsLow r hr)) (by
    intro a ha w hw; refine ⟨(wr w hw).1,?_⟩
    obtain ⟨r,hr,_,lo,hi⟩ := mem.inv.1.allocsGroup a ha
    have inside : Within a r.range := ⟨lo,hi⟩
    rcases writes w hw with stk|ctx|h
    · exact NumDisjoint.within inside (ext (stk.sub hp)) (caller.stackRegions r hr)
    · exact NumDisjoint.within inside ctx (mem.inv.1.regionsCtx r hr)
    · exact h.allocs a ha)
  have depth := hp.stack.1
  have load {k n : Nat} (hk : k≤edge)
      (sub : Within (c.call.rsp-BitVec.ofNat 64 k,n/8) (scratchBase c,stackScratch+8))
      (low : (c.call.rsp-BitVec.ofNat 64 k).toNat+n/8≤Memory.userLimit) :
      memLoad z (c.call.rsp-BitVec.ofNat 64 k) n=memLoad m (c.call.rsp-BitVec.ofNat 64 k) n := by
    apply kb.load_disj mem.inj low
    intro w hw; refine ⟨(wr w hw).1,?_⟩
    rcases writes w hw with ⟨i,le,distance,loc⟩|ctx|h
    · right; change w.1.toNat+w.2≤(c.call.rsp-BitVec.ofNat 64 k).toNat
      rw [loc,ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans le depth),
        ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hk (Nat.le_trans high depth))]
      omega
    · exact NumDisjoint.within sub ctx (stack_ext_ctx hp)
    · obtain ⟨r,hr,_,sub'⟩ := h.region
      exact NumDisjoint.within sub sub' (caller.stackRegions r hr).symm
  have saves : AllocSlot.SavedWords c.call z := ⟨fun i => kb.readable (mem.saves.rd i),fun i =>
    (load (k:=8*i.val) (n:=64) (by have := i.isLt; omega) (saved_within hp i) (mem.saves.rd i).1).trans (mem.saves.val i)⟩
  have alias {x} (h : OffHeap c.H J x) : OffHeap c.H H x := by simpa only [OffHeap,regions] using h
  refine ⟨⟨⟨inv,mem.inj.of_space kb.space,err,mem.sys.of_kept kb,
    ⟨fun x hx => frame.mappings x (alias hx),fun x lo hx => frame.bytes x lo (alias hx),frame.files,frame.kernel⟩,
    fun a ha i hi => (keeps a ha i hi).trans (mem.keep a ha i hi),
    fun a ha i hi => (users a (mem.allocs ▸ ha) i hi).trans (mem.users a ha i hi),allocs.trans mem.allocs,base.trans mem.base,
    fun a ha => ⟨fun r hr => (mem.anchors a ha).1 r (regions ▸ hr),kb.readable (mem.anchors a ha).2⟩,saves⟩,
    kb.readable caller.read,kb.writable caller.write,fun r hr => caller.stackRegions r (regions ▸ hr),
      fun r hr => caller.tlsRegions r (regions ▸ hr),fun r hr => caller.errnoRegions r (regions ▸ hr)⟩,@load⟩

end ProvableZdr.Mallocng.Malloc.Public
