import ProvableZdr.Mallocng.Public.Dedicated
import ProvableZdr.Mallocng.Public.MapFrame
import ProvableZdr.Llama2c.Musl.Stdio.VectorLayout

namespace ProvableZdr.Mallocng.Malloc.Public
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Call Range NumDisjoint)
open ProvableZdr.Llama2c.StackWords (slot)

theorem stack_ext_ctx {c} (hp : HeapPre c c.call.args c.call.mem) :
    NumDisjoint (scratchBase c,stackScratch+8) (ctxAddr,ctxSize) := by
  have lo := (hp.scratchApart (scratchBase c,stackScratch) (by simp [scratch])).1
  have hi := (hp.scratchApart (c.call.rsp,8) (by simp)).1
  have addr : (scratchBase c).toNat=c.call.rsp.toNat-stackScratch := ProvableZdr.Llama2c.rsp_sub_toNat hp.stack.1
  have depth := hp.stack.1
  unfold NumDisjoint at *; dsimp only at *; unfold ctxSize at *; omega

private theorem outsideWrite {a b : Range} {x} (disj : NumDisjoint a b) (hit : InRange a x) : ¬InRange b x := by
  unfold NumDisjoint at disj; unfold InRange at *; omega

/-- Transport the caller's heap, stack and protected bytes over a metadata call.
Returned regions cover each input region, including a split metadata reserve. -/
theorem caller_meta_return {c d o J} (edge : Nat) (low : 48≤edge) (high : edge+amDepth≤stackScratch)
    (hp : HeapPre c c.call.args c.call.mem)
    (env : d.E=c.E) (tp : d.tp=c.tp) (keep : d.keep=metaKeep c)
    (sp : d.call.rsp=c.call.rsp-BitVec.ofNat 64 edge)
    (caller : CallerMemory c d.call.mem d.H) (am : AmPost d o J) (postFrame : MetaCallerFrame d o J) :
    CallerMemory c o.store J ∧ ∀ {k n : Nat}, k≤edge → n/8≤k+8 →
      memLoad o.store (c.call.rsp-BitVec.ofNat 64 k) n=memLoad d.call.mem (c.call.rsp-BitVec.ofNat 64 k) n := by
  have mem := caller.toMemoryState
  have cap : edge≤stackScratch := Nat.le_trans (Nat.le_add_right _ _) high
  let changed := fun x => ∃ r∈d.H.regions++J.regions, InRange r.range x
  have off {x} (h : ¬changed x) : OffHeap d.H J x := fun r hr hit => h ⟨r,hr,hit⟩
  have cm : CallMem d.call.mem o.store changed (amWrites d) :=
    ⟨fun x h => am.frame.mappings x (off h),fun x lo h => am.frame.bytes x lo (off h),am.frame.files,am.frame.kernel⟩
  have depth := hp.stack.1
  have addr {k : Nat} (hk : k≤stackScratch) : (c.call.rsp-BitVec.ofNat 64 k).toNat=c.call.rsp.toNat-k :=
    ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hk depth)
  have floor : (scratchBase c).toNat=c.call.rsp.toNat-stackScratch := addr (Nat.le_refl _)
  have metaFloor : amScratchBase d=c.call.rsp-BitVec.ofNat 64 (edge+amDepth) := by
    rw [amScratchBase,sp,BitVec.sub_sub,BitVec.ofNat_add]
  have inner : Within (amScratchBase d,amDepth) (scratchBase c,stackScratch) := by
    rw [metaFloor]; exact stack_within hp (Nat.le_add_left _ _) high
  have same (w : Range) : Within w w := ⟨Nat.le_refl _,Nat.le_refl _⟩
  let full : Range := (scratchBase c,stackScratch+8)
  have read : Readable d.call.mem full.1 full.2 := ProvableZdr.Llama2c.Musl.Stdio.VectorLayout.joinRead caller.read
    (show Readable d.call.mem c.call.rsp 8 by simpa [slot] using mem.saves.rd 0) (by change (scratchBase c).toNat+stackScratch=_; omega)
  have stk := postFrame.protectedRanges full (by rw [keep]; simp [full,metaKeep]) (by dsimp [full]; omega) read
    (fun r hr => (caller.stackRegions r hr).symm)
  have tls := postFrame.protectedRanges (c.tp,8) (by rw [keep]; simp [metaKeep]) (by change 0<8; decide) mem.errno.1 caller.tlsRegions
  have err := postFrame.protectedRanges (errnoAddr c.tp,4) (by rw [keep]; simp [metaKeep]) (by change 0<4; decide) mem.errno.2.2.1 caller.errnoRegions
  have skip {w : Range} (left : ∀ r∈d.H.regions, NumDisjoint w r.range)
      (right : ∀ r∈J.regions, NumDisjoint w r.range) {x} (hit : InRange w x) : ¬changed x := by
    rintro ⟨r,hr,inside⟩
    exact outsideWrite ((List.mem_append.mp hr).elim (left r) (right r)) hit inside
  have stkSafe {x} (hit : InRange full x) := skip (fun r hr => (caller.stackRegions r hr).symm) stk hit
  have liftHit {a b : Range} {x} (sub : Within a b) (ha : InRange a x) : InRange b x :=
    ⟨Nat.le_trans sub.1 ha.1,Nat.lt_of_lt_of_le ha.2 sub.2⟩
  have hit {a : BitVec 64} {n i : Nat} (hi : i<n) : InRange (a,n) (a.toNat+i) :=
    ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
  have ext {k n : Nat} (hk : k≤edge) (hn : n≤k+8) : Within (c.call.rsp-BitVec.ofNat 64 k,n) full := by
    change (scratchBase c).toNat≤_ ∧ _≤(scratchBase c).toNat+(stackScratch+8)
    rw [floor,addr (Nat.le_trans hk cap)]
    unfold stackScratch at *; omega
  have load {k n : Nat} (hk : k≤edge) (size : n/8≤k+8) :
      memLoad o.store (c.call.rsp-BitVec.ofNat 64 k) n=memLoad d.call.mem (c.call.rsp-BitVec.ofNat 64 k) n := by
    have sub := ext hk size
    have lo := Nat.le_trans sub.2 read.1
    apply AM.cm_load cm lo (fun i hi => stkSafe (liftHit sub (hit hi)))
    intro i hi w hw
    have h := liftHit sub (hit hi)
    simp only [amWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact outsideWrite (stack_ext_ctx hp) h
    · rw [tp]; exact outsideWrite hp.tlsApart.2.symm h
    · change ¬InRange (amScratchBase d,amDepth) _
      rw [metaFloor]
      have aEnd := addr high
      have ak := addr (Nat.le_trans hk cap)
      unfold InRange; dsimp only; rw [aEnd,ak]; omega
  have subStack : Within (scratchBase c,stackScratch) full := ⟨Nat.le_refl _,by dsimp [full]; omega⟩
  have read' := AM.cm_readable cm read (fun i hi => stkSafe (hit hi))
  have write := AM.writable_through cm caller.write (fun i hi => stkSafe (liftHit subStack (hit hi))) (by
    intro b hb; rintro ⟨r,hr,h⟩
    rcases List.mem_append.mp hr with hr|hr
    · exact mem.inv.1.regionsCode _ hr b (hp.code ▸ hb) h
    · exact am.inv.1.regionsCode _ hr b (env ▸ hp.code ▸ hb) h)
  have owns {w} (hw : w∈amWrites d) : ∃ b∈ownWrites c, Within w b := by
    simp only [amWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨_,List.mem_cons_self,same _⟩
    · rw [tp]; exact ⟨_,by simp [ownWrites,scratch],same _⟩
    · exact ⟨_,by simp [ownWrites,scratch],inner⟩
  have cover (r : Region) (hr : r∈d.H.regions) (x : Nat) (hit : InRange r.range x) :
      ∃ t∈c.H.regions++J.regions, InRange t.range x := by
    obtain ⟨t,inside,hx⟩ := am.coverage r hr x hit
    exact ⟨t,List.mem_append_right _ inside,hx⟩
  have frame := mem.frame.then_call cm (by
    rintro x ⟨r,hr,hit⟩
    rcases List.mem_append.mp hr with old|new_
    · exact cover r old x hit
    · exact ⟨r,List.mem_append_right _ new_,hit⟩)
    (by intro w hw x hx; obtain ⟨b,hb,sub⟩ := owns hw; exact .inl ⟨b,hb,liftHit sub hx⟩)
    cover
  have newKeep (a : Range) (ha : a∈c.keep) := postFrame.protectedRanges (keepRange a)
    (by rw [keep]; exact List.mem_append_right _ (List.mem_map_of_mem ha)) (by change 0<max 1 a.2; omega)
    (mem.anchors a ha).2 (mem.anchors a ha).1
  have anchors (a : Range) (ha : a∈c.keep) := AM.cm_readable cm (mem.anchors a ha).2
    (fun i hi => skip (mem.anchors a ha).1 (newKeep a ha) (hit hi))
  have kept : BytesKept d.call.mem o.store c.keep := by
    intro a ha i hi
    have sax := ProvableZdr.Llama2c.Basic.Space.offset_toNat (hp.keepMapped a ha).1 hi
    have h := hit (a:=a.1) hi
    apply cm.bytes _ (by rw [sax]; have := (hp.keepMapped a ha).1; omega)
    · rw [sax]; exact skip (fun r hr => keepRange_apart ((mem.anchors a ha).1 r hr))
        (fun r hr => keepRange_apart (newKeep a ha r hr)) h
    · intro w hw; obtain ⟨b,hb,sub⟩ := owns hw
      have apart := (List.mem_cons.mp hb).elim (fun e => e ▸ (hp.keepApart a ha).2.1) ((hp.keepApart a ha).2.2 b)
      rw [sax]; exact outsideWrite (NumDisjoint.within (same _) sub apart) h
  have saves : AllocSlot.SavedWords c.call o.store := by
    have sub (i : Fin 7) : Within (slot c.call i,8) full := ext (by have := i.isLt; omega) (by omega)
    exact ⟨fun i => read'.sub (sub i).1 (sub i).2, fun i =>
      (load (k:=8*i.val) (n:=64) (by have := i.isLt; omega) (by omega)).trans (mem.saves.val i)⟩
  refine ⟨⟨⟨env ▸ am.inv,am.inj,tp ▸ env ▸ am.errno,am.sys,frame,fun a ha i hi => (kept a ha i hi).trans (mem.keep a ha i hi),?_,
    (show J.allocs=d.H.allocs by simp only [HeapState.allocs,am.rel.slots]).trans mem.allocs,
    am.dataBase.trans mem.base,fun a ha => ⟨newKeep a ha,anchors a ha⟩,saves⟩,
    read'.sub subStack.1 subStack.2,
      write,fun r hr => (stk r hr).symm,tls,err⟩,load⟩
  intro a ha i hi
  exact (postFrame.live a (mem.allocs ▸ ha) i hi).trans (mem.users a ha i hi)

end ProvableZdr.Mallocng.Malloc.Public
