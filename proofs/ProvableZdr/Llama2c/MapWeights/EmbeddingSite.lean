import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.Through
import ProvableZdr.Llama2c.MapWeights.EmbeddingNull

/-! # The embedding malloc (block 4), its installation and the dequantization loop

The calling block installs the tokens scale pointer and the tokens descriptor. A null result
stops at the loop's first MOVSS. Otherwise block 5 installs the embedding pointer and the loop
dequantizes all 131,072,000 values before the query-descriptor malloc. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Spec.Llama2c Img.Fn.memory_map_weights

abbrev Filled (p : Plan) (ptr : BitVec 64) (m : KernelData) : Prop :=
  Embedding.Filled p.outer.mem m (qAddr p.map .tokens 0) (scaleAddr p.map .tokens 0) ptr Embedding.size

/-- Registers and contents at the query-descriptor malloc (block 8). -/
structure AtQuery (p : Plan) (tok emb : Grant) (H : HeapState) (v : Regs) (m : KernelData) : Prop where
  live : Live p [tok,emb] H m
  kindT : tok.alloc=.descriptor .tokens
  kindE : emb.alloc=.embedding
  saves : Content p [tok,emb] [savesRange p] (Saves p) m
  rms : Fact p [tok,emb] (word p.outer.args 7+16) 64 (p.map+256) m
  ffn : Fact p [tok,emb] (word p.outer.args 7+24) 64 (p.map+524544) m
  final : Fact p [tok,emb] (word p.outer.args 7+88) 64 (p.map+1048832) m
  tokQ : Fact p [tok,emb] tok.ptr 64 (qAddr p.map .tokens 0) m
  tokS : Fact p [tok,emb] (tok.ptr+8) 64 (scaleAddr p.map .tokens 0) m
  objTok : Fact p [tok,emb] (word p.outer.args 7) 64 tok.ptr m
  objEmb : Fact p [tok,emb] (word p.outer.args 7+8) 64 emb.ptr m
  filled : Content p [tok,emb] [(emb.ptr,4*Embedding.size)] (Filled p emb.ptr) m
  dimAt : Fact p [tok,emb] (p.outer.rsp-136) 32 4096 m
  headAt : Fact p [tok,emb] (p.outer.rsp-120) 32 128 m
  configAt : Fact p [tok,emb] (p.outer.rsp-112) 64 (word p.outer.args 6) m
  sharedAt : Fact p [tok,emb] (p.outer.rsp-92) 32 0 m
  headsAt : Fact p [tok,emb] (p.outer.rsp-80) 32 32 m
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  layers : word v 15=32
  heads : word v 6=32
  cursor : word v 14=qAddr p.map .query 0
  gs : word v 5=64
  r13 : word v 13=131072000
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

theorem queryStart (map : BitVec 64) :
    scaleAddr map .tokens 0+cbwSpec 64 (idivResult (cwdSpec ((131072000 : BitVec 64).setWidth 32)++
      (131072000 : BitVec 64).setWidth 32) ((64 : BitVec 64).setWidth 32)).fst <<< 2=qAddr map .query 0 := by
  have c : cbwSpec 64 (idivResult (cwdSpec ((131072000 : BitVec 64).setWidth 32)++
      (131072000 : BitVec 64).setWidth 32) ((64 : BitVec 64).setWidth 32)).fst <<< 2=8192000 := by decide
  have t1 : Weight.tensor .tokens 0=1065216 := by decide
  have t2 : Weight.tensor .query 0=140329216 := by decide
  have v1 : Weight.values .tokens=131072000 := by decide
  rw [c]; unfold scaleAddr qAddr; rw [t1,t2,v1]; bv_omega

theorem ckptBound : 1065216+131072000+4*2048000≤ckptLen := by decide

section
variable {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData} (r : Ready p) (lv : Live p g H m)
include r lv
set_option linter.unusedSectionVars false

/-- A reader range is apart from every live allocation. -/
theorem Live.keepAlloc {k : Range} (hk : k∈keep p) {a : Range} (ha : a∈H.allocs) : NumDisjoint k a := by
  obtain ⟨reg,hreg,_,lo,hi⟩ := lv.heap.inv.1.allocsGroup _ ha
  have d := keepRange_apart ((lv.heap.keepOff k (List.mem_append_left _ hk)).1 reg hreg)
  exact NumDisjoint.within (withinSelf _) ⟨lo,hi⟩ d

/-- The object is writable after any internal call, whatever its result. -/
theorem objAfter {o : Out} (perms : Permissions p.env p.outer.mem o.store) :
    Writable Img.image.code o.store (word p.outer.args 7) 104 := by
  have wr : Writable p.env.code p.outer.mem (word p.outer.args 7) 104 := by rw [r.code]; exact r.object
  have h := perms.writable (r.foreignOf r.objectInFrame) wr
  rw [r.code] at h; exact h

end

theorem mapBound {p} (r : Ready p) : p.map.toNat+ckptLen≤2^47 := r.mapping.1

/-- Checkpoint bytes kept from the reader's store give the same samples. -/
theorem samplesKept {p : Plan} {m : KernelData} (r : Ready p) (h : BytesKept p.outer.mem m [(p.map,ckptLen)])
    {i : Nat} (hi : i<Embedding.size) :
    Embedding.sample m (qAddr p.map .tokens 0) (scaleAddr p.map .tokens 0) i=
      Embedding.sample p.outer.mem (qAddr p.map .tokens 0) (scaleAddr p.map .tokens 0) i := by
  have mb := mapBound r
  have cb := ckptBound
  have q0 : (qAddr p.map .tokens 0).toNat=p.map.toNat+1065216 := by
    have t : Weight.tensor .tokens 0=1065216 := by decide
    unfold qAddr; rw [t]; goal_omega
  have s0 : (scaleAddr p.map .tokens 0).toNat=p.map.toNat+1065216+131072000 := by
    have v1 : Weight.values .tokens=131072000 := by decide
    unfold scaleAddr; rw [v1,BitVec.toNat_add,q0]; simp only [BitVec.toNat_ofNat]; omega
  change i<131072000 at hi
  have qb : (qAddr p.map .tokens 0).toNat+131072000≤Memory.userLimit := by
    unfold Memory.userLimit; rw [q0]; omega
  have sb : (scaleAddr p.map .tokens 0).toNat+8192000≤Memory.userLimit := by
    unfold Memory.userLimit; rw [s0]; omega
  have bi := toNat_add_ofNat qb hi
  have si := toNat_add_ofNat (i:=4*(i/64)) sb (by omega)
  unfold Embedding.sample
  have bound : p.map.toNat+ckptLen≤Memory.userLimit := mb
  have w1 : Within (Embedding.byteAt (qAddr p.map .tokens 0) i,8/8) (p.map,ckptLen) := by
    unfold Embedding.byteAt; constructor <;> dsimp only <;> rw [bi,q0] <;> omega
  have w2 : Within (Embedding.scalarAt (scaleAddr p.map .tokens 0) (i/64),32/8) (p.map,ckptLen) := by
    unfold Embedding.scalarAt; constructor <;> dsimp only <;> rw [si,s0] <;> omega
  rw [stableWord (memLoad p.outer.mem (Embedding.byteAt (qAddr p.map .tokens 0) i) 8) bound w1 _ _ rfl h,
    stableWord (memLoad p.outer.mem (Embedding.scalarAt (scaleAddr p.map .tokens 0) (i/64)) 32) bound w2 _ _ rfl h]

theorem AtEmbedding.callRoom {p tok H v m} (at_ : AtEmbedding p tok H v m) (r : Ready p) :
    Allocation.Room .embedding v m := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  obtain ⟨tg,tsep⟩ := lv.grantGeo r (e:=tok) List.mem_cons_self
  have tb : tok.alloc.bytes=16 := by rw [at_.kind]; rfl
  rw [tb] at tg tsep
  have desc := at_.desc
  have tokW : Writable Img.image.code m tok.ptr 16 := by
    have acc := (FileHeap.allocationAccess lv.heap.inv (lv.owns r (e:=tok) List.mem_cons_self)).2
    rw [r.code,tb] at acc; exact acc
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [desc]; exact tokW.sub (by goal_omega) (by goal_omega)
  · rw [at_.count,at_.gs]; decide
  · rw [obj]; exact lv.object.sub (by goal_omega) (by goal_omega)
  · rw [sp,show p.outer.rsp-136+48=p.outer.rsp-BitVec.ofNat 64 88 by bv_omega]; exact win.writeAt (by decide) (by decide)
  · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact win.writeAt (by decide) (by decide)

/-- The embedding RET either reaches the null MOVSS or initializes all
    131,072,000 entries and the query descriptor's call block. -/
theorem AtEmbedding.siteAndLanding {p tok H v m} (r : Ready p) (at_ : AtEmbedding p tok H v m) :
    SiteInputs p [tok] H .embedding v m (Allocation.all.drop 2) ∧
    SiteLanding p [tok] H .embedding v m (11+12*Embedding.size) 8 (b8 π) (AtQuery p tok) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  obtain ⟨tg,tsep⟩ := lv.grantGeo r (e:=tok) List.mem_cons_self
  have tb : tok.alloc.bytes=16 := by rw [at_.kind]; rfl
  rw [tb] at tg tsep
  have desc := at_.desc
  have tokW : Writable Img.image.code m tok.ptr 16 := by
    have acc := (FileHeap.allocationAccess lv.heap.inv (lv.owns r (e:=tok) List.mem_cons_self)).2
    rw [r.code,tb] at acc; exact acc
  have room := at_.callRoom r
  have W1 : Allocation.embedding.writes v++[(word v 4-8,8)]=
      [(tok.ptr+8,8),(word p.outer.args 7,8),(p.outer.rsp-136+48,8),(p.outer.rsp-136-8,8)] := by
    simp only [Allocation.writes,desc,obj,sp]; rfl
  have pieces : ∀ x∈Allocation.embedding.writes v++[(word v 4-8,8)], Piece p [tok] x := by
    rw [W1]; intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold Piece
    rcases hx with rfl|rfl|rfl|rfl
    · right; right; exact ⟨tok,List.mem_cons_self,by rw [tb]; goal_omega⟩
    · right; left; goal_omega
    · left; goal_omega
    · left; goal_omega
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have order : [tok].map Grant.alloc++Allocation.embedding::Allocation.all.drop 2=Allocation.all := by
    rw [List.map_cons,at_.kind]; rfl
  refine ⟨⟨lv,room,at_.bytes,pieces,sp,fs,at_.df,order⟩,?_⟩
  intro s w o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [sp] at r4; rw [obj] at r12; rw [at_.controls] at ctl
  rw [at_.quant] at r3; rw [at_.gs] at r5; rw [at_.complete] at r13; rw [at_.layers] at r15
  rw [at_.scale,at_.count,at_.gs,queryStart] at r14
  -- the calling block's stores
  have pushedLv := lv.stores r (Allocation.pushFrame .embedding v m) pieces
  have Pdef : Allocation.pushed .embedding v m=memStore (memStore (memStore (memStore m (tok.ptr+8)
      (scaleAddr p.map .tokens 0)) (word p.outer.args 7) tok.ptr) (p.outer.rsp-136+48) (scaleAddr p.map .tokens 0))
      (p.outer.rsp-136-8) (π.pc code 53) := by
    unfold Allocation.pushed Allocation.prepared; rw [desc,obj,sp,at_.scale]; rfl
  have injP : AllInjective (Allocation.pushed .embedding v m) := pushedLv.heap.window.injective
  rw [Pdef] at injP
  have injP1 := injOf injP
  have injP2 := injOf injP1
  have injP3 := injOf injP2
  have tokSP : Fact p [tok] (tok.ptr+8) 64 (scaleAddr p.map .tokens 0) (Allocation.pushed .embedding v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inr ⟨tok,List.mem_cons_self,by rw [tb]; goal_omega⟩))
    rw [Pdef,loadApart _ injP1 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ injP2 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ injP3 (by goal_omega) (by goal_omega) (by goal_omega),
      loadSame _ (by decide) (by decide) (tokW.sub (by goal_omega) (by goal_omega))]
  have objTokP : Fact p [tok] (word p.outer.args 7) 64 tok.ptr (Allocation.pushed .embedding v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
    rw [Pdef,loadApart _ injP1 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ injP2 (by goal_omega) (by goal_omega) (by goal_omega),
      loadSame _ (by decide) (by decide) ((writable_memStore_iff _).mpr (lv.object.sub (by goal_omega) (by goal_omega)))]
  have scaleP : Fact p [tok] (p.outer.rsp-136+48) 64 (scaleAddr p.map .tokens 0) (Allocation.pushed .embedding v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ injP1 (by goal_omega) (by goal_omega) (by goal_omega),loadSame _ (by decide) (by decide)]
    exact (writable_memStore_iff _).mpr ((writable_memStore_iff _).mpr (show p.outer.rsp-136+48=p.outer.rsp-BitVec.ofNat 64 88
      by bv_omega ▸ win.writeAt (by decide) (by decide)))
  -- facts at the return of the call, on both outcomes
  have atRet : ∀ {F : List Range} {C : KernelData → Prop}, Content p [tok] F C m →
      (∀ x∈F, ∀ y∈[(tok.ptr+8,8),(word p.outer.args 7,8),(p.outer.rsp-136+48,8),(p.outer.rsp-136-8,8)], NumDisjoint x y) →
      Content p ([tok]++[⟨.embedding,word o.values 0,rs⟩]) F C o.store := by
    intro F C h a1
    exact (h.stores r lv (Allocation.pushFrame _ v m) pieces (W1 ▸ a1)).call r pushedLv out.keptCall out.keptAllocs
  have elemR := atRet at_.elements (by apart_all)
  have scaleR := scaleP.call r pushedLv out.keptCall out.keptAllocs (e:=⟨.embedding,word o.values 0,rs⟩)
  have headsR := atRet at_.headsAt (by apart_all)
  have winR := out.window
  have objR := objAfter r lv out.perms
  have seed : Token.EmbeddingSeed o.values o.store (qAddr p.map .tokens 0) (scaleAddr p.map .tokens 0) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,r3,r5,r13,?_⟩
    · rw [r4,show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]; exact winR.readAt (by decide) (by omega)
    · rw [r4,show p.outer.rsp-136+8=p.outer.rsp-128 by bv_omega]; exact elemR.1
    · rw [r4,show p.outer.rsp-136+48=p.outer.rsp-BitVec.ofNat 64 88 by bv_omega]; exact winR.readAt (by decide) (by omega)
    · rw [r4]; exact scaleR.1
    · rw [r4,show p.outer.rsp-136+56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]; exact winR.readAt (by decide) (by omega)
    · rw [r12]; exact objR.sub (by goal_omega) (by goal_omega)
    · exact (congrArg Prod.snd ctl).trans r.control
  obtain ⟨w7,start,cur7,kept57,heads6⟩ := Token.embeddingStartWithPrefixes seed s
  have mb := mapBound r
  have cb := ckptBound
  have q0 : (qAddr p.map .tokens 0).toNat=p.map.toNat+1065216 := by
    have t : Weight.tensor .tokens 0=1065216 := by decide
    unfold qAddr; rw [t]; goal_omega
  have s0 : (scaleAddr p.map .tokens 0).toNat=p.map.toNat+1065216+131072000 := by
    have v1 : Weight.values .tokens=131072000 := by decide
    unfold scaleAddr; rw [v1,BitVec.toNat_add,q0]; simp only [BitVec.toNat_ofNat]; omega
  have mapMem : (p.map,ckptLen)∈callKeep p := List.mem_append_left _ (by simp [keep])
  by_cases z : word o.values 0=0
  · -- the first MOVSS faults on a null embedding
    have cur0 : Embedding.Cursor w7 (qAddr p.map .tokens 0) (scaleAddr p.map .tokens 0) 0 0 := by
      rw [z] at cur7; exact cur7
    have mapR := out.keepMapped _ mapMem
    rw [Nat.max_eq_right (by dsimp only; decide)] at mapR
    have readQ : Readable (Token.installed o.values o.store) (qAddr p.map .tokens 0) 1 :=
      (readable_memStore_iff _).mpr (mapR.sub (by dsimp only; rw [q0]; omega) (by dsimp only; rw [q0]; omega))
    have readS : Readable (Token.installed o.values o.store) (scaleAddr p.map .tokens 0) 4 :=
      (readable_memStore_iff _).mpr (mapR.sub (by dsimp only; rw [s0]; omega) (by dsimp only; rw [s0]; omega))
    have hole : (Memory.space (Token.installed o.values o.store)).mappingAt? 0=none := by
      unfold Token.installed; rw [space_memStore]; exact out.perms.zero.trans r.nullPage
    obtain ⟨u,steps8,pc,stack,store,inside,name,stuck,regs⟩ := Embedding.nullStore cur0 readQ readS hole s
    have faultPath := MapperSteps.ofBlockPrefix lookup rfl steps8 (Nat.le_refl 8)
      (by change 8 ≤ max 1 (((ir π).counts 7).length-0); decide)
    obtain ⟨b,installed⟩ := memStore_kernel_eq o.store (word o.values 12+8) (word o.values 0)
    exact .inl ⟨z,u,(start.trans faultPath).mono (by decide),
      ⟨⟨b,store.trans installed⟩,pc,stack,store ▸ hole,stuck,regs,inside,name⟩⟩
  · let emb : Grant := ⟨.embedding,word o.values 0,rs⟩
    have lv5 : Live p [tok,emb] H' o.store := out.live z
    have eb : emb.alloc.bytes=524288000 := show Allocation.bytes .embedding=524288000 by decide
    have es : 4*Embedding.size=524288000 := by decide
    obtain ⟨eg,esep⟩ := lv5.grantGeo r (e:=emb) (by simp)
    rw [eb] at eg esep
    change (word o.values 0).toNat+524288000≤_ at eg
    change (word o.values 0).toNat+524288000≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at esep
    have te : tok.ptr.toNat+16≤(word o.values 0).toNat ∨ (word o.values 0).toNat+524288000≤tok.ptr.toNat := by
      have pw := Calloc.allocs_disjoint lv5.heap.inv
      rw [lv5.allocs,show allocated p [tok,emb]=(emb.ptr,emb.alloc.bytes)::(tok.ptr,tok.alloc.bytes)::p.initial.allocs from rfl,
        eb,tb] at pw
      have d := (List.pairwise_cons.mp pw).1 _ List.mem_cons_self
      change (word o.values 0).toNat+524288000≤tok.ptr.toNat ∨ tok.ptr.toNat+16≤(word o.values 0).toNat at d
      omega
    have fr7 : KeptBytes o.store (Token.installed o.values o.store) [(word o.values 12+8,64/8)] := KeptBytes.store _ _ _
    have pieces7 : ∀ x∈[(word o.values 12+8,64/8)], Piece p [tok,emb] x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx; right; left; rw [r12]; goal_omega
    have lv7 := lv5.stores r fr7 pieces7
    have mapR := lv7.heap.keepMapped _ mapMem
    rw [Nat.max_eq_right (by dsimp only; decide)] at mapR
    obtain ⟨readQ,readS⟩ := mappedPointers (f:=.tokens) (i:=0) mapR (by decide)
    have embOwn := lv7.owns r (e:=emb) (by simp)
    have embW := (FileHeap.allocationAccess lv7.heap.inv embOwn).2
    rw [r.code,eb] at embW
    rw [←es] at embW
    have keepE := lv7.keepAlloc r (k:=(p.map,ckptLen)) (by simp [keep]) embOwn
    rw [eb,←es] at keepE
    have room : Embedding.Room (Token.installed o.values o.store) (qAddr p.map .tokens 0) (scaleAddr p.map .tokens 0)
        (word o.values 0) :=
      ⟨readQ,readS,embW,NumDisjoint.within (show Within (qAddr p.map .tokens 0,131072000) (p.map,ckptLen) from
          ⟨by dsimp only; rw [q0]; omega,by dsimp only; rw [q0]; omega⟩) (withinSelf _) keepE,
        NumDisjoint.within (show Within (scaleAddr p.map .tokens 0,4*(131072000/64)) (p.map,ckptLen) from
          ⟨by dsimp only; rw [s0]; omega,by dsimp only; rw [s0]; omega⟩) (withinSelf _) keepE,lv7.heap.window.injective⟩
    obtain ⟨w8,k8,loop,cur8,fill,fr8,kept78⟩ := Embedding.allWithPrefixes cur7 room s
    have pieces8 : ∀ x∈[(word o.values 0,4*Embedding.size)], Piece p [tok,emb] x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx; right; right
      refine ⟨emb,by simp,?_⟩
      rw [eb,←es]; exact withinSelf _
    have lv8 := lv7.stores r fr8 pieces8
    have fr78 := fr7.trans fr8
    have pieces78 : ∀ x∈[(word o.values 12+8,64/8)]++[(word o.values 0,4*Embedding.size)], Piece p [tok,emb] x := by
      intro x hx; rcases List.mem_append.mp hx with a|b
      · exact pieces7 x a
      · exact pieces8 x b
    have W78 : [(word o.values 12+8,64/8)]++[(word o.values 0,4*Embedding.size)]=
        [(word p.outer.args 7+8,8),(word o.values 0,524288000)] := by rw [r12,es]; rfl
    have move : ∀ {F : List Range} {C : KernelData → Prop}, Content p [tok] F C m →
        (∀ x∈F, ∀ y∈[(tok.ptr+8,8),(word p.outer.args 7,8),(p.outer.rsp-136+48,8),(p.outer.rsp-136-8,8)], NumDisjoint x y) →
        (∀ x∈F, ∀ y∈[(word p.outer.args 7+8,8),(word o.values 0,524288000)], NumDisjoint x y) →
        Content p [tok,emb] F C k8 := by
      intro F C h a1 a2
      exact h.across r lv pieces (W1 ▸ a1) out z fr78 pieces78 (W78 ▸ a2)
    have moveP : ∀ {F : List Range} {C : KernelData → Prop}, Content p [tok] F C (Allocation.pushed .embedding v m) →
        (∀ x∈F, ∀ y∈[(word p.outer.args 7+8,8),(word o.values 0,524288000)], NumDisjoint x y) →
        Content p [tok,emb] F C k8 := by
      intro F C h a2
      exact h.afterCall r pushedLv rfl out z fr78 pieces78 (W78 ▸ a2)
    have savesM := move at_.saves (by apart_all) (by apart_all)
    have rmsM := move at_.rms (by apart_all) (by apart_all)
    have ffnM := move at_.ffn (by apart_all) (by apart_all)
    have finalM := move at_.final (by apart_all) (by apart_all)
    have tokQM := move at_.tokQ (by apart_all) (by apart_all)
    have dimM := move at_.dimAt (by apart_all) (by apart_all)
    have headM := move at_.headAt (by apart_all) (by apart_all)
    have configM := move at_.configAt (by apart_all) (by apart_all)
    have sharedM := move at_.sharedAt (by apart_all) (by apart_all)
    have headsM := move at_.headsAt (by apart_all) (by apart_all)
    have tokSM := moveP tokSP (by apart_all)
    have objTokM := moveP objTokP (by apart_all)
    have objEmb : Fact p [tok,emb] (word p.outer.args 7+8) 64 emb.ptr k8 := by
      have at7 : Fact p [tok,emb] (word p.outer.args 7+8) 64 emb.ptr (Token.installed o.values o.store) := by
        refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
        unfold Token.installed; rw [r12]
        exact loadSame _ (by decide) (by decide) (objR.sub (by goal_omega) (by goal_omega))
      exact at7.stores r lv7 fr8 pieces8 (by apart_all)
    have filled : Content p [tok,emb] [(emb.ptr,4*Embedding.size)] (Filled p emb.ptr) k8 := by
      have stable : Stable [(emb.ptr,4*Embedding.size)] (Filled p emb.ptr) := by
        intro a b h kept j hj
        have hj' : j<131072000 := hj
        have e := keptLoad kept List.mem_cons_self (off:=4*j) (bits:=32) (by rw [es]; omega)
        exact e.trans (h j hj)
      have mapKept : BytesKept p.outer.mem (Token.installed o.values o.store) [(p.map,ckptLen)] :=
        keptMono lv7.frame (fun x hx => by obtain rfl := List.mem_singleton.mp hx; simp [keep])
      refine ⟨fun j hj => (fill j hj).trans (samplesKept r mapKept hj),stable,?_⟩
      intro x hx; obtain rfl := List.mem_singleton.mp hx; right; right
      refine ⟨emb,by simp,?_⟩
      rw [eb,←es]; exact withinSelf _
    have heads8 : word w8 6=32 := by
      rw [show word w8 6=word w7 6 from congrArg (Value.get 64) (kept78.get 6 (by decide) (by decide)),heads6]
      have h7 := (headsR.stores r lv5 fr7 pieces7 (by rw [r12]; apart_all)).1
      unfold Token.installed at h7 ⊢
      rw [r4,show p.outer.rsp-136+56=p.outer.rsp-80 by bv_omega,h7]; decide
    have k8v (i : Nat) (h1 : i∉[0,1,2,19,23,39]) (h2 : i∉[1,2,6,7,8,19,20,21]) (hi : i<Reg.count) : w8[i]=o.values[i] :=
      (kept78.get i hi h1).trans (kept57.get i hi h2)
    refine .inr ⟨w8,k8,start.trans loop,?_⟩
    exact ⟨lv8,at_.kind,rfl,savesM,rmsM,ffnM,finalM,tokQM,tokSM,objTokM,objEmb,filled,
      dimM,headM,configM,sharedM,headsM,
      (congrArg (Value.get 64) (k8v 4 (by decide) (by decide) (by decide))).trans r4,
      (congrArg (Value.get 64) (k8v 12 (by decide) (by decide) (by decide))).trans r12,
      (congrArg (Value.get 64) (k8v 15 (by decide) (by decide) (by decide))).trans r15,heads8,
      (congrArg (Value.get 64) (k8v 14 (by decide) (by decide) (by decide))).trans r14,cur8.groupSize,cur8.count,
      by rw [k8v 22 (by decide) (by decide) (by decide)]; exact out.df,
      Prod.ext ((congrArg (Value.get 64) (k8v 53 (by decide) (by decide) (by decide))).trans (congrArg Prod.fst ctl))
        (cur8.control.trans r.control.symm)⟩

/-- The embedding call, its null fault and the dequantization loop. -/
theorem embeddingSite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {tok : Grant} {H : HeapState} {v : Regs} {m : KernelData} (at_ : AtEmbedding p tok H v m) {n : Nat}
    (next : ∀ emb H' v' m', AtQuery p tok emb H' v' m' → Walk LL p s obs base n [tok,emb] (block 8 (b8 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((11+(12*Embedding.size+n))+1)))
      [tok] (block 4 (b4 π) v m s) := by
  obtain ⟨site,span⟩ := at_.siteAndLanding r
  simpa only [Nat.add_assoc,Allocation.callLabel,Allocation.callBody] using site.walkLanding span r mallocA obs base next

end ProvableZdr.Llama2c.MapWeights
