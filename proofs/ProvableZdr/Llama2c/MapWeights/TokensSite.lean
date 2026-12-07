import ProvableZdr.Llama2c.MapWeights.First

/-! # The tokens-descriptor malloc (block 2) and its descriptor (block 3)

The calling block installs the FFN and final RMS pointers in the object. A null result
stops at block 3's quant store. Otherwise block 3 spills the element count, installs the
quant pointer and reaches the embedding malloc with its size and the tokens scale pointer. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

theorem walkAcc {α : Type} (obs : KernelState → Decision → List α) (base : List α) (g : List Grant) (e : Grant) :
    base++callsObserved obs (observed g)++callsObserved obs e.trace=base++callsObserved obs (observed (g++[e])) := by
  simp [observed,callsObserved,List.flatMap_append,List.append_assoc]

theorem savedControls_of_kept {changed : List Nat} {v w : Regs} (h : RegistersKeptBut changed v w)
    (h53 : 53∉changed) (h39 : 39∉changed) : savedControls w=savedControls v := by
  simp only [savedControls]; rw [h.get 53 (by decide) h53,h.get 39 (by decide) h39]

section
variable {p : Plan} {g : List Grant} {H : HeapState} {m : KernelData} (r : Ready p) (lv : Live p g H m)
include r lv
set_option linter.unusedSectionVars false

/-- A grant's bytes in `Nat`, apart from the reader's whole stack window. -/
theorem Live.grantGeo {e : Grant} (he : e∈g) :
    e.ptr.toNat+e.alloc.bytes≤2^47 ∧
      (e.ptr.toNat+e.alloc.bytes≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤e.ptr.toNat) := by
  have own := lv.owns r he
  have b := lv.allocBound r own
  have d := alloc_foreign lv.heap.inv own r.layout.stackForeign
  have base : (p.outer.rsp-BitVec.ofNat 64 1168).toNat=p.outer.rsp.toNat-1168 := r.window.base
  have := r.window.low
  unfold Memory.userLimit at b; unfold NumDisjoint at d; dsimp only at b d; rw [base] at d
  omega

end

/-- Registers and contents at the embedding malloc (block 4). -/
structure AtEmbedding (p : Plan) (tok : Grant) (H : HeapState) (v : Regs) (m : KernelData) : Prop where
  live : Live p [tok] H m
  kind : tok.alloc=.descriptor .tokens
  saves : Content p [tok] [savesRange p] (Saves p) m
  rms : Fact p [tok] (word p.outer.args 7+16) 64 (p.map+256) m
  ffn : Fact p [tok] (word p.outer.args 7+24) 64 (p.map+524544) m
  final : Fact p [tok] (word p.outer.args 7+88) 64 (p.map+1048832) m
  tokQ : Fact p [tok] tok.ptr 64 (qAddr p.map .tokens 0) m
  dimAt : Fact p [tok] (p.outer.rsp-136) 32 4096 m
  headAt : Fact p [tok] (p.outer.rsp-120) 32 128 m
  configAt : Fact p [tok] (p.outer.rsp-112) 64 (word p.outer.args 6) m
  sharedAt : Fact p [tok] (p.outer.rsp-92) 32 0 m
  headsAt : Fact p [tok] (p.outer.rsp-80) 32 32 m
  elements : Fact p [tok] (p.outer.rsp-128) 32 131072000 m
  bytes : word v 7=524288000
  count : word v 0=131072000
  complete : word v 13=131072000
  gs : word v 5=64
  desc : word v 6=tok.ptr
  quant : word v 3=qAddr p.map .tokens 0
  scale : word v 8=scaleAddr p.map .tokens 0
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  layers : word v 15=32
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

/-- Pairwise numeric disjointness of two concrete range lists. -/
macro "goal_omega" : tactic => `(tactic| (
  (try simp only [NumDisjoint,Within,Memory.userLimit,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,
    BitVec.ofNat_eq_ofNat,Nat.reducePow,Nat.reduceMod])
  omega))

macro "apart_all" : tactic => `(tactic| (
  simp only [List.forall_mem_cons,List.forall_mem_nil,List.forall_mem_append,List.not_mem_nil,false_implies,
    implies_true,and_true,forall_const]
  goal_omega))

theorem AtTokens.callRoom {p v m} (at_ : AtTokens p v m) (r : Ready p) :
    Allocation.Room (.descriptor .tokens) v m := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have configT := at_.config
  have win := lv.heap.window
  have cfgB := r.config.1
  have cfg := (lv.heap.keepMapped (word p.outer.args 6,28) (List.mem_append_left _ (by simp [keep]))).sub
    (b:=word p.outer.args 6+20) (k:=4) (by ranges_omega) (by ranges_omega)
  refine ⟨?_,?_,?_,?_⟩
  · rw [obj]; exact lv.object.sub (by ranges_omega) (by ranges_omega)
  · rw [configT]; exact cfg
  · rw [obj]; exact lv.object.sub (by ranges_omega) (by ranges_omega)
  · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact win.writeAt (by decide) (by decide)

/-- Resume the token malloc on its original mapper stack. A successful
    allocation reaches the embedding site; a null result reaches the fault. -/
theorem AtTokens.resume {p v m w o rs H'} (at_ : AtTokens p v m) (r : Ready p) (s : Frames)
    (out : CallOut p [] p.initial (.descriptor .tokens) v m w o rs H') :
    (word o.values 0 = 0 ∧ ∃ u, StepsN Img.image 4 (block 3 (b3 π) o.values o.store s) u ∧
      Stuck (.descriptor .tokens) s o.store u) ∨
    (∃ w4, StepsLe Img.image 9 (block 3 (b3 π) o.values o.store s)
        (block 4 (b4 π) w4 (Token.tokenStores o.values o.store) s) ∧
      AtEmbedding p ⟨.descriptor .tokens,word o.values 0,rs⟩ H' w4 (Token.tokenStores o.values o.store)) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have configT := at_.config
  have win := lv.heap.window
  have cfgB := r.config.1
  have room := at_.callRoom r
  have pieces : ∀ x∈(Allocation.descriptor .tokens).writes v++[(word v 4-8,8)], Piece p [] x := by
    intro x hx
    simp only [Allocation.writes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hx
    unfold Piece
    rcases hx with rfl|rfl|rfl
    · right; left; rw [obj]; ranges_omega
    · right; left; rw [obj]; ranges_omega
    · left; rw [sp]; ranges_omega
  have pushed := lv.stores r (Allocation.pushFrame (.descriptor .tokens) v m) pieces
  have injM := win.injective
  have cfgN : (word p.outer.args 6).toNat+28≤2^47 := cfgB
  have objN : (word p.outer.args 7).toNat=(word p.outer.args 6).toNat+32 := by rw [r.destination]; ranges_omega
  -- registers after the call
  have r3 : word o.values 3=qAddr p.map .tokens 0 := by
    rw [out.saved.1,out.callee.rbx]; simp only [Allocation.rbxOf]; rw [at_.cursor,at_.dimLayers,at_.dim]
    have c1 : cbwSpec 64 ((131072 : BitVec 64).setWidth 32) <<< 2=524288 := by decide
    have c2 : ((4096 : BitVec 64).setWidth 32).signExtend 64 <<< 2=16384 := by decide
    have t : Weight.tensor .tokens 0=1065216 := by decide
    rw [c1,c2]; unfold qAddr; rw [t]; bv_omega
  have r14 : word o.values 14=131072000 := by
    rw [out.saved.2.2.2.2.1,out.callee.r14]; simp only [Allocation.r14Of]
    rw [loadApart _ injM (by rw [configT]; ranges_omega) (by rw [obj]; ranges_omega) (by rw [configT,obj]; ranges_omega)]
    have e := keptLoad lv.frame (b:=word p.outer.args 6) (n:=28) (by simp [keep]) (off:=20) (bits:=32) (by decide)
    rw [configT]
    change ((word v 6).setWidth 32*memLoad m (word p.outer.args 6+BitVec.ofNat 64 20) 32).setWidth 64=_
    rw [e,r.fields 20 32000 (by decide),at_.dim]; decide
  have r4 : word o.values 4=p.outer.rsp-136 := out.rsp.trans sp
  have r12 : word o.values 12=word p.outer.args 7 := (out.saved.2.2.1.trans out.args.object).trans obj
  have r15 : word o.values 15=32 := (out.saved.2.2.2.2.2.1.trans out.callee.r15).trans at_.layers
  have ctl : savedControls o.values=savedControls p.outer.args :=
    (out.saved.2.2.2.2.2.2.trans out.args.controls).trans at_.controls
  -- block 3
  have gsR : Readable o.store 0x417324 4 :=
    out.perms.readable ⟨(0x416fa0,0x1220),r.layout.dataSeg,by decide,by decide⟩ r.gs.1
  have gsV : memLoad o.store 0x417324 32=64 := by
    have sub : ∀ x∈[((0x417324 : BitVec 64),4)], x∈keep p := by intro x hx; obtain rfl := List.mem_singleton.mp hx; simp [keep]
    have kept := keptTrans (keptMono pushed.frame sub) (keptMono out.keptCall (fun x hx => List.mem_append_left _ (sub x hx)))
    exact stableWord (64 : BitVec 32) (by decide) ⟨Nat.le_refl _,Nat.le_refl _⟩ _ _ r.gs.2 kept
  have wrO (k n : Nat) (hk : k≤1168) (hn : n≤k) := out.window.writeAt (k:=k) (n:=n) hk hn
  have spill : Writable Img.image.code o.store (word o.values 4+8) 4 := by
    rw [r4,show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]; exact wrO 128 4 (by decide) (by decide)
  have save : Writable Img.image.code o.store (word o.values 4+32) 8 := by
    rw [r4,show p.outer.rsp-136+32=p.outer.rsp-BitVec.ofNat 64 104 by bv_omega]; exact wrO 104 8 (by decide) (by decide)
  have access : word o.values 0≠0 → Writable Img.image.code o.store (word o.values 0) 8 := by
    intro nz
    have lv3 := out.live nz
    have own := lv3.owns r (e:=⟨.descriptor .tokens,word o.values 0,rs⟩) (by simp)
    have acc := (FileHeap.allocationAccess lv3.heap.inv own).2
    rw [r.code] at acc; exact acc.sub (Nat.le_refl _) (Nat.add_le_add_left (show 8≤16 by decide) _)
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  rcases Token.dispatch s gsR gsV r14 r3 spill save access page with ⟨z,u,path,stuck⟩|⟨nz,w4,⟨k,hk,steps⟩,args4⟩
  · exact .inl ⟨z,u,path,stuck⟩
  · let tok : Grant := ⟨.descriptor .tokens,word o.values 0,rs⟩
    have lv3 : Live p [tok] H' o.store := out.live nz
    obtain ⟨tg,tsep⟩ := lv3.grantGeo r (e:=tok) List.mem_cons_self
    change (word o.values 0).toNat+16≤_ at tg
    change (word o.values 0).toNat+16≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at tsep
    have fr4 : KeptBytes o.store (Token.tokenStores o.values o.store)
        ([(word o.values 4+8,32/8)]++[(word o.values 0,64/8)]++[(word o.values 4+32,64/8)]) :=
      ((KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _)
    have pieces4 : ∀ x∈[(word o.values 4+8,32/8)]++[(word o.values 0,64/8)]++[(word o.values 4+32,64/8)], Piece p [tok] x := by
      intro x hx
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hx
      unfold Piece
      rcases hx with rfl|rfl|rfl
      · left; rw [r4]; ranges_omega
      · right; right; exact ⟨tok,List.mem_cons_self,Nat.le_refl _,show (word o.values 0).toNat+8≤(word o.values 0).toNat+16 by omega⟩
      · left; rw [r4]; ranges_omega
    have lv4 := lv3.stores r fr4 pieces4
    have W1 : (Allocation.descriptor .tokens).writes v++[(word v 4-8,8)]=
        [(word p.outer.args 7+24,8),(word p.outer.args 7+88,8),(p.outer.rsp-136-8,8)] := by
      simp only [Allocation.writes,obj,sp]; rfl
    have W4 : [(word o.values 4+8,32/8)]++[(word o.values 0,64/8)]++[(word o.values 4+32,64/8)]=
        [(p.outer.rsp-136+8,4),(word o.values 0,8),(p.outer.rsp-136+32,8)] := by simp only [r4]; rfl
    -- moving facts from the pushed store, then from the calling block, to block 4
    have moveP : ∀ {F : List Range} {C : KernelData → Prop}, Content p [] F C (Allocation.pushed (.descriptor .tokens) v m) →
        (∀ x∈F, ∀ w∈[(p.outer.rsp-136+8,4),(word o.values 0,8),(p.outer.rsp-136+32,8)], NumDisjoint x w) →
        Content p [tok] F C (Token.tokenStores o.values o.store) := by
      intro F C h a4
      exact (h.call r pushed out.keptCall out.keptAllocs (e:=tok)).stores r lv3 fr4 pieces4 (W4 ▸ a4)
    have move : ∀ {F : List Range} {C : KernelData → Prop}, Content p [] F C m →
        (∀ x∈F, ∀ w∈[(word p.outer.args 7+24,8),(word p.outer.args 7+88,8),(p.outer.rsp-136-8,8)], NumDisjoint x w) →
        (∀ x∈F, ∀ w∈[(p.outer.rsp-136+8,4),(word o.values 0,8),(p.outer.rsp-136+32,8)], NumDisjoint x w) →
        Content p [tok] F C (Token.tokenStores o.values o.store) := by
      intro F C h a1 a4
      exact moveP (h.stores r lv (Allocation.pushFrame _ v m) pieces (W1 ▸ a1)) a4
    have savesM := move at_.saves (by apart_all) (by apart_all)
    have rmsM := move at_.rms (by apart_all) (by apart_all)
    have dimM := move at_.dimAt (by apart_all) (by apart_all)
    have headM := move at_.headAt (by apart_all) (by apart_all)
    have configM := move at_.configAt (by apart_all) (by apart_all)
    have sharedM := move at_.sharedAt (by apart_all) (by apart_all)
    have headsM := move at_.headsAt (by apart_all) (by apart_all)
    -- the two RMS pointers installed by the calling block
    have Pdef : Allocation.pushed (.descriptor .tokens) v m=memStore (memStore (memStore m (word p.outer.args 7+24)
        (p.map+524544)) (word p.outer.args 7+88) (p.map+1048832)) (p.outer.rsp-136-8) (π.pc code 36) := by
      unfold Allocation.pushed; rw [Prologue.normals at_.cursor at_.dimLayers,obj,sp]; rfl
    have injP : AllInjective (Allocation.pushed (.descriptor .tokens) v m) := pushed.heap.window.injective
    rw [Pdef] at injP
    have injP1 := injOf injP
    have injP2 := injOf injP1
    have objW (off : Nat) (h : off+8≤104) : Writable Img.image.code m (word p.outer.args 7+BitVec.ofNat 64 off) 8 :=
      lv.object.sub (by goal_omega) (by goal_omega)
    have ffnP : Fact p [] (word p.outer.args 7+24) 64 (p.map+524544) (Allocation.pushed (.descriptor .tokens) v m) := by
      refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
      rw [Pdef,loadApart _ injP1 (by goal_omega) (by goal_omega) (by goal_omega),
        loadApart _ injP2 (by goal_omega) (by goal_omega) (by goal_omega),loadSame _ (by decide) (by decide) (objW 24 (by decide))]
    have finalP : Fact p [] (word p.outer.args 7+88) 64 (p.map+1048832) (Allocation.pushed (.descriptor .tokens) v m) := by
      refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
      rw [Pdef,loadApart _ injP1 (by goal_omega) (by goal_omega) (by goal_omega),loadSame _ (by decide) (by decide)]
      exact (writable_memStore_iff _).mpr (objW 88 (by decide))
    have ffnM := moveP ffnP (by apart_all)
    have finalM := moveP finalP (by apart_all)
    -- the descriptor's quant pointer and the element-count spill of block 3
    have inj4 : AllInjective (Token.tokenStores o.values o.store) := lv4.heap.window.injective
    have inj4a := injOf inj4
    have inj4b := injOf inj4a
    have tokQ : Fact p [tok] tok.ptr 64 (qAddr p.map .tokens 0) (Token.tokenStores o.values o.store) := by
      refine Fact.mk ?_ (by change (word o.values 0).toNat+8≤_; goal_omega)
        (.inr (.inr ⟨tok,List.mem_cons_self,Nat.le_refl _,show (word o.values 0).toNat+8≤(word o.values 0).toNat+16 by omega⟩))
      change memLoad (memStore (memStore (memStore o.store (word o.values 4+8) ((word o.values 14).setWidth 32))
        (word o.values 0) (word o.values 3)) (word o.values 4+32) (word o.values 0)) (word o.values 0) 64=_
      rw [loadApart _ inj4a (by goal_omega) (by rw [r4]; goal_omega) (by rw [r4]; goal_omega),
        loadSame _ (by decide) (by decide) ((writable_memStore_iff _).mpr (access nz)),r3]
    have elements : Fact p [tok] (p.outer.rsp-128) 32 131072000 (Token.tokenStores o.values o.store) := by
      refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
      change memLoad (memStore (memStore (memStore o.store (word o.values 4+8) ((word o.values 14).setWidth 32))
        (word o.values 0) (word o.values 3)) (word o.values 4+32) (word o.values 0)) (p.outer.rsp-128) 32=_
      rw [loadApart _ inj4a (by goal_omega) (by rw [r4]; goal_omega) (by rw [r4]; goal_omega),
        loadApart _ inj4b (by goal_omega) (by goal_omega) (by goal_omega),
        show p.outer.rsp-128=word o.values 4+8 by rw [r4]; bv_omega,loadSame _ (by decide) (by decide) spill,r14]
      decide
    have kept := args4.kept
    exact .inr ⟨w4,⟨k,hk,steps⟩,⟨lv4,rfl,savesM,rmsM,ffnM,finalM,tokQ,dimM,headM,configM,sharedM,headsM,elements,
      args4.bytes,args4.count,args4.complete,args4.gs,args4.desc,args4.quant,args4.scale,args4.sp.trans r4,
      args4.weights.trans r12,(congrArg (Value.get 64) (kept.get 15 (by decide) (by decide))).trans r15,
      by rw [kept.get 22 (by decide) (by decide)]; exact out.df,
      (savedControls_of_kept kept (by decide) (by decide)).trans ctl⟩⟩

theorem AtTokens.callPieces {p v m} (at_ : AtTokens p v m) (r : Ready p) :
    ∀ x∈(Allocation.descriptor .tokens).writes v++[(word v 4-8,8)], Piece p [] x := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have configT := at_.config
  have win := lv.heap.window
  have cfgB := r.config.1
  have room := at_.callRoom r
  intro x hx
  simp only [Allocation.writes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hx
  unfold Piece
  rcases hx with rfl|rfl|rfl
  · right; left; rw [obj]; ranges_omega
  · right; left; rw [obj]; ranges_omega
  · left; rw [sp]; ranges_omega

/-- Native admission and return reconstruction at the first mapper allocation. -/
theorem AtTokens.mallocAdmission {p v m w} (at_ : AtTokens p v m) (r : Ready p)
    (args : Allocation.Args (.descriptor .tokens) v w)
    (callee : Allocation.CalleeAt (.descriptor .tokens) v m w) :
    let a := Allocation.descriptor .tokens
    let c : HeapCall := ⟨a.child v w m,p.env,p.initial,p.tp,callKeep p⟩
    Allocation.allocSpec.pre c w (a.pushed v m) ∧
      ∀ o rs H', HeapTrace c.call.mem.current replyRule rs → HeapPost c o H' 720 (some a.bytes) →
        BytesKept c.call.mem o.store c.H.allocs →
        H'.allocs = (if word o.values 0=0 then c.H.allocs else (word o.values 0,a.bytes)::c.H.allocs) →
        (word o.values 0≠0 → Readable o.store (word o.values 0) a.bytes ∧ Writable c.E.code o.store (word o.values 0) a.bytes) →
        CallsTaskEntry o.store p.tid → CallOut p [] p.initial a v m w o rs H' := by
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have df : v[22].get 1=0 := by rw [at_.df]; exact r.direction
  exact MapWeights.mallocAdmission r at_.live _ v (at_.callRoom r) trivial (at_.callPieces r)
    at_.sp fs df (after := Allocation.all.tail) rfl args callee

/-- The tokens-descriptor call, its null fault and its descriptor block. -/
theorem tokensSite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {v : Regs} {m : KernelData} (at_ : AtTokens p v m) {n : Nat}
    (next : ∀ tok H v' m', AtEmbedding p tok H v' m' → Walk LL p s obs base n [tok] (block 4 (b4 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((9+n)+1))) [] (block 2 (b2 π) v m s) := by
  have lv := at_.live
  have room := at_.callRoom r
  have pieces := at_.callPieces r
  have sp := at_.sp
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have df : v[22].get 1=0 := by rw [at_.df]; exact r.direction
  apply siteGame mallocA obs _ _ r lv (.descriptor .tokens) v s (9+n) room trivial pieces sp fs df (after:=Allocation.all.tail) rfl
  intro w o rs H' out
  rcases at_.resume r s out with ⟨z,u,path,stuck⟩ | ⟨w4,⟨k,hk,steps⟩,embedding⟩
  · have task : CallsTaskEntry u.cursor.store p.tid := by
      obtain ⟨b,eq⟩ := stuck.store; rw [eq]; exact out.task.of_tasks rfl rfl
    have failedAfter := fun (loc : ExpiryLocalImage Img.image) k ex =>
      stuckInsideExpiry _ (stuck.name ▸ lookup) stuck.inside
        ((stepsN_expiredKernel loc (loc _ _ 3 _ lookup rfl) path 0 {} ⟨.monotonic,0⟩ default).2.1)
        stuck.step (k := k) ex
    have fatal : Fatal u.cursor.store p.tid := by
      obtain ⟨b,eq⟩ := stuck.store; rw [eq]; exact out.fatal.backing _
    have fin := faultEnd LL (p:=p) (s:=s) obs base (g:=[]) (a:=.descriptor .tokens) (after:=Allocation.all.tail) rfl
      (fun _ h => nomatch h) (fun _ h => nomatch h) out.trace stuck.pc stuck.operands stuck.page stuck.step task failedAfter fatal
    have acc : base++callsObserved obs (observed [])++callsObserved obs rs=
        base++callsObserved obs (observed ([]++[⟨.descriptor .tokens,0,rs⟩])) := walkAcc obs base [] ⟨_,0,rs⟩
    rw [acc]
    exact (CallsInvariant.steps (fun loc => loc "memory_map_weights" _ 3 _ lookup rfl) path fin).mono (by omega)
  · let tok : Grant := ⟨.descriptor .tokens,word o.values 0,rs⟩
    have tail := next tok H' w4 _ embedding
    have acc : base++callsObserved obs (observed [])++callsObserved obs rs=
        base++callsObserved obs (observed ([]++[tok])) := walkAcc obs base [] tok
    rw [acc]
    exact (CallsInvariant.steps (fun loc => loc "memory_map_weights" _ 3 _ lookup rfl) steps tail).mono (by omega)

end ProvableZdr.Llama2c.MapWeights
