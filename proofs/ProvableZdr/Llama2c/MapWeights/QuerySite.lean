import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.Built
import ProvableZdr.Llama2c.MapWeights.Branches

/-! # The query-descriptor malloc (block 8) and its table (blocks 9–11)

The calling block spills the query tensor size. A null result faults at the table's
first store. Otherwise the 32 query descriptors are written before the key malloc. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

/-- The content of the first two grants and the five object slots. -/
def EarlyC (p : Plan) (tok emb : Grant) (m : KernelData) : Prop :=
  (((((((Saves p m ∧ Holds (word p.outer.args 7+16) 64 (p.map+256) m) ∧ Holds (word p.outer.args 7+24) 64 (p.map+524544) m) ∧
    Holds (word p.outer.args 7+88) 64 (p.map+1048832) m) ∧ Holds (word p.outer.args 7) 64 tok.ptr m) ∧
    Holds (word p.outer.args 7+8) 64 emb.ptr m) ∧ Holds tok.ptr 64 (qAddr p.map .tokens 0) m) ∧
    Holds (tok.ptr+8) 64 (scaleAddr p.map .tokens 0) m) ∧ Filled p emb.ptr m

def earlySlots : List Nat := [16,24,88,0,8]

theorem AtQuery.built {p tok emb H v m} (r : Ready p) (at_ : AtQuery p tok emb H v m) :
    Built p [tok,emb] [tok,emb] earlySlots (EarlyC p tok emb) m := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have objB := lv.objBound r
  have slotOld (off : Nat) (mem : off∈earlySlots) (m8 : off%8=0) (lim : off+8≤104) {a : BitVec 64} {n : Nat}
      (w : Within (a,n) (objSlot p off)) : Old p [tok,emb] earlySlots (a,n) := .inr (.inl ⟨off,mem,m8,lim,w⟩)
  have e0 := lv.objSlotNat r (off:=0) (by decide)
  have tb : tok.alloc.bytes=16 := by rw [at_.kindT]; rfl
  have eb : emb.alloc.bytes=4*Embedding.size := by rw [at_.kindE]; rfl
  have c := ((((((((at_.saves.add at_.rms.1 at_.rms.2.1 at_.rms.2.2).add at_.ffn.1 at_.ffn.2.1 at_.ffn.2.2).add
    at_.final.1 at_.final.2.1 at_.final.2.2).add at_.objTok.1 at_.objTok.2.1 at_.objTok.2.2).add at_.objEmb.1
    at_.objEmb.2.1 at_.objEmb.2.2).add at_.tokQ.1 at_.tokQ.2.1 at_.tokQ.2.2).add at_.tokS.1 at_.tokS.2.1
    at_.tokS.2.2).add at_.filled.1 at_.filled.2.1 at_.filled.2.2)
  refine ⟨fun e he => he,_,c,?_⟩
  · intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (withinSelf _)
    · exact slotOld 16 (by decide) (by decide) (by decide) (withinSelf _)
    · exact slotOld 24 (by decide) (by decide) (by decide) (withinSelf _)
    · exact slotOld 88 (by decide) (by decide) (by decide) (withinSelf _)
    · refine slotOld 0 (by decide) (by decide) (by decide) ?_
      unfold Within objSlot; dsimp only; rw [e0]; omega
    · exact slotOld 8 (by decide) (by decide) (by decide) (withinSelf _)
    · refine .inr (.inr ⟨tok,List.mem_cons_self,?_⟩); rw [tb]; exact ⟨Nat.le_refl _,by dsimp only; omega⟩
    · refine .inr (.inr ⟨tok,List.mem_cons_self,?_⟩); rw [tb]
      obtain ⟨tg,_⟩ := lv.grantGeo r (e:=tok) List.mem_cons_self
      rw [tb] at tg
      have e8 : (tok.ptr+8).toNat=tok.ptr.toNat+8 := toNat_add_ofNat (n:=16) (by unfold Memory.userLimit; omega) (by decide)
      exact ⟨by dsimp only; rw [e8]; omega,by dsimp only; rw [e8]; omega⟩
    · refine .inr (.inr ⟨emb,by simp,?_⟩); rw [eb]; exact withinSelf _

theorem Descriptors.stable (map desc : BitVec 64) (f : Weight) (n : Nat) :
    Stable [(desc,16*n)] (fun m => Descriptors m map desc f n) := by
  intro a b h kept
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · have e := keptLoad kept List.mem_cons_self (off:=16*i) (bits:=64) (by omega)
    exact e.trans (h.quant i hi)
  · have e := keptLoad kept List.mem_cons_self (off:=16*i+8) (bits:=64) (by omega)
    have eq : slot desc i+8=desc+BitVec.ofNat 64 (16*i+8) := by
      unfold slot; rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl
    have hs := h.scale i hi
    rw [eq] at hs ⊢
    exact e.trans hs

/-- Registers and contents at the key-descriptor malloc (block 12). -/
structure AtKey (p : Plan) (g : List Grant) (C : KernelData → Prop) (qd : Grant) (H : HeapState) (v : Regs)
    (m : KernelData) : Prop where
  live : Live p g H m
  grants : g.map Grant.alloc=[.descriptor .tokens,.embedding,.descriptor .query]
  member : qd∈g
  built : Built p g g earlySlots C m
  configAt : Fact p g (p.outer.rsp-112) 64 (word p.outer.args 6) m
  sharedAt : Fact p g (p.outer.rsp-92) 32 0 m
  dimAt : Fact p g (p.outer.rsp-136) 32 4096 m
  headAt : Fact p g (p.outer.rsp-120) 32 128 m
  desc : word v 7=qd.ptr
  bytes : word v 3=512
  count : word v 6=BitVec.ofNat 64 Weight.query.values
  stride : word v 8=BitVec.ofNat 64 Weight.query.tensorBytes
  cursor : word v 14=qAddr p.map .query 0
  layers : word v 15=32
  gs : word v 5=64
  r13 : word v 13=131072000
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

/-- Native admission and the two possible paths after its physical first RET. -/
theorem AtQuery.siteAndLanding {p : Plan} (r : Ready p)
    {tok emb : Grant} {H : HeapState} {v : Regs} {m : KernelData} (at_ : AtQuery p tok emb H v m) :
    SiteInputs p [tok,emb] H (.descriptor .query) v m (Allocation.all.drop 3) ∧
    SiteLanding p [tok,emb] H (.descriptor .query) v m 245 12 (b12 π)
      (fun qd => AtKey p [tok,emb,qd] (fun m => EarlyC p tok emb m ∧ Descriptors m p.map qd.ptr .query 32)
      qd) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have win := lv.heap.window
  have built := at_.built r
  have room : Allocation.Room (.descriptor .query) v m := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp,show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]; exact win.readAt (by decide) (by omega)
    · rw [sp]; exact win.readAt (k:=136) (by decide) (by omega)
    · rw [sp,show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]; exact win.writeAt (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact win.writeAt (by decide) (by decide)
  have W1 : (Allocation.descriptor .query).writes v++[(word v 4-8,8)]=[(p.outer.rsp-136+8,4),(p.outer.rsp-136-8,8)] := by
    simp only [Allocation.writes,sp]; rfl
  have fresh1 : ∀ x∈(Allocation.descriptor .query).writes v++[(word v 4-8,8)], Fresh p [tok,emb] [tok,emb] earlySlots x := by
    rw [W1]; intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> exact .inl (by goal_omega)
  have pieces : ∀ x∈(Allocation.descriptor .query).writes v++[(word v 4-8,8)], Piece p [tok,emb] x :=
    fun x hx => (fresh1 x hx).piece r lv
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have order : [tok,emb].map Grant.alloc++Allocation.descriptor .query::Allocation.all.drop 3=Allocation.all := by
    rw [List.map_cons,List.map_cons,List.map_nil,at_.kindT,at_.kindE]; rfl
  refine ⟨⟨lv,room,at_.layers,pieces,sp,fs,at_.df,order⟩,?_⟩
  intro s w o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [sp] at r4; rw [at_.obj] at r12; rw [at_.controls] at ctl
  rw [at_.layers] at r3 r15; rw [at_.gs] at r5; rw [at_.cursor] at r14
  have r3' : word o.values 3=512 := by rw [r3]; decide
  -- the query tensor size spilled by the calling block
  have pushedLv := lv.stores r (Allocation.pushFrame (.descriptor .query) v m) pieces
  have injP : AllInjective (Allocation.pushed (.descriptor .query) v m) := pushedLv.heap.window.injective
  have spillP : Fact p [tok,emb] (p.outer.rsp-128) 32 16777216 (Allocation.pushed (.descriptor .query) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    unfold Allocation.pushed at injP ⊢
    rw [sp,loadApart _ (injOf injP) (by goal_omega) (by goal_omega) (by goal_omega)]
    unfold Allocation.prepared
    rw [sp,show p.outer.rsp-128=p.outer.rsp-136+8 by bv_omega,loadSame _ (by decide) (by decide)]
    · rw [show p.outer.rsp-136+16=p.outer.rsp-120 by bv_omega,at_.headAt.1,at_.dimAt.1,at_.heads]; decide
    · rw [show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]; exact win.writeAt (by decide) (by decide)
  have spillR := spillP.call r pushedLv out.keptCall out.keptAllocs (e:=⟨.descriptor .query,word o.values 0,rs⟩)
  have reload : Readable o.store (word o.values 4+8) 4 := by
    rw [r4,show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]; exact out.window.readAt (by decide) (by omega)
  obtain ⟨w10,branch,w7eq,w6eq,kept910⟩ := queryBranchWithPrefixes s r15 reload
  have k910 (i : Nat) (hi : i<Reg.count) (h : i∉[6,7,19,20,21]) : word w10 i hi=word o.values i hi :=
    congrArg (Value.get 64) (kept910.get i hi h)
  have seed : Family.Seed .query w10 o.store (word o.values 0) p.map := by
    refine ⟨w7eq,(k910 3 (by decide) (by decide)).trans r3',(k910 14 (by decide) (by decide)).trans r14,?_,?_,
      fun n hn => nomatch hn⟩
    · change word w10 6=_; rw [w6eq,r4,show p.outer.rsp-136+8=p.outer.rsp-128 by bv_omega,spillR.1]; decide
    · change (word w10 5).setWidth 32=64; rw [k910 5 (by decide) (by decide),r5]; decide
  have access : word o.values 0≠0 → Writable Img.image.code o.store (word o.values 0) 512 := by
    intro nz
    have acc := (FileHeap.allocationAccess (out.live nz).heap.inv
      ((out.live nz).owns r (e:=⟨.descriptor .query,word o.values 0,rs⟩) (by simp))).2
    rw [r.code] at acc; exact acc
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  rcases Family.dispatchWithPrefixes seed access out.window.injective page s with
    ⟨z,u,span,stuck⟩|⟨nz,w12,out12,span,cur12,descs,fr12,kept1012,_⟩
  · exact .inl ⟨z,u,(branch.trans span).mono (by decide),stuck⟩
  · let qd : Grant := ⟨.descriptor .query,word o.values 0,rs⟩
    have lv9 : Live p [tok,emb,qd] H' o.store := out.live nz
    have qb : qd.alloc.bytes=512 := rfl
    obtain ⟨qg,qsep⟩ := lv9.grantGeo r (e:=qd) (by simp)
    rw [qb] at qg qsep
    change (word o.values 0).toNat+512≤_ at qg
    change (word o.values 0).toNat+512≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at qsep
    have notOld : qd∉[tok,emb] := by
      intro h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h
      · have := congrArg Grant.alloc h; rw [at_.kindT] at this; exact nomatch this
      · have := congrArg Grant.alloc h; rw [at_.kindE] at this; exact nomatch this
    have fresh12 : ∀ x∈[(word o.values 0,512)], Fresh p [tok,emb,qd] [tok,emb] earlySlots x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx; exact .inr (.inr ⟨qd,by simp,notOld,withinSelf _⟩)
    have lv12 := lv9.stores r fr12 (fun x hx => (fresh12 x hx).piece r lv9)
    have built12 := ((built.stores r lv (Allocation.pushFrame _ v m) fresh1).call r pushedLv out.keptCall out.keptAllocs
      (e:=qd)).stores r lv9 fr12 fresh12
    have descC : Content p [tok,emb,qd] [(qd.ptr,16*32)] (fun m => Descriptors m p.map qd.ptr .query 32) out12 :=
      ⟨descs,Descriptors.stable _ _ _ _,fun x hx => by
        obtain rfl := List.mem_singleton.mp hx; right; right; exact ⟨qd,by simp,withinSelf _⟩⟩
    have builtK := built12.add descC (sealed':=[tok,emb,qd]) (slots':=earlySlots) (fun e he => he)
      (fun e he => List.mem_append_left _ he) (fun o h => h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inr ⟨qd,by simp,withinSelf _⟩))
    have move : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p [tok,emb] a bits val m →
        (∀ y∈[(p.outer.rsp-136+8,4),(p.outer.rsp-136-8,8)], NumDisjoint (a,bits/8) y) →
        NumDisjoint (a,bits/8) (word o.values 0,512) → Fact p [tok,emb,qd] a bits val out12 := by
      intro a bits val h a1 a2
      exact h.across r lv pieces (by rw [W1]; intro x hx; obtain rfl := List.mem_singleton.mp hx; exact a1)
        out nz fr12 (fun x hx => (fresh12 x hx).piece r lv9)
        (by intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact a2)
    have configK := move at_.configAt (by apart_all) (by goal_omega)
    have sharedK := move at_.sharedAt (by apart_all) (by goal_omega)
    have dimK := move at_.dimAt (by apart_all) (by goal_omega)
    have headK := move at_.headAt (by apart_all) (by goal_omega)
    have k1012 (i : Nat) (hi : i<Reg.count) (h : i∉[0,1,2,8,10]++[0,1,2,19]) : word w12 i hi=word w10 i hi :=
      congrArg (Value.get 64) (kept1012.get i hi h)
    have atk : AtKey p [tok,emb,qd] (fun m => EarlyC p tok emb m ∧ Descriptors m p.map qd.ptr .query 32) qd H' w12 out12 := by
      refine ⟨lv12,by simp [at_.kindT,at_.kindE,qd],by simp,builtK,configK,sharedK,dimK,headK,
        (k1012 7 (by decide) (by decide)).trans w7eq,
        ((k1012 3 (by decide) (by decide)).trans (k910 3 (by decide) (by decide))).trans r3',
        cur12.count,cur12.stride,
        ((k1012 14 (by decide) (by decide)).trans (k910 14 (by decide) (by decide))).trans r14,
        ((k1012 15 (by decide) (by decide)).trans (k910 15 (by decide) (by decide))).trans r15,
        ((k1012 5 (by decide) (by decide)).trans (k910 5 (by decide) (by decide))).trans r5,
        (((k1012 13 (by decide) (by decide)).trans (k910 13 (by decide) (by decide))).trans r13).trans at_.r13,
        ((k1012 4 (by decide) (by decide)).trans (k910 4 (by decide) (by decide))).trans r4,
        ((k1012 12 (by decide) (by decide)).trans (k910 12 (by decide) (by decide))).trans r12,?_,?_⟩
      · rw [kept1012.get 22 (by decide) (by decide),kept910.get 22 (by decide) (by decide)]; exact out.df
      · exact ((savedControls_of_kept kept1012 (by decide) (by decide)).trans
          (savedControls_of_kept kept910 (by decide) (by decide))).trans ctl
    exact .inr ⟨w12,out12,branch.trans span,atk⟩

theorem AtQuery.siteInputs {p : Plan} (r : Ready p)
    {tok emb : Grant} {H : HeapState} {v : Regs} {m : KernelData} (at_ : AtQuery p tok emb H v m) :
    SiteInputs p [tok,emb] H (.descriptor .query) v m (Allocation.all.drop 3) :=
  (at_.siteAndLanding r).1

/-- The query call, its null fault and the query table. -/
theorem querySite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {tok emb : Grant} {H : HeapState} {v : Regs} {m : KernelData} (at_ : AtQuery p tok emb H v m) {n : Nat}
    (next : ∀ qd H' v' m', AtKey p [tok,emb,qd] (fun m => EarlyC p tok emb m ∧ Descriptors m p.map qd.ptr .query 32)
      qd H' v' m' → Walk LL p s obs base n [tok,emb,qd] (block 12 (b12 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((245+n)+1)))
      [tok,emb] (block 8 (b8 π) v m s) :=
  (at_.siteInputs r).walkLanding (at_.siteAndLanding r).2 r mallocA obs base next

end ProvableZdr.Llama2c.MapWeights
