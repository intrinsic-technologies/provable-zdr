import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.DownSite

/-! # The up-projection malloc (block 27) and its table (blocks 28–29)

The calling block installs the down table and spills the up tensor's address. A null
result faults at the table's first store. Otherwise the 32 up descriptors are written
before the classifier branch. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

def upSlots : List Nat := 72::downSlots

/-- Registers and contents at the classifier branch (block 30). -/
structure AtCls (p : Plan) (g : List Grant) (C : KernelData → Prop) (ud : Grant) (H : HeapState) (v : Regs)
    (m : KernelData) : Prop where
  live : Live p g H m
  grants : g.map Grant.alloc=[.descriptor .tokens,.embedding,.descriptor .query,.descriptor .key,.descriptor .value,
    .descriptor .attentionOut,.descriptor .gate,.descriptor .down,.descriptor .up]
  member : ud∈g
  built : Built p g g upSlots C m
  sharedAt : Fact p g (p.outer.rsp-92) 32 0 m
  desc : word v 0=ud.ptr
  src : word v 8=qAddr p.map .up 0
  stride : word v 14=BitVec.ofNat 64 Weight.up.tensorBytes
  tail : word v 5=31*BitVec.ofNat 64 Weight.gate.tensorBytes
  r13 : word v 13=131072000
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

theorem upStart (map : BitVec 64) :
    qAddr map .down 0+BitVec.ofNat 64 Weight.down.tensorBytes+31*BitVec.ofNat 64 Weight.gate.tensorBytes=
      qAddr map .up 0 := by
  have t1 : Weight.tensor .down 0=3955048704 := by decide
  have t2 : Weight.tensor .up 0=5488066816 := by decide
  have tg : Weight.gate.tensorBytes=47906816 := by decide
  have td : Weight.down.tensorBytes=47906816 := by decide
  unfold qAddr; rw [t1,t2,tg,td]; bv_omega

/-- Native admission and the two possible paths after its physical first RET. -/
theorem AtUp.siteAndLanding {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {dd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtUp p g C dd H v m) :
    SiteInputs p g H (.descriptor .up) v m (Allocation.all.drop 9) ∧
    SiteLanding p g H (.descriptor .up) v m 240 30 (b30 π)
      (fun ud => AtCls p (g++[ud]) (fun m => (C m ∧ Holds (word p.outer.args 7+72) 64 dd.ptr m) ∧
      Descriptors m p.map ud.ptr .up 32) ud) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  have W1 : (Allocation.descriptor .up).writes v++[(word v 4-8,8)]=[(word p.outer.args 7+72,8),
      (p.outer.rsp-136,8),(p.outer.rsp-136-8,8)] := by
    simp only [Allocation.writes,sp,obj]; rfl
  have fresh1 : ∀ x∈(Allocation.descriptor .up).writes v++[(word v 4-8,8)], Fresh p g g downSlots x := by
    rw [W1]; intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact .inr (.inl ⟨72,by decide,by decide,by decide,withinSelf _⟩)
    all_goals exact .inl (by goal_omega)
  have pieces : ∀ x∈(Allocation.descriptor .up).writes v++[(word v 4-8,8)], Piece p g x :=
    fun x hx => (fresh1 x hx).piece r lv
  have pushedLv := lv.stores r (Allocation.pushFrame (.descriptor .up) v m) pieces
  have wrM (k : Nat) (hk : 8≤k) (hk' : k≤1168) : Writable Img.image.code m (p.outer.rsp-BitVec.ofNat 64 k) 8 :=
    win.writeAt hk' hk
  have room : Allocation.Room (.descriptor .up) v m := by
    refine ⟨?_,?_,?_⟩
    · rw [obj]; exact lv.object.sub (by goal_omega) (by goal_omega)
    · rw [sp]; exact wrM 136 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact wrM 144 (by decide) (by decide)
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have order : g.map Grant.alloc++Allocation.descriptor .up::Allocation.all.drop 9=Allocation.all := by
    rw [at_.grants]; rfl
  refine ⟨⟨lv,room,at_.bytes,pieces,sp,fs,at_.df,order⟩,?_⟩
  intro s w o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [sp] at r4; rw [obj] at r12; rw [at_.controls] at ctl
  rw [at_.bytes] at r3; rw [at_.tail] at r5; rw [at_.stride] at r14; rw [at_.values] at r15
  have Pdef : Allocation.pushed (.descriptor .up) v m=memStore (memStore (memStore m
      (word p.outer.args 7+72) dd.ptr) (p.outer.rsp-136) (qAddr p.map .up 0)) (p.outer.rsp-136-8) (π.pc code 254) := by
    unfold Allocation.pushed Allocation.prepared
    rw [sp,obj,at_.desc,at_.src,at_.stride,at_.tail,upStart]; rfl
  have injQ := pushedLv.heap.window.injective
  rw [Pdef] at injQ
  have q2 := injOf injQ
  have q1 := injOf q2
  have slotP : Fact p g (word p.outer.args 7+72) 64 dd.ptr (Allocation.pushed (.descriptor .up) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
    rw [Pdef,loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q1 (by goal_omega) (by goal_omega) (by goal_omega),
      loadSame _ (by decide) (by decide) (lv.object.sub (by goal_omega) (by goal_omega))]
  have srcP : Fact p g (p.outer.rsp-136) 64 (qAddr p.map .up 0) (Allocation.pushed (.descriptor .up) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff]
    exact wrM 136 (by decide) (by decide)
  let ud : Grant := ⟨.descriptor .up,word o.values 0,rs⟩
  have atR : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val (Allocation.pushed (.descriptor .up) v m) →
      Fact p (g++[ud]) a bits val o.store := fun h => h.call r pushedLv out.keptCall out.keptAllocs
  have srcR := atR srcP
  have winR := out.window
  have seed : Family.Seed .up o.values o.store (word o.values 0) p.map := by
    refine ⟨rfl,r3,?_,?_,?_,?_⟩
    · change memLoad o.store (word o.values 4) 64=_
      rw [r4,srcR.1]; rfl
    · change word o.values 15=_; rw [r15]; decide
    · change word o.values 14=_; rw [r14]; decide
    · intro k hk
      simp only [Family.reads,List.mem_cons,List.not_mem_nil,or_false] at hk
      subst hk
      rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 0=p.outer.rsp-BitVec.ofNat 64 136 by bv_omega]
      exact winR.readAt (by decide) (by omega)
  have access : word o.values 0≠0 → Writable Img.image.code o.store (word o.values 0) 512 := by
    intro nz
    have acc := (FileHeap.allocationAccess (out.live nz).heap.inv
      ((out.live nz).owns r (e:=ud) (List.mem_append_right _ List.mem_cons_self))).2
    rw [r.code] at acc; exact acc
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  rcases Family.dispatchWithPrefixes seed access winR.injective page s with
    ⟨z,u,span,stuck⟩|⟨nz,w30,out30,span,cur30,descs,fr30,kept,w₀,ex,k0⟩
  · exact .inl ⟨z,u,span.mono (by decide),stuck⟩
  · have lv28 : Live p (g++[ud]) H' o.store := out.live nz
    obtain ⟨kg,ksep⟩ := lv28.grantGeo r (e:=ud) (List.mem_append_right _ List.mem_cons_self)
    change (word o.values 0).toNat+512≤_ at kg
    change (word o.values 0).toNat+512≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at ksep
    have notOld : ud∉g := by
      intro h; have := List.mem_map_of_mem (f:=Grant.alloc) h; rw [at_.grants] at this; simp [ud] at this
    have fresh30 : ∀ x∈[(word o.values 0,512)], Fresh p (g++[ud]) g upSlots x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx
      exact .inr (.inr ⟨ud,List.mem_append_right _ List.mem_cons_self,notOld,withinSelf _⟩)
    have pieces30 : ∀ x∈[(word o.values 0,512)], Piece p (g++[ud]) x := fun x hx => (fresh30 x hx).piece r lv28
    have lv30 := lv28.stores r fr30 pieces30
    have builtR := (at_.built.stores r lv (Allocation.pushFrame _ v m) fresh1).call r pushedLv out.keptCall
      out.keptAllocs (e:=ud)
    have builtS := builtR.add (atR slotP) (sealed':=g) (slots':=upSlots) (fun e he => List.mem_append_left _ he)
      (fun e he => he) (fun o h => List.mem_cons_of_mem _ h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inl ⟨72,by decide,by decide,by decide,withinSelf _⟩))
    have built30 := builtS.stores r lv28 fr30 fresh30
    have descC : Content p (g++[ud]) [(ud.ptr,16*32)] (fun m => Descriptors m p.map ud.ptr .up 32) out30 :=
      ⟨descs,Descriptors.stable _ _ _ _,fun x hx => by
        obtain rfl := List.mem_singleton.mp hx; right; right
        exact ⟨ud,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩⟩
    have builtG := built30.add descC (sealed':=g++[ud]) (slots':=upSlots) (fun e he => he)
      (fun e he => List.mem_append_left _ he) (fun o h => h)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact .inr (.inr ⟨ud,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩))
    have move : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val m →
        (∀ y∈[(word p.outer.args 7+72,8),(p.outer.rsp-136,8),(p.outer.rsp-136-8,8)], NumDisjoint (a,bits/8) y) →
        NumDisjoint (a,bits/8) (word o.values 0,512) → Fact p (g++[ud]) a bits val out30 := by
      intro a bits val h a1 a2
      exact h.across r lv pieces (by rw [W1]; intro x hx; obtain rfl := List.mem_singleton.mp hx; exact a1)
        out nz fr30 pieces30
        (by intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact a2)
    have sharedC := move at_.sharedAt (by apart_all) (by goal_omega)
    have kk (i : Nat) (hi : i<Reg.count) (h : i∉Family.setupModified .up++Family.modified .up) :
        word w30 i hi=word o.values i hi := congrArg (Value.get 64) (kept.get i hi h)
    have k0w (i : Nat) (hi : i<Reg.count) (h : i∉Family.modified .up) : word w30 i hi=word w₀ i hi :=
      congrArg (Value.get 64) (k0.get i hi h)
    have atc : AtCls p (g++[ud]) (fun m => (C m ∧ Holds (word p.outer.args 7+72) 64 dd.ptr m) ∧
        Descriptors m p.map ud.ptr .up 32) ud H' w30 out30 := by
      refine ⟨lv30,by rw [List.map_append,at_.grants]; rfl,List.mem_append_right _ List.mem_cons_self,builtG,sharedC,
        kk 0 (by decide) (by decide),?_,cur30.stride,(kk 5 (by decide) (by decide)).trans r5,
        ((kk 13 (by decide) (by decide)).trans r13).trans at_.r13,
        (kk 4 (by decide) (by decide)).trans r4,(kk 12 (by decide) (by decide)).trans r12,?_,?_⟩
      · rw [k0w 8 (by decide) (by decide),ex,r4]; exact srcR.1
      · rw [kept.get 22 (by decide) (by decide)]; exact out.df
      · exact (savedControls_of_kept kept (by decide) (by decide)).trans ctl
    exact .inr ⟨w30,out30,span,atc⟩

theorem AtUp.siteInputs {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {dd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtUp p g C dd H v m) :
    SiteInputs p g H (.descriptor .up) v m (Allocation.all.drop 9) :=
  (at_.siteAndLanding r).1

/-- The up-projection call, its null fault and its table. -/
theorem upSite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {dd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtUp p g C dd H v m) {n : Nat}
    (next : ∀ ud H' v' m', AtCls p (g++[ud]) (fun m => (C m ∧ Holds (word p.outer.args 7+72) 64 dd.ptr m) ∧
      Descriptors m p.map ud.ptr .up 32) ud H' v' m' → Walk LL p s obs base n (g++[ud]) (block 30 (b30 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((240+n)+1))) g (block 27 (b27 π) v m s) :=
  (at_.siteInputs r).walkLanding (at_.siteAndLanding r).2 r mallocA obs base next

end ProvableZdr.Llama2c.MapWeights
