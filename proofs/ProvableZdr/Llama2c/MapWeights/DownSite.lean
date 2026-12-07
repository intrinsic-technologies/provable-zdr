import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.GateSite

/-! # The down-projection malloc (block 24) and its table (blocks 25–26)

The calling block installs the gate table and spills the down tensor's address. A null
result faults at the table's first store. Otherwise the 32 down descriptors are written
before the up-projection malloc. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

def downSlots : List Nat := 64::gateSlots

/-- Registers and contents at the up-projection malloc (block 27). -/
structure AtUp (p : Plan) (g : List Grant) (C : KernelData → Prop) (dd : Grant) (H : HeapState) (v : Regs)
    (m : KernelData) : Prop where
  live : Live p g H m
  grants : g.map Grant.alloc=[.descriptor .tokens,.embedding,.descriptor .query,.descriptor .key,.descriptor .value,
    .descriptor .attentionOut,.descriptor .gate,.descriptor .down]
  member : dd∈g
  built : Built p g g downSlots C m
  sharedAt : Fact p g (p.outer.rsp-92) 32 0 m
  desc : word v 9=dd.ptr
  src : word v 6=qAddr p.map .down 0
  stride : word v 14=BitVec.ofNat 64 Weight.down.tensorBytes
  tail : word v 5=31*BitVec.ofNat 64 Weight.gate.tensorBytes
  values : word v 15=BitVec.ofNat 64 Weight.down.values
  bytes : word v 3=512
  r13 : word v 13=131072000
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

theorem downStart (map : BitVec 64) :
    qAddr map .gate 0+BitVec.ofNat 64 Weight.gate.tensorBytes+31*BitVec.ofNat 64 Weight.gate.tensorBytes=
      qAddr map .down 0 := by
  have t1 : Weight.tensor .gate 0=2422030592 := by decide
  have t2 : Weight.tensor .down 0=3955048704 := by decide
  have tg : Weight.gate.tensorBytes=47906816 := by decide
  unfold qAddr; rw [t1,t2,tg]; bv_omega

/-- Native admission and the two possible paths after its physical first RET. -/
theorem AtDown.siteAndLanding {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {gd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtDown p g C gd H v m) :
    SiteInputs p g H (.descriptor .down) v m (Allocation.all.drop 8) ∧
    SiteLanding p g H (.descriptor .down) v m 240 27 (b27 π)
      (fun dd => AtUp p (g++[dd]) (fun m => (C m ∧ Holds (word p.outer.args 7+64) 64 gd.ptr m) ∧
      Descriptors m p.map dd.ptr .down 32) dd) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  have W1 : (Allocation.descriptor .down).writes v++[(word v 4-8,8)]=[(word p.outer.args 7+64,8),
      (p.outer.rsp-136,8),(p.outer.rsp-136-8,8)] := by
    simp only [Allocation.writes,sp,obj]; rfl
  have fresh1 : ∀ x∈(Allocation.descriptor .down).writes v++[(word v 4-8,8)], Fresh p g g gateSlots x := by
    rw [W1]; intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact .inr (.inl ⟨64,by decide,by decide,by decide,withinSelf _⟩)
    all_goals exact .inl (by goal_omega)
  have pieces : ∀ x∈(Allocation.descriptor .down).writes v++[(word v 4-8,8)], Piece p g x :=
    fun x hx => (fresh1 x hx).piece r lv
  have pushedLv := lv.stores r (Allocation.pushFrame (.descriptor .down) v m) pieces
  have wrM (k : Nat) (hk : 8≤k) (hk' : k≤1168) : Writable Img.image.code m (p.outer.rsp-BitVec.ofNat 64 k) 8 :=
    win.writeAt hk' hk
  have one : memLoad m (word v 4+8) 64=31 := by
    rw [sp,show p.outer.rsp-136+8=p.outer.rsp-128 by bv_omega]; exact at_.lessOne.1
  have room : Allocation.Room (.descriptor .down) v m := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [sp,show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]; exact win.readAt (by decide) (by omega)
    · rw [obj]; exact lv.object.sub (by goal_omega) (by goal_omega)
    · rw [sp]; exact wrM 136 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact wrM 144 (by decide) (by decide)
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have order : g.map Grant.alloc++Allocation.descriptor .down::Allocation.all.drop 8=Allocation.all := by
    rw [at_.grants]; rfl
  refine ⟨⟨lv,room,at_.bytes,pieces,sp,fs,at_.df,order⟩,?_⟩
  intro s w o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [sp] at r4; rw [obj] at r12; rw [at_.controls] at ctl
  rw [at_.bytes] at r3; rw [one,at_.stride] at r5; rw [at_.stride] at r14; rw [at_.values] at r15
  have Pdef : Allocation.pushed (.descriptor .down) v m=memStore (memStore (memStore m
      (word p.outer.args 7+64) gd.ptr) (p.outer.rsp-136) (qAddr p.map .down 0)) (p.outer.rsp-136-8) (π.pc code 233) := by
    unfold Allocation.pushed Allocation.prepared
    rw [one,sp,obj,at_.desc,at_.src,at_.stride,downStart]; rfl
  have injQ := pushedLv.heap.window.injective
  rw [Pdef] at injQ
  have q2 := injOf injQ
  have q1 := injOf q2
  have slotP : Fact p g (word p.outer.args 7+64) 64 gd.ptr (Allocation.pushed (.descriptor .down) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
    rw [Pdef,loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q1 (by goal_omega) (by goal_omega) (by goal_omega),
      loadSame _ (by decide) (by decide) (lv.object.sub (by goal_omega) (by goal_omega))]
  have srcP : Fact p g (p.outer.rsp-136) 64 (qAddr p.map .down 0) (Allocation.pushed (.descriptor .down) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff]
    exact wrM 136 (by decide) (by decide)
  let dd : Grant := ⟨.descriptor .down,word o.values 0,rs⟩
  have atR : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val (Allocation.pushed (.descriptor .down) v m) →
      Fact p (g++[dd]) a bits val o.store := fun h => h.call r pushedLv out.keptCall out.keptAllocs
  have srcR := atR srcP
  have winR := out.window
  have seed : Family.Seed .down o.values o.store (word o.values 0) p.map := by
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
      ((out.live nz).owns r (e:=dd) (List.mem_append_right _ List.mem_cons_self))).2
    rw [r.code] at acc; exact acc
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  rcases Family.dispatchWithPrefixes seed access winR.injective page s with
    ⟨z,u,span,stuck⟩|⟨nz,w27,out27,span,cur27,descs,fr27,kept,w₀,ex,k0⟩
  · exact .inl ⟨z,u,span.mono (by decide),stuck⟩
  · have lv25 : Live p (g++[dd]) H' o.store := out.live nz
    obtain ⟨kg,ksep⟩ := lv25.grantGeo r (e:=dd) (List.mem_append_right _ List.mem_cons_self)
    change (word o.values 0).toNat+512≤_ at kg
    change (word o.values 0).toNat+512≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at ksep
    have notOld : dd∉g := by
      intro h; have := List.mem_map_of_mem (f:=Grant.alloc) h; rw [at_.grants] at this; simp [dd] at this
    have fresh27 : ∀ x∈[(word o.values 0,512)], Fresh p (g++[dd]) g downSlots x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx
      exact .inr (.inr ⟨dd,List.mem_append_right _ List.mem_cons_self,notOld,withinSelf _⟩)
    have pieces27 : ∀ x∈[(word o.values 0,512)], Piece p (g++[dd]) x := fun x hx => (fresh27 x hx).piece r lv25
    have lv27 := lv25.stores r fr27 pieces27
    have builtR := (at_.built.stores r lv (Allocation.pushFrame _ v m) fresh1).call r pushedLv out.keptCall
      out.keptAllocs (e:=dd)
    have builtS := builtR.add (atR slotP) (sealed':=g) (slots':=downSlots) (fun e he => List.mem_append_left _ he)
      (fun e he => he) (fun o h => List.mem_cons_of_mem _ h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inl ⟨64,by decide,by decide,by decide,withinSelf _⟩))
    have built27 := builtS.stores r lv25 fr27 fresh27
    have descC : Content p (g++[dd]) [(dd.ptr,16*32)] (fun m => Descriptors m p.map dd.ptr .down 32) out27 :=
      ⟨descs,Descriptors.stable _ _ _ _,fun x hx => by
        obtain rfl := List.mem_singleton.mp hx; right; right
        exact ⟨dd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩⟩
    have builtG := built27.add descC (sealed':=g++[dd]) (slots':=downSlots) (fun e he => he)
      (fun e he => List.mem_append_left _ he) (fun o h => h)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact .inr (.inr ⟨dd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩))
    have move : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val m →
        (∀ y∈[(word p.outer.args 7+64,8),(p.outer.rsp-136,8),(p.outer.rsp-136-8,8)], NumDisjoint (a,bits/8) y) →
        NumDisjoint (a,bits/8) (word o.values 0,512) → Fact p (g++[dd]) a bits val out27 := by
      intro a bits val h a1 a2
      exact h.across r lv pieces (by rw [W1]; intro x hx; obtain rfl := List.mem_singleton.mp hx; exact a1)
        out nz fr27 pieces27
        (by intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact a2)
    have sharedU := move at_.sharedAt (by apart_all) (by goal_omega)
    have kk (i : Nat) (hi : i<Reg.count) (h : i∉Family.setupModified .down++Family.modified .down) :
        word w27 i hi=word o.values i hi := congrArg (Value.get 64) (kept.get i hi h)
    have k0w (i : Nat) (hi : i<Reg.count) (h : i∉Family.modified .down) : word w27 i hi=word w₀ i hi :=
      congrArg (Value.get 64) (k0.get i hi h)
    obtain ⟨e9,e6⟩ := ex
    have atu : AtUp p (g++[dd]) (fun m => (C m ∧ Holds (word p.outer.args 7+64) 64 gd.ptr m) ∧
        Descriptors m p.map dd.ptr .down 32) dd H' w27 out27 := by
      refine ⟨lv27,by rw [List.map_append,at_.grants]; rfl,List.mem_append_right _ List.mem_cons_self,builtG,sharedU,
        (k0w 9 (by decide) (by decide)).trans e9,?_,cur27.stride,(kk 5 (by decide) (by decide)).trans r5,cur27.count,
        (kk 3 (by decide) (by decide)).trans r3,((kk 13 (by decide) (by decide)).trans r13).trans at_.r13,
        (kk 4 (by decide) (by decide)).trans r4,(kk 12 (by decide) (by decide)).trans r12,?_,?_⟩
      · rw [k0w 6 (by decide) (by decide),e6,r4]; exact srcR.1
      · rw [kept.get 22 (by decide) (by decide)]; exact out.df
      · exact (savedControls_of_kept kept (by decide) (by decide)).trans ctl
    exact .inr ⟨w27,out27,span,atu⟩

theorem AtDown.siteInputs {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {gd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtDown p g C gd H v m) :
    SiteInputs p g H (.descriptor .down) v m (Allocation.all.drop 8) :=
  (at_.siteAndLanding r).1

/-- The down-projection call, its null fault and its table. -/
theorem downSite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {gd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtDown p g C gd H v m) {n : Nat}
    (next : ∀ dd H' v' m', AtUp p (g++[dd]) (fun m => (C m ∧ Holds (word p.outer.args 7+64) 64 gd.ptr m) ∧
      Descriptors m p.map dd.ptr .down 32) dd H' v' m' → Walk LL p s obs base n (g++[dd]) (block 27 (b27 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((240+n)+1))) g (block 24 (b24 π) v m s) :=
  (at_.siteInputs r).walkLanding (at_.siteAndLanding r).2 r mallocA obs base next

end ProvableZdr.Llama2c.MapWeights
