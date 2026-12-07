import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.KeySite

/-! # The value-descriptor malloc (block 15) and its table (blocks 16–17)

The calling block installs the key table and spills the query sizes, the key stride and the
stride tail. A null result faults at the table's first store. Otherwise the 32 value
descriptors are written before the attention-output malloc. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

def valueSlots : List Nat := 40::keySlots

/-- Registers and contents at the attention-output malloc (block 18). -/
structure AtAttn (p : Plan) (g : List Grant) (C : KernelData → Prop) (vd : Grant) (H : HeapState) (v : Regs)
    (m : KernelData) : Prop where
  live : Live p g H m
  grants : g.map Grant.alloc=[.descriptor .tokens,.embedding,.descriptor .query,.descriptor .key,.descriptor .value]
  member : vd∈g
  built : Built p g g valueSlots C m
  configAt : Fact p g (p.outer.rsp-112) 64 (word p.outer.args 6) m
  sharedAt : Fact p g (p.outer.rsp-92) 32 0 m
  dimAt : Fact p g (p.outer.rsp-136) 32 4096 m
  lessOne : Fact p g (p.outer.rsp-128) 64 31 m
  tail48 : Fact p g (p.outer.rsp-88) 64 (31*BitVec.ofNat 64 Weight.query.tensorBytes) m
  desc : word v 11=vd.ptr
  count : word v 6=BitVec.ofNat 64 Weight.query.values
  strideQ : word v 8=BitVec.ofNat 64 Weight.query.tensorBytes
  stride : word v 9=BitVec.ofNat 64 Weight.value.tensorBytes
  tail : word v 10=31*BitVec.ofNat 64 Weight.key.tensorBytes
  cursor : word v 14=qAddr p.map .value 0
  bytes : word v 3=512
  gs : word v 5=64
  r13 : word v 13=131072000
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

theorem valueStart (map : BitVec 64) :
    qAddr map .key 0+BitVec.ofNat 64 Weight.key.tensorBytes+31*BitVec.ofNat 64 Weight.key.tensorBytes=
      qAddr map .value 0 := by
  have t1 : Weight.tensor .key 0=710754560 := by decide
  have t2 : Weight.tensor .value 0=1281179904 := by decide
  have tb : Weight.key.tensorBytes=17825792 := by decide
  unfold qAddr; rw [t1,t2,tb]; bv_omega

/-- Native admission and the two possible paths after its physical first RET. -/
theorem AtValue.siteAndLanding {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {kd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtValue p g C kd H v m) :
    SiteInputs p g H (.descriptor .value) v m (Allocation.all.drop 5) ∧
    SiteLanding p g H (.descriptor .value) v m 240 18 (b18 π)
      (fun vd => AtAttn p (g++[vd]) (fun m => (C m ∧ Holds (word p.outer.args 7+40) 64 kd.ptr m) ∧
      Descriptors m p.map vd.ptr .value 32) vd) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  have W1 : (Allocation.descriptor .value).writes v++[(word v 4-8,8)]=[(word p.outer.args 7+40,8),(p.outer.rsp-136+72,8),
      (p.outer.rsp-136+64,8),(p.outer.rsp-136+56,8),(p.outer.rsp-136+16,8),(p.outer.rsp-136-8,8)] := by
    simp only [Allocation.writes,sp,obj]; rfl
  have fresh1 : ∀ x∈(Allocation.descriptor .value).writes v++[(word v 4-8,8)], Fresh p g g keySlots x := by
    rw [W1]; intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inl ⟨40,by decide,by decide,by decide,withinSelf _⟩)
    all_goals exact .inl (by goal_omega)
  have pieces : ∀ x∈(Allocation.descriptor .value).writes v++[(word v 4-8,8)], Piece p g x :=
    fun x hx => (fresh1 x hx).piece r lv
  have pushedLv := lv.stores r (Allocation.pushFrame (.descriptor .value) v m) pieces
  have wrM (k : Nat) (hk : 8≤k) (hk' : k≤1168) : Writable Img.image.code m (p.outer.rsp-BitVec.ofNat 64 k) 8 :=
    win.writeAt hk' hk
  have one : memLoad m (word v 4+8) 64=31 := by
    rw [sp,show p.outer.rsp-136+8=p.outer.rsp-128 by bv_omega]; exact at_.lessOne.1
  have room : Allocation.Room (.descriptor .value) v m := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [sp,show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]; exact win.readAt (by decide) (by omega)
    · rw [obj]; exact lv.object.sub (by goal_omega) (by goal_omega)
    · rw [sp,show p.outer.rsp-136+72=p.outer.rsp-BitVec.ofNat 64 64 by bv_omega]; exact wrM 64 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136+64=p.outer.rsp-BitVec.ofNat 64 72 by bv_omega]; exact wrM 72 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136+56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]; exact wrM 80 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]; exact wrM 120 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact wrM 144 (by decide) (by decide)
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have order : g.map Grant.alloc++Allocation.descriptor .value::Allocation.all.drop 5=Allocation.all := by
    rw [at_.grants]; rfl
  refine ⟨⟨lv,room,at_.bytes,pieces,sp,fs,at_.df,order⟩,?_⟩
  intro s w o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [sp] at r4; rw [obj] at r12; rw [at_.controls] at ctl
  rw [at_.bytes] at r3; rw [at_.gs] at r5; rw [at_.values] at r15
  rw [one,at_.cursor,at_.stride,valueStart] at r14
  have Pdef : Allocation.pushed (.descriptor .value) v m=memStore (memStore (memStore (memStore (memStore (memStore m
      (word p.outer.args 7+40) kd.ptr) (p.outer.rsp-136+72) (BitVec.ofNat 64 Weight.query.values)) (p.outer.rsp-136+64)
      (BitVec.ofNat 64 Weight.query.tensorBytes)) (p.outer.rsp-136+56) (BitVec.ofNat 64 Weight.key.tensorBytes))
      (p.outer.rsp-136+16) (31*BitVec.ofNat 64 Weight.key.tensorBytes)) (p.outer.rsp-136-8) (π.pc code 154) := by
    unfold Allocation.pushed Allocation.prepared
    rw [one,sp,obj,at_.desc,at_.count,at_.strideQ,at_.stride]; rfl
  have injQ := pushedLv.heap.window.injective
  rw [Pdef] at injQ
  have q5 := injOf injQ
  have q4 := injOf q5
  have q3 := injOf q4
  have q2 := injOf q3
  have q1 := injOf q2
  have slotP : Fact p g (word p.outer.args 7+40) 64 kd.ptr (Allocation.pushed (.descriptor .value) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q4 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q1 (by goal_omega) (by goal_omega) (by goal_omega),
      loadSame _ (by decide) (by decide) (lv.object.sub (by goal_omega) (by goal_omega))]
  have countP : Fact p g (p.outer.rsp-64) 64 (BitVec.ofNat 64 Weight.query.values) (Allocation.pushed (.descriptor .value) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q4 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-64=p.outer.rsp-136+72 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,show p.outer.rsp-136+72=p.outer.rsp-BitVec.ofNat 64 64 by bv_omega]
    exact wrM 64 (by decide) (by decide)
  have strideQP : Fact p g (p.outer.rsp-72) 64 (BitVec.ofNat 64 Weight.query.tensorBytes) (Allocation.pushed (.descriptor .value) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q4 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-72=p.outer.rsp-136+64 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,writable_memStore_iff,show p.outer.rsp-136+64=p.outer.rsp-BitVec.ofNat 64 72 by bv_omega]
    exact wrM 72 (by decide) (by decide)
  have strideP : Fact p g (p.outer.rsp-80) 64 (BitVec.ofNat 64 Weight.key.tensorBytes) (Allocation.pushed (.descriptor .value) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q4 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-80=p.outer.rsp-136+56 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,writable_memStore_iff,writable_memStore_iff,
      show p.outer.rsp-136+56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]
    exact wrM 80 (by decide) (by decide)
  have tailP : Fact p g (p.outer.rsp-120) 64 (31*BitVec.ofNat 64 Weight.key.tensorBytes) (Allocation.pushed (.descriptor .value) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-120=p.outer.rsp-136+16 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,writable_memStore_iff,writable_memStore_iff,writable_memStore_iff,
      show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]
    exact wrM 120 (by decide) (by decide)
  let vd : Grant := ⟨.descriptor .value,word o.values 0,rs⟩
  have atR : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val (Allocation.pushed (.descriptor .value) v m) →
      Fact p (g++[vd]) a bits val o.store := fun h => h.call r pushedLv out.keptCall out.keptAllocs
  have countR := atR countP
  have strideQR := atR strideQP
  have strideR := atR strideP
  have tailR := atR tailP
  have winR := out.window
  have seed : Family.Seed .value o.values o.store (word o.values 0) p.map := by
    refine ⟨rfl,r3,r14,?_,?_,?_⟩
    · change word o.values 15=_; rw [r15]; decide
    · change memLoad o.store (word o.values 4+56) 64=_
      rw [r4,show p.outer.rsp-136+56=p.outer.rsp-80 by bv_omega,strideR.1]; decide
    · intro k hk
      simp only [Family.reads,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl|rfl
      · rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]
        exact winR.readAt (by decide) (by omega)
      · rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 72=p.outer.rsp-BitVec.ofNat 64 64 by bv_omega]
        exact winR.readAt (by decide) (by omega)
      · rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]
        exact winR.readAt (by decide) (by omega)
      · rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 64=p.outer.rsp-BitVec.ofNat 64 72 by bv_omega]
        exact winR.readAt (by decide) (by omega)
  have access : word o.values 0≠0 → Writable Img.image.code o.store (word o.values 0) 512 := by
    intro nz
    have acc := (FileHeap.allocationAccess (out.live nz).heap.inv
      ((out.live nz).owns r (e:=vd) (List.mem_append_right _ List.mem_cons_self))).2
    rw [r.code] at acc; exact acc
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  rcases Family.dispatchWithPrefixes seed access winR.injective page s with
    ⟨z,u,span,stuck⟩|⟨nz,w18,out18,span,cur18,descs,fr18,kept,w₀,ex,k0⟩
  · exact .inl ⟨z,u,span.mono (by decide),stuck⟩
  · have lv16 : Live p (g++[vd]) H' o.store := out.live nz
    obtain ⟨kg,ksep⟩ := lv16.grantGeo r (e:=vd) (List.mem_append_right _ List.mem_cons_self)
    change (word o.values 0).toNat+512≤_ at kg
    change (word o.values 0).toNat+512≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at ksep
    have notOld : vd∉g := by
      intro h; have := List.mem_map_of_mem (f:=Grant.alloc) h; rw [at_.grants] at this; simp [vd] at this
    have fresh18 : ∀ x∈[(word o.values 0,512)], Fresh p (g++[vd]) g valueSlots x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx
      exact .inr (.inr ⟨vd,List.mem_append_right _ List.mem_cons_self,notOld,withinSelf _⟩)
    have pieces18 : ∀ x∈[(word o.values 0,512)], Piece p (g++[vd]) x := fun x hx => (fresh18 x hx).piece r lv16
    have lv18 := lv16.stores r fr18 pieces18
    have builtR := (at_.built.stores r lv (Allocation.pushFrame _ v m) fresh1).call r pushedLv out.keptCall
      out.keptAllocs (e:=vd)
    have builtS := builtR.add (atR slotP) (sealed':=g) (slots':=valueSlots) (fun e he => List.mem_append_left _ he)
      (fun e he => he) (fun o h => List.mem_cons_of_mem _ h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inl ⟨40,by decide,by decide,by decide,withinSelf _⟩))
    have built18 := builtS.stores r lv16 fr18 fresh18
    have descC : Content p (g++[vd]) [(vd.ptr,16*32)] (fun m => Descriptors m p.map vd.ptr .value 32) out18 :=
      ⟨descs,Descriptors.stable _ _ _ _,fun x hx => by
        obtain rfl := List.mem_singleton.mp hx; right; right
        exact ⟨vd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩⟩
    have builtA := built18.add descC (sealed':=g++[vd]) (slots':=valueSlots) (fun e he => he)
      (fun e he => List.mem_append_left _ he) (fun o h => h)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact .inr (.inr ⟨vd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩))
    have move : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val m →
        (∀ y∈[(word p.outer.args 7+40,8),(p.outer.rsp-136+72,8),(p.outer.rsp-136+64,8),(p.outer.rsp-136+56,8),
          (p.outer.rsp-136+16,8),(p.outer.rsp-136-8,8)], NumDisjoint (a,bits/8) y) →
        NumDisjoint (a,bits/8) (word o.values 0,512) → Fact p (g++[vd]) a bits val out18 := by
      intro a bits val h a1 a2
      exact h.across r lv pieces (by rw [W1]; intro x hx; obtain rfl := List.mem_singleton.mp hx; exact a1)
        out nz fr18 pieces18
        (by intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact a2)
    have configA := move at_.configAt (by apart_all) (by goal_omega)
    have sharedA := move at_.sharedAt (by apart_all) (by goal_omega)
    have dimA := move at_.dimAt (by apart_all) (by goal_omega)
    have lessA := move at_.lessOne (by apart_all) (by goal_omega)
    have tail48A := move at_.tail48 (by apart_all) (by goal_omega)
    have kk (i : Nat) (hi : i<Reg.count) (h : i∉Family.setupModified .value++Family.modified .value) :
        word w18 i hi=word o.values i hi := congrArg (Value.get 64) (kept.get i hi h)
    have k0w (i : Nat) (hi : i<Reg.count) (h : i∉Family.modified .value) : word w18 i hi=word w₀ i hi :=
      congrArg (Value.get 64) (k0.get i hi h)
    obtain ⟨e11,e6,e8,e10⟩ := ex
    have ata : AtAttn p (g++[vd]) (fun m => (C m ∧ Holds (word p.outer.args 7+40) 64 kd.ptr m) ∧
        Descriptors m p.map vd.ptr .value 32) vd H' w18 out18 := by
      refine ⟨lv18,by rw [List.map_append,at_.grants]; rfl,List.mem_append_right _ List.mem_cons_self,builtA,configA,sharedA,
        dimA,lessA,tail48A,(k0w 11 (by decide) (by decide)).trans e11,?_,?_,cur18.stride,?_,
        (kk 14 (by decide) (by decide)).trans r14,(kk 3 (by decide) (by decide)).trans r3,(kk 5 (by decide) (by decide)).trans r5,
        ((kk 13 (by decide) (by decide)).trans r13).trans at_.r13,
        (kk 4 (by decide) (by decide)).trans r4,(kk 12 (by decide) (by decide)).trans r12,?_,?_⟩
      · rw [k0w 6 (by decide) (by decide),e6,r4,show p.outer.rsp-136+72=p.outer.rsp-64 by bv_omega]; exact countR.1
      · rw [k0w 8 (by decide) (by decide),e8,r4,show p.outer.rsp-136+64=p.outer.rsp-72 by bv_omega]; exact strideQR.1
      · rw [k0w 10 (by decide) (by decide),e10,r4,show p.outer.rsp-136+16=p.outer.rsp-120 by bv_omega]; exact tailR.1
      · rw [kept.get 22 (by decide) (by decide)]; exact out.df
      · exact (savedControls_of_kept kept (by decide) (by decide)).trans ctl
    exact .inr ⟨w18,out18,span,ata⟩

theorem AtValue.siteInputs {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {kd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtValue p g C kd H v m) :
    SiteInputs p g H (.descriptor .value) v m (Allocation.all.drop 5) :=
  (at_.siteAndLanding r).1

/-- The value call, its null fault and the value table. -/
theorem valueSite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {kd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtValue p g C kd H v m) {n : Nat}
    (next : ∀ vd H' v' m', AtAttn p (g++[vd]) (fun m => (C m ∧ Holds (word p.outer.args 7+40) 64 kd.ptr m) ∧
      Descriptors m p.map vd.ptr .value 32) vd H' v' m' → Walk LL p s obs base n (g++[vd]) (block 18 (b18 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((240+n)+1))) g (block 15 (b15 π) v m s) :=
  (at_.siteInputs r).walkLanding (at_.siteAndLanding r).2 r mallocA obs base next

end ProvableZdr.Llama2c.MapWeights
