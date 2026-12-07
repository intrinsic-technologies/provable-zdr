import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.ValueSite

/-! # The attention-output malloc (block 18) and its table (blocks 19–20)

The calling block installs the value table and spills the attention-output size and
stride. A null result faults at the table's first store. Otherwise the 32 descriptors are
written before the gate malloc. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

def attnSlots : List Nat := 48::valueSlots

/-- Registers and contents at the gate malloc (block 21). -/
structure AtGate (p : Plan) (g : List Grant) (C : KernelData → Prop) (ad : Grant) (H : HeapState) (v : Regs)
    (m : KernelData) : Prop where
  live : Live p g H m
  grants : g.map Grant.alloc=[.descriptor .tokens,.embedding,.descriptor .query,.descriptor .key,.descriptor .value,
    .descriptor .attentionOut]
  member : ad∈g
  built : Built p g g attnSlots C m
  configAt : Fact p g (p.outer.rsp-112) 64 (word p.outer.args 6) m
  sharedAt : Fact p g (p.outer.rsp-92) 32 0 m
  dimAt : Fact p g (p.outer.rsp-136) 32 4096 m
  lessOne : Fact p g (p.outer.rsp-128) 64 31 m
  tail48 : Fact p g (p.outer.rsp-88) 64 (31*BitVec.ofNat 64 Weight.query.tensorBytes) m
  desc : word v 9=ad.ptr
  stride : word v 8=BitVec.ofNat 64 Weight.attentionOut.tensorBytes
  cursor : word v 14=qAddr p.map .attentionOut 0
  bytes : word v 3=512
  gs : word v 5=64
  r13 : word v 13=131072000
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

theorem attnStart (map : BitVec 64) :
    qAddr map .value 0+BitVec.ofNat 64 Weight.value.tensorBytes+31*BitVec.ofNat 64 Weight.key.tensorBytes=
      qAddr map .attentionOut 0 := by
  have t1 : Weight.tensor .value 0=1281179904 := by decide
  have t2 : Weight.tensor .attentionOut 0=1851605248 := by decide
  have tb : Weight.key.tensorBytes=17825792 := by decide
  have tv : Weight.value.tensorBytes=17825792 := by decide
  unfold qAddr; rw [t1,t2,tb,tv]; bv_omega

/-- Native admission and the two possible paths after its physical first RET. -/
theorem AtAttn.siteAndLanding {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {vd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtAttn p g C vd H v m) :
    SiteInputs p g H (.descriptor .attentionOut) v m (Allocation.all.drop 6) ∧
    SiteLanding p g H (.descriptor .attentionOut) v m 240 21 (b21 π)
      (fun ad => AtGate p (g++[ad]) (fun m => (C m ∧ Holds (word p.outer.args 7+48) 64 vd.ptr m) ∧
      Descriptors m p.map ad.ptr .attentionOut 32) ad) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  have W1 : (Allocation.descriptor .attentionOut).writes v++[(word v 4-8,8)]=[(word p.outer.args 7+48,8),
      (p.outer.rsp-136+56,8),(p.outer.rsp-136+16,8),(p.outer.rsp-136-8,8)] := by
    simp only [Allocation.writes,sp,obj]; rfl
  have fresh1 : ∀ x∈(Allocation.descriptor .attentionOut).writes v++[(word v 4-8,8)], Fresh p g g valueSlots x := by
    rw [W1]; intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact .inr (.inl ⟨48,by decide,by decide,by decide,withinSelf _⟩)
    all_goals exact .inl (by goal_omega)
  have pieces : ∀ x∈(Allocation.descriptor .attentionOut).writes v++[(word v 4-8,8)], Piece p g x :=
    fun x hx => (fresh1 x hx).piece r lv
  have pushedLv := lv.stores r (Allocation.pushFrame (.descriptor .attentionOut) v m) pieces
  have wrM (k : Nat) (hk : 8≤k) (hk' : k≤1168) : Writable Img.image.code m (p.outer.rsp-BitVec.ofNat 64 k) 8 :=
    win.writeAt hk' hk
  have room : Allocation.Room (.descriptor .attentionOut) v m := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [obj]; exact lv.object.sub (by goal_omega) (by goal_omega)
    · rw [sp,show p.outer.rsp-136+56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]; exact wrM 80 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]; exact wrM 120 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact wrM 144 (by decide) (by decide)
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have order : g.map Grant.alloc++Allocation.descriptor .attentionOut::Allocation.all.drop 6=Allocation.all := by
    rw [at_.grants]; rfl
  refine ⟨⟨lv,room,at_.bytes,pieces,sp,fs,at_.df,order⟩,?_⟩
  intro s w o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [sp] at r4; rw [obj] at r12; rw [at_.controls] at ctl
  rw [at_.bytes] at r3; rw [at_.gs] at r5
  rw [at_.cursor,at_.stride,at_.tail,attnStart] at r14
  have Pdef : Allocation.pushed (.descriptor .attentionOut) v m=memStore (memStore (memStore (memStore m
      (word p.outer.args 7+48) vd.ptr) (p.outer.rsp-136+56) (BitVec.ofNat 64 Weight.query.values)) (p.outer.rsp-136+16)
      (BitVec.ofNat 64 Weight.query.tensorBytes)) (p.outer.rsp-136-8) (π.pc code 179) := by
    unfold Allocation.pushed Allocation.prepared
    rw [sp,obj,at_.desc,at_.count,at_.strideQ]; rfl
  have injQ := pushedLv.heap.window.injective
  rw [Pdef] at injQ
  have q3 := injOf injQ
  have q2 := injOf q3
  have q1 := injOf q2
  have slotP : Fact p g (word p.outer.args 7+48) 64 vd.ptr (Allocation.pushed (.descriptor .attentionOut) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
    rw [Pdef,loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q1 (by goal_omega) (by goal_omega) (by goal_omega),
      loadSame _ (by decide) (by decide) (lv.object.sub (by goal_omega) (by goal_omega))]
  have countP : Fact p g (p.outer.rsp-80) 64 (BitVec.ofNat 64 Weight.query.values) (Allocation.pushed (.descriptor .attentionOut) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-80=p.outer.rsp-136+56 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,show p.outer.rsp-136+56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]
    exact wrM 80 (by decide) (by decide)
  have strideP : Fact p g (p.outer.rsp-120) 64 (BitVec.ofNat 64 Weight.query.tensorBytes) (Allocation.pushed (.descriptor .attentionOut) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-120=p.outer.rsp-136+16 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,writable_memStore_iff,show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]
    exact wrM 120 (by decide) (by decide)
  let ad : Grant := ⟨.descriptor .attentionOut,word o.values 0,rs⟩
  have atR : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val (Allocation.pushed (.descriptor .attentionOut) v m) →
      Fact p (g++[ad]) a bits val o.store := fun h => h.call r pushedLv out.keptCall out.keptAllocs
  have countR := atR countP
  have strideR := atR strideP
  have winR := out.window
  have seed : Family.Seed .attentionOut o.values o.store (word o.values 0) p.map := by
    refine ⟨rfl,r3,r14,?_,?_,?_⟩
    · change memLoad o.store (word o.values 4+56) 64=_
      rw [r4,show p.outer.rsp-136+56=p.outer.rsp-80 by bv_omega,countR.1]; decide
    · change memLoad o.store (word o.values 4+16) 64=_
      rw [r4,show p.outer.rsp-136+16=p.outer.rsp-120 by bv_omega,strideR.1]; decide
    · intro k hk
      simp only [Family.reads,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl
      · rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]
        exact winR.readAt (by decide) (by omega)
      · rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]
        exact winR.readAt (by decide) (by omega)
  have access : word o.values 0≠0 → Writable Img.image.code o.store (word o.values 0) 512 := by
    intro nz
    have acc := (FileHeap.allocationAccess (out.live nz).heap.inv
      ((out.live nz).owns r (e:=ad) (List.mem_append_right _ List.mem_cons_self))).2
    rw [r.code] at acc; exact acc
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  rcases Family.dispatchWithPrefixes seed access winR.injective page s with
    ⟨z,u,span,stuck⟩|⟨nz,w21,out21,span,cur21,descs,fr21,kept,w₀,ex,k0⟩
  · exact .inl ⟨z,u,span.mono (by decide),stuck⟩
  · have lv19 : Live p (g++[ad]) H' o.store := out.live nz
    obtain ⟨kg,ksep⟩ := lv19.grantGeo r (e:=ad) (List.mem_append_right _ List.mem_cons_self)
    change (word o.values 0).toNat+512≤_ at kg
    change (word o.values 0).toNat+512≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at ksep
    have notOld : ad∉g := by
      intro h; have := List.mem_map_of_mem (f:=Grant.alloc) h; rw [at_.grants] at this; simp [ad] at this
    have fresh21 : ∀ x∈[(word o.values 0,512)], Fresh p (g++[ad]) g attnSlots x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx
      exact .inr (.inr ⟨ad,List.mem_append_right _ List.mem_cons_self,notOld,withinSelf _⟩)
    have pieces21 : ∀ x∈[(word o.values 0,512)], Piece p (g++[ad]) x := fun x hx => (fresh21 x hx).piece r lv19
    have lv21 := lv19.stores r fr21 pieces21
    have builtR := (at_.built.stores r lv (Allocation.pushFrame _ v m) fresh1).call r pushedLv out.keptCall
      out.keptAllocs (e:=ad)
    have builtS := builtR.add (atR slotP) (sealed':=g) (slots':=attnSlots) (fun e he => List.mem_append_left _ he)
      (fun e he => he) (fun o h => List.mem_cons_of_mem _ h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inl ⟨48,by decide,by decide,by decide,withinSelf _⟩))
    have built21 := builtS.stores r lv19 fr21 fresh21
    have descC : Content p (g++[ad]) [(ad.ptr,16*32)] (fun m => Descriptors m p.map ad.ptr .attentionOut 32) out21 :=
      ⟨descs,Descriptors.stable _ _ _ _,fun x hx => by
        obtain rfl := List.mem_singleton.mp hx; right; right
        exact ⟨ad,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩⟩
    have builtG := built21.add descC (sealed':=g++[ad]) (slots':=attnSlots) (fun e he => he)
      (fun e he => List.mem_append_left _ he) (fun o h => h)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact .inr (.inr ⟨ad,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩))
    have move : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val m →
        (∀ y∈[(word p.outer.args 7+48,8),(p.outer.rsp-136+56,8),(p.outer.rsp-136+16,8),(p.outer.rsp-136-8,8)],
          NumDisjoint (a,bits/8) y) →
        NumDisjoint (a,bits/8) (word o.values 0,512) → Fact p (g++[ad]) a bits val out21 := by
      intro a bits val h a1 a2
      exact h.across r lv pieces (by rw [W1]; intro x hx; obtain rfl := List.mem_singleton.mp hx; exact a1)
        out nz fr21 pieces21
        (by intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact a2)
    have configA := move at_.configAt (by apart_all) (by goal_omega)
    have sharedA := move at_.sharedAt (by apart_all) (by goal_omega)
    have dimA := move at_.dimAt (by apart_all) (by goal_omega)
    have lessA := move at_.lessOne (by apart_all) (by goal_omega)
    have tail48A := move at_.tail48 (by apart_all) (by goal_omega)
    have kk (i : Nat) (hi : i<Reg.count) (h : i∉Family.setupModified .attentionOut++Family.modified .attentionOut) :
        word w21 i hi=word o.values i hi := congrArg (Value.get 64) (kept.get i hi h)
    have k0w (i : Nat) (hi : i<Reg.count) (h : i∉Family.modified .attentionOut) : word w21 i hi=word w₀ i hi :=
      congrArg (Value.get 64) (k0.get i hi h)
    have atg : AtGate p (g++[ad]) (fun m => (C m ∧ Holds (word p.outer.args 7+48) 64 vd.ptr m) ∧
        Descriptors m p.map ad.ptr .attentionOut 32) ad H' w21 out21 := by
      refine ⟨lv21,by rw [List.map_append,at_.grants]; rfl,List.mem_append_right _ List.mem_cons_self,builtG,configA,sharedA,
        dimA,lessA,tail48A,(k0w 9 (by decide) (by decide)).trans ex,cur21.stride,
        (kk 14 (by decide) (by decide)).trans r14,(kk 3 (by decide) (by decide)).trans r3,(kk 5 (by decide) (by decide)).trans r5,
        ((kk 13 (by decide) (by decide)).trans r13).trans at_.r13,
        (kk 4 (by decide) (by decide)).trans r4,(kk 12 (by decide) (by decide)).trans r12,?_,?_⟩
      · rw [kept.get 22 (by decide) (by decide)]; exact out.df
      · exact (savedControls_of_kept kept (by decide) (by decide)).trans ctl
    exact .inr ⟨w21,out21,span,atg⟩

theorem AtAttn.siteInputs {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {vd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtAttn p g C vd H v m) :
    SiteInputs p g H (.descriptor .attentionOut) v m (Allocation.all.drop 6) :=
  (at_.siteAndLanding r).1

/-- The attention-output call, its null fault and its table. -/
theorem attnSite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {vd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtAttn p g C vd H v m) {n : Nat}
    (next : ∀ ad H' v' m', AtGate p (g++[ad]) (fun m => (C m ∧ Holds (word p.outer.args 7+48) 64 vd.ptr m) ∧
      Descriptors m p.map ad.ptr .attentionOut 32) ad H' v' m' → Walk LL p s obs base n (g++[ad]) (block 21 (b21 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((240+n)+1))) g (block 18 (b18 π) v m s) :=
  (at_.siteInputs r).walkLanding (at_.siteAndLanding r).2 r mallocA obs base next

end ProvableZdr.Llama2c.MapWeights
