import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.AttnSite

/-! # The gate malloc (block 21) and its table (blocks 22–23)

The calling block installs the attention-output table and spills the gate tensor's address.
A null result faults at the table's first store. Otherwise the 32 gate descriptors are
written before the down-projection malloc. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

def gateSlots : List Nat := 56::attnSlots

/-- Registers and contents at the down-projection malloc (block 24). -/
structure AtDown (p : Plan) (g : List Grant) (C : KernelData → Prop) (gd : Grant) (H : HeapState) (v : Regs)
    (m : KernelData) : Prop where
  live : Live p g H m
  grants : g.map Grant.alloc=[.descriptor .tokens,.embedding,.descriptor .query,.descriptor .key,.descriptor .value,
    .descriptor .attentionOut,.descriptor .gate]
  member : gd∈g
  built : Built p g g gateSlots C m
  sharedAt : Fact p g (p.outer.rsp-92) 32 0 m
  lessOne : Fact p g (p.outer.rsp-128) 64 31 m
  desc : word v 7=gd.ptr
  src : word v 6=qAddr p.map .gate 0
  stride : word v 14=BitVec.ofNat 64 Weight.gate.tensorBytes
  values : word v 15=BitVec.ofNat 64 Weight.gate.values
  bytes : word v 3=512
  r13 : word v 13=131072000
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

theorem gateStart (map : BitVec 64) :
    31*BitVec.ofNat 64 Weight.query.tensorBytes+(qAddr map .attentionOut 0+BitVec.ofNat 64 Weight.attentionOut.tensorBytes)=
      qAddr map .gate 0 := by
  have t1 : Weight.tensor .attentionOut 0=1851605248 := by decide
  have t2 : Weight.tensor .gate 0=2422030592 := by decide
  have tq : Weight.query.tensorBytes=17825792 := by decide
  have ta : Weight.attentionOut.tensorBytes=17825792 := by decide
  unfold qAddr; rw [t1,t2,tq,ta]; bv_omega

/-- Native admission and the two possible paths after its physical first RET. -/
theorem AtGate.siteAndLanding {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {ad : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtGate p g C ad H v m) :
    SiteInputs p g H (.descriptor .gate) v m (Allocation.all.drop 7) ∧
    SiteLanding p g H (.descriptor .gate) v m 240 24 (b24 π)
      (fun gd => AtDown p (g++[gd]) (fun m => (C m ∧ Holds (word p.outer.args 7+56) 64 ad.ptr m) ∧
      Descriptors m p.map gd.ptr .gate 32) gd) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  have cfgB : (word p.outer.args 6).toNat+28≤2^47 := r.config.1
  have objN : (word p.outer.args 7).toNat=(word p.outer.args 6).toNat+32 := by rw [r.destination]; goal_omega
  have W1 : (Allocation.descriptor .gate).writes v++[(word v 4-8,8)]=[(word p.outer.args 7+56,8),
      (p.outer.rsp-136+16,8),(p.outer.rsp-136-8,8)] := by
    simp only [Allocation.writes,sp,obj]; rfl
  have fresh1 : ∀ x∈(Allocation.descriptor .gate).writes v++[(word v 4-8,8)], Fresh p g g attnSlots x := by
    rw [W1]; intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · exact .inr (.inl ⟨56,by decide,by decide,by decide,withinSelf _⟩)
    all_goals exact .inl (by goal_omega)
  have pieces : ∀ x∈(Allocation.descriptor .gate).writes v++[(word v 4-8,8)], Piece p g x :=
    fun x hx => (fresh1 x hx).piece r lv
  have pushedLv := lv.stores r (Allocation.pushFrame (.descriptor .gate) v m) pieces
  have wrM (k : Nat) (hk : 8≤k) (hk' : k≤1168) : Writable Img.image.code m (p.outer.rsp-BitVec.ofNat 64 k) 8 :=
    win.writeAt hk' hk
  have cfg : memLoad m (word v 4+24) 64=word p.outer.args 6 := by
    rw [sp,show p.outer.rsp-136+24=p.outer.rsp-112 by bv_omega]; exact at_.configAt.1
  have cfgM := (lv.heap.keepMapped (word p.outer.args 6,28) (List.mem_append_left _ (by simp [keep])))
  rw [Nat.max_eq_right (by dsimp only; decide)] at cfgM
  have room : Allocation.Room (.descriptor .gate) v m := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [sp,show p.outer.rsp-136+24=p.outer.rsp-BitVec.ofNat 64 112 by bv_omega]; exact win.readAt (by decide) (by omega)
    · rw [sp,show p.outer.rsp-136+48=p.outer.rsp-BitVec.ofNat 64 88 by bv_omega]; exact win.readAt (by decide) (by omega)
    · rw [obj]; exact lv.object.sub (by goal_omega) (by goal_omega)
    · rw [sp]; exact win.readAt (k:=136) (by decide) (by omega)
    · rw [cfg]; exact cfgM.sub (by dsimp only; goal_omega) (by dsimp only; goal_omega)
    · rw [sp,show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]; exact wrM 120 (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact wrM 144 (by decide) (by decide)
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have order : g.map Grant.alloc++Allocation.descriptor .gate::Allocation.all.drop 7=Allocation.all := by
    rw [at_.grants]; rfl
  refine ⟨⟨lv,room,at_.bytes,pieces,sp,fs,at_.df,order⟩,?_⟩
  intro s w o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [sp] at r4; rw [obj] at r12; rw [at_.controls] at ctl
  rw [at_.bytes] at r3; rw [at_.gs] at r5
  have Pdef : Allocation.pushed (.descriptor .gate) v m=memStore (memStore (memStore m
      (word p.outer.args 7+56) ad.ptr) (p.outer.rsp-136+16) (qAddr p.map .gate 0)) (p.outer.rsp-136-8) (π.pc code 204) := by
    unfold Allocation.pushed Allocation.prepared
    rw [sp,obj,at_.desc,show p.outer.rsp-136+48=p.outer.rsp-88 by bv_omega,at_.tail48.1,at_.cursor,at_.stride,gateStart]; rfl
  have injQ := pushedLv.heap.window.injective
  rw [Pdef] at injQ
  have q2 := injOf injQ
  have q1 := injOf q2
  have q0 := injOf q1
  have r15' : word o.values 15=BitVec.ofNat 64 Weight.gate.values := by
    rw [r15,sp,obj,at_.desc,show p.outer.rsp-136+24=p.outer.rsp-112 by bv_omega,at_.configAt.1,
      loadApart (a:=p.outer.rsp-136) _ q0 (by goal_omega) (by goal_omega) (by goal_omega),at_.dimAt.1,
      loadApart (a:=word p.outer.args 6+4) _ q0 (by goal_omega) (by goal_omega) (by goal_omega)]
    have e := keptLoad lv.frame (b:=word p.outer.args 6) (n:=28) (by simp [keep]) (off:=4) (bits:=32) (by decide)
    change ((4096 : BitVec 32)*memLoad m (word p.outer.args 6+BitVec.ofNat 64 4) 32).setWidth 64=_
    rw [e,r.fields 4 11008 (by decide)]; decide
  have slotP : Fact p g (word p.outer.args 7+56) 64 ad.ptr (Allocation.pushed (.descriptor .gate) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
    rw [Pdef,loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q1 (by goal_omega) (by goal_omega) (by goal_omega),
      loadSame _ (by decide) (by decide) (lv.object.sub (by goal_omega) (by goal_omega))]
  have srcP : Fact p g (p.outer.rsp-120) 64 (qAddr p.map .gate 0) (Allocation.pushed (.descriptor .gate) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-120=p.outer.rsp-136+16 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]
    exact wrM 120 (by decide) (by decide)
  let gd : Grant := ⟨.descriptor .gate,word o.values 0,rs⟩
  have atR : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val (Allocation.pushed (.descriptor .gate) v m) →
      Fact p (g++[gd]) a bits val o.store := fun h => h.call r pushedLv out.keptCall out.keptAllocs
  have srcR := atR srcP
  have winR := out.window
  have seed : Family.Seed .gate o.values o.store (word o.values 0) p.map := by
    refine ⟨rfl,r3,?_,r15',?_,?_⟩
    · change memLoad o.store (word o.values 4+16) 64=_
      rw [r4,show p.outer.rsp-136+16=p.outer.rsp-120 by bv_omega,srcR.1]; rfl
    · change (word o.values 5).setWidth 32=64; rw [r5]; decide
    · intro k hk
      simp only [Family.reads,List.mem_cons,List.not_mem_nil,or_false] at hk
      subst hk
      rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]
      exact winR.readAt (by decide) (by omega)
  have access : word o.values 0≠0 → Writable Img.image.code o.store (word o.values 0) 512 := by
    intro nz
    have acc := (FileHeap.allocationAccess (out.live nz).heap.inv
      ((out.live nz).owns r (e:=gd) (List.mem_append_right _ List.mem_cons_self))).2
    rw [r.code] at acc; exact acc
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  rcases Family.dispatchWithPrefixes seed access winR.injective page s with
    ⟨z,u,span,stuck⟩|⟨nz,w24,out24,span,cur24,descs,fr24,kept,w₀,ex,k0⟩
  · exact .inl ⟨z,u,span.mono (by decide),stuck⟩
  · have lv22 : Live p (g++[gd]) H' o.store := out.live nz
    obtain ⟨kg,ksep⟩ := lv22.grantGeo r (e:=gd) (List.mem_append_right _ List.mem_cons_self)
    change (word o.values 0).toNat+512≤_ at kg
    change (word o.values 0).toNat+512≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at ksep
    have notOld : gd∉g := by
      intro h; have := List.mem_map_of_mem (f:=Grant.alloc) h; rw [at_.grants] at this; simp [gd] at this
    have fresh24 : ∀ x∈[(word o.values 0,512)], Fresh p (g++[gd]) g gateSlots x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx
      exact .inr (.inr ⟨gd,List.mem_append_right _ List.mem_cons_self,notOld,withinSelf _⟩)
    have pieces24 : ∀ x∈[(word o.values 0,512)], Piece p (g++[gd]) x := fun x hx => (fresh24 x hx).piece r lv22
    have lv24 := lv22.stores r fr24 pieces24
    have builtR := (at_.built.stores r lv (Allocation.pushFrame _ v m) fresh1).call r pushedLv out.keptCall
      out.keptAllocs (e:=gd)
    have builtS := builtR.add (atR slotP) (sealed':=g) (slots':=gateSlots) (fun e he => List.mem_append_left _ he)
      (fun e he => he) (fun o h => List.mem_cons_of_mem _ h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inl ⟨56,by decide,by decide,by decide,withinSelf _⟩))
    have built24 := builtS.stores r lv22 fr24 fresh24
    have descC : Content p (g++[gd]) [(gd.ptr,16*32)] (fun m => Descriptors m p.map gd.ptr .gate 32) out24 :=
      ⟨descs,Descriptors.stable _ _ _ _,fun x hx => by
        obtain rfl := List.mem_singleton.mp hx; right; right
        exact ⟨gd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩⟩
    have builtG := built24.add descC (sealed':=g++[gd]) (slots':=gateSlots) (fun e he => he)
      (fun e he => List.mem_append_left _ he) (fun o h => h)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact .inr (.inr ⟨gd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩))
    have move : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val m →
        (∀ y∈[(word p.outer.args 7+56,8),(p.outer.rsp-136+16,8),(p.outer.rsp-136-8,8)], NumDisjoint (a,bits/8) y) →
        NumDisjoint (a,bits/8) (word o.values 0,512) → Fact p (g++[gd]) a bits val out24 := by
      intro a bits val h a1 a2
      exact h.across r lv pieces (by rw [W1]; intro x hx; obtain rfl := List.mem_singleton.mp hx; exact a1)
        out nz fr24 pieces24
        (by intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact a2)
    have sharedD := move at_.sharedAt (by apart_all) (by goal_omega)
    have lessD := move at_.lessOne (by apart_all) (by goal_omega)
    have kk (i : Nat) (hi : i<Reg.count) (h : i∉Family.setupModified .gate++Family.modified .gate) :
        word w24 i hi=word o.values i hi := congrArg (Value.get 64) (kept.get i hi h)
    have k0w (i : Nat) (hi : i<Reg.count) (h : i∉Family.modified .gate) : word w24 i hi=word w₀ i hi :=
      congrArg (Value.get 64) (k0.get i hi h)
    obtain ⟨e7,e6⟩ := ex
    have atd : AtDown p (g++[gd]) (fun m => (C m ∧ Holds (word p.outer.args 7+56) 64 ad.ptr m) ∧
        Descriptors m p.map gd.ptr .gate 32) gd H' w24 out24 := by
      refine ⟨lv24,by rw [List.map_append,at_.grants]; rfl,List.mem_append_right _ List.mem_cons_self,builtG,sharedD,lessD,
        (k0w 7 (by decide) (by decide)).trans e7,?_,cur24.stride,cur24.count,(kk 3 (by decide) (by decide)).trans r3,
        ((kk 13 (by decide) (by decide)).trans r13).trans at_.r13,
        (kk 4 (by decide) (by decide)).trans r4,(kk 12 (by decide) (by decide)).trans r12,?_,?_⟩
      · rw [k0w 6 (by decide) (by decide),e6,r4,show p.outer.rsp-136+16=p.outer.rsp-120 by bv_omega]; exact srcR.1
      · rw [kept.get 22 (by decide) (by decide)]; exact out.df
      · exact (savedControls_of_kept kept (by decide) (by decide)).trans ctl
    exact .inr ⟨w24,out24,span,atd⟩

theorem AtGate.siteInputs {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {ad : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtGate p g C ad H v m) :
    SiteInputs p g H (.descriptor .gate) v m (Allocation.all.drop 7) :=
  (at_.siteAndLanding r).1

/-- The gate call, its null fault and its table. -/
theorem gateSite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {ad : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtGate p g C ad H v m) {n : Nat}
    (next : ∀ gd H' v' m', AtDown p (g++[gd]) (fun m => (C m ∧ Holds (word p.outer.args 7+56) 64 ad.ptr m) ∧
      Descriptors m p.map gd.ptr .gate 32) gd H' v' m' → Walk LL p s obs base n (g++[gd]) (block 24 (b24 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((240+n)+1))) g (block 21 (b21 π) v m s) :=
  (at_.siteInputs r).walkLanding (at_.siteAndLanding r).2 r mallocA obs base next

end ProvableZdr.Llama2c.MapWeights
