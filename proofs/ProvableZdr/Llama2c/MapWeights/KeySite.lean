import ProvableZdr.Llama2c.MapWeights.Landing
import ProvableZdr.Llama2c.MapWeights.QuerySite

/-! # The key-descriptor malloc (block 12) and its table (blocks 13–14)

The calling block installs the query table in the object and spills the layer count less
one, the query sizes and the key stride. A null result faults at the table's first
store. Otherwise the 32 key descriptors are written before the value malloc. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

def keySlots : List Nat := 32::earlySlots

/-- Registers and contents at the value-descriptor malloc (block 15). -/
structure AtValue (p : Plan) (g : List Grant) (C : KernelData → Prop) (kd : Grant) (H : HeapState) (v : Regs)
    (m : KernelData) : Prop where
  live : Live p g H m
  grants : g.map Grant.alloc=[.descriptor .tokens,.embedding,.descriptor .query,.descriptor .key]
  member : kd∈g
  built : Built p g g keySlots C m
  configAt : Fact p g (p.outer.rsp-112) 64 (word p.outer.args 6) m
  sharedAt : Fact p g (p.outer.rsp-92) 32 0 m
  dimAt : Fact p g (p.outer.rsp-136) 32 4096 m
  lessOne : Fact p g (p.outer.rsp-128) 64 31 m
  tail48 : Fact p g (p.outer.rsp-88) 64 (31*BitVec.ofNat 64 Weight.query.tensorBytes) m
  desc : word v 1=kd.ptr
  count : word v 6=BitVec.ofNat 64 Weight.query.values
  strideQ : word v 8=BitVec.ofNat 64 Weight.query.tensorBytes
  stride : word v 9=BitVec.ofNat 64 Weight.key.tensorBytes
  cursor : word v 14=qAddr p.map .key 0
  values : word v 15=BitVec.ofNat 64 Weight.key.values
  bytes : word v 3=512
  gs : word v 5=64
  r13 : word v 13=131072000
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  df : v[22].get 1=0
  controls : savedControls v=savedControls p.outer.args

theorem keyStart (map : BitVec 64) :
    qAddr map .query 0+BitVec.ofNat 64 Weight.query.tensorBytes+
      ((32-1 : BitVec 64).setWidth 32).setWidth 64*BitVec.ofNat 64 Weight.query.tensorBytes=qAddr map .key 0 := by
  have c : ((32-1 : BitVec 64).setWidth 32).setWidth 64=31 := by decide
  have t1 : Weight.tensor .query 0=140329216 := by decide
  have t2 : Weight.tensor .key 0=710754560 := by decide
  have tb : Weight.query.tensorBytes=17825792 := by decide
  rw [c]; unfold qAddr; rw [t1,t2,tb]; bv_omega

/-- Native admission and the two possible paths after its physical first RET. -/
theorem AtKey.siteAndLanding {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {qd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtKey p g C qd H v m) :
    SiteInputs p g H (.descriptor .key) v m (Allocation.all.drop 4) ∧
    SiteLanding p g H (.descriptor .key) v m 240 15 (b15 π)
      (fun kd => AtValue p (g++[kd]) (fun m => (C m ∧ Holds (word p.outer.args 7+32) 64 qd.ptr m) ∧
      Descriptors m p.map kd.ptr .key 32) kd) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  have cfgB : (word p.outer.args 6).toNat+28≤2^47 := r.config.1
  have objN : (word p.outer.args 7).toNat=(word p.outer.args 6).toNat+32 := by rw [r.destination]; goal_omega
  have W1 : (Allocation.descriptor .key).writes v++[(word v 4-8,8)]=[(word p.outer.args 7+32,8),(p.outer.rsp-136+8,8),
      (p.outer.rsp-136+64,8),(p.outer.rsp-136+56,8),(p.outer.rsp-136+48,8),(p.outer.rsp-136-8,8)] := by
    simp only [Allocation.writes,sp,obj]; rfl
  have fresh1 : ∀ x∈(Allocation.descriptor .key).writes v++[(word v 4-8,8)], Fresh p g g earlySlots x := by
    rw [W1]; intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inr (.inl ⟨32,by decide,by decide,by decide,withinSelf _⟩)
    all_goals exact .inl (by goal_omega)
  have pieces : ∀ x∈(Allocation.descriptor .key).writes v++[(word v 4-8,8)], Piece p g x :=
    fun x hx => (fresh1 x hx).piece r lv
  have pushedLv := lv.stores r (Allocation.pushFrame (.descriptor .key) v m) pieces
  have injP : AllInjective (Allocation.pushed (.descriptor .key) v m) := pushedLv.heap.window.injective
  unfold Allocation.pushed Allocation.prepared at injP
  rw [sp,obj] at injP
  have inj5 := injOf injP
  have inj4 := injOf inj5
  have inj3 := injOf inj4
  have inj2 := injOf inj3
  have inj1 := injOf inj2
  have inj0 := injOf inj1
  -- loads of the prepared store that skip its five stores
  have skip5 : ∀ {a : BitVec 64} {bits : Nat}, a.toNat+bits/8≤Memory.userLimit →
      (∀ y∈[(word p.outer.args 7+32,8),(p.outer.rsp-136+8,8),(p.outer.rsp-136+64,8),(p.outer.rsp-136+56,8),
        (p.outer.rsp-136+48,8)], NumDisjoint (a,bits/8) y) →
      memLoad (Allocation.prepared (.descriptor .key) v m) a bits=memLoad m a bits := by
    intro a bits la d
    simp only [List.forall_mem_cons,List.forall_mem_nil,List.not_mem_nil,false_implies,implies_true,and_true,forall_const] at d
    obtain ⟨d1,d2,d3,d4,d5⟩ := d
    unfold Allocation.prepared; rw [sp,obj]
    rw [loadApart _ inj4 la (by goal_omega) d5,loadApart _ inj3 la (by goal_omega) d4,loadApart _ inj2 la (by goal_omega) d3,
      loadApart _ inj1 la (by goal_omega) d2,loadApart _ inj0 la (by goal_omega) d1]
  have cfgP : memLoad (Allocation.prepared (.descriptor .key) v m) (word v 4+24) 64=word p.outer.args 6 := by
    rw [sp,show p.outer.rsp-136+24=p.outer.rsp-112 by bv_omega,skip5 (by goal_omega) (by apart_all),at_.configAt.1]
  have cfgM := (lv.heap.keepMapped (word p.outer.args 6,28) (List.mem_append_left _ (by simp [keep])))
  rw [Nat.max_eq_right (by dsimp only; decide)] at cfgM
  have room : Allocation.Room (.descriptor .key) v m := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [sp,show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]; exact win.readAt (by decide) (by omega)
    · rw [obj]; exact lv.object.sub (by goal_omega) (by goal_omega)
    · rw [sp,show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]; exact win.writeAt (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136+64=p.outer.rsp-BitVec.ofNat 64 72 by bv_omega]; exact win.writeAt (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136+56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]; exact win.writeAt (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136+48=p.outer.rsp-BitVec.ofNat 64 88 by bv_omega]; exact win.writeAt (by decide) (by decide)
    · rw [sp,show p.outer.rsp-136+24=p.outer.rsp-BitVec.ofNat 64 112 by bv_omega]; exact win.readAt (by decide) (by omega)
    · rw [cfgP]; exact cfgM.sub (by dsimp only; goal_omega) (by dsimp only; goal_omega)
    · rw [sp]; exact win.readAt (k:=136) (by decide) (by omega)
    · rw [sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]; exact win.writeAt (by decide) (by decide)
  have fs : word v 53=p.tp := (congrArg Prod.fst at_.controls).trans r.tls
  have order : g.map Grant.alloc++Allocation.descriptor .key::Allocation.all.drop 4=Allocation.all := by
    rw [at_.grants]; rfl
  refine ⟨⟨lv,room,at_.bytes,pieces,sp,fs,at_.df,order⟩,?_⟩
  intro s w o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [sp] at r4; rw [obj] at r12; rw [at_.controls] at ctl
  rw [at_.bytes] at r3; rw [at_.gs] at r5
  rw [at_.cursor,at_.stride,at_.layers,keyStart] at r14
  have r15' : word o.values 15=BitVec.ofNat 64 Weight.key.values := by
    rw [r15,sp,show p.outer.rsp-136+16=p.outer.rsp-120 by bv_omega,at_.headAt.1,
      show p.outer.rsp-136+24=word v 4+24 by rw [sp],cfgP,
      skip5 (a:=word p.outer.args 6+16) (bits:=32) (by goal_omega) (by apart_all),
      skip5 (a:=p.outer.rsp-136) (bits:=32) (by goal_omega) (by apart_all),at_.dimAt.1]
    have e := keptLoad lv.frame (b:=word p.outer.args 6) (n:=28) (by simp [keep]) (off:=16) (bits:=32) (by decide)
    change ((128 : BitVec 32)*memLoad m (word p.outer.args 6+BitVec.ofNat 64 16) 32*4096).setWidth 64=_
    rw [e,r.fields 16 32 (by decide)]; decide
  -- the words the calling block stores
  have Pdef : Allocation.pushed (.descriptor .key) v m=memStore (memStore (memStore (memStore (memStore (memStore m
      (word p.outer.args 7+32) qd.ptr) (p.outer.rsp-136+8) (31 : BitVec 64)) (p.outer.rsp-136+64)
      (BitVec.ofNat 64 Weight.query.values)) (p.outer.rsp-136+56) (BitVec.ofNat 64 Weight.query.tensorBytes))
      (p.outer.rsp-136+48) (31*BitVec.ofNat 64 Weight.query.tensorBytes)) (p.outer.rsp-136-8) (π.pc code 121) := by
    unfold Allocation.pushed Allocation.prepared
    rw [sp,obj,at_.desc,at_.layers,at_.count,at_.stride]
    rw [show ((32-1 : BitVec 64).setWidth 32).setWidth 64=(31 : BitVec 64) by decide]; rfl
  have injQ := pushedLv.heap.window.injective
  rw [Pdef] at injQ
  have q5 := injOf injQ
  have q4 := injOf q5
  have q3 := injOf q4
  have q2 := injOf q3
  have q1 := injOf q2
  have wrM (k : Nat) (hk : 8≤k) (hk' : k≤1168) : Writable Img.image.code m (p.outer.rsp-BitVec.ofNat 64 k) 8 :=
    win.writeAt hk' hk
  have slotP : Fact p g (word p.outer.args 7+32) 64 qd.ptr (Allocation.pushed (.descriptor .key) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q4 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q1 (by goal_omega) (by goal_omega) (by goal_omega),
      loadSame _ (by decide) (by decide) (lv.object.sub (by goal_omega) (by goal_omega))]
  have lessP : Fact p g (p.outer.rsp-128) 64 31 (Allocation.pushed (.descriptor .key) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q4 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q2 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-128=p.outer.rsp-136+8 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,show p.outer.rsp-136+8=p.outer.rsp-BitVec.ofNat 64 128 by bv_omega]
    exact wrM 128 (by decide) (by decide)
  have countP : Fact p g (p.outer.rsp-72) 64 (BitVec.ofNat 64 Weight.query.values) (Allocation.pushed (.descriptor .key) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q4 (by goal_omega) (by goal_omega) (by goal_omega),
      loadApart _ q3 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-72=p.outer.rsp-136+64 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,writable_memStore_iff,show p.outer.rsp-136+64=p.outer.rsp-BitVec.ofNat 64 72 by bv_omega]
    exact wrM 72 (by decide) (by decide)
  have strideP : Fact p g (p.outer.rsp-80) 64 (BitVec.ofNat 64 Weight.query.tensorBytes) (Allocation.pushed (.descriptor .key) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),loadApart _ q4 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-80=p.outer.rsp-136+56 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,writable_memStore_iff,writable_memStore_iff,
      show p.outer.rsp-136+56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]
    exact wrM 80 (by decide) (by decide)
  have tailP : Fact p g (p.outer.rsp-88) 64 (31*BitVec.ofNat 64 Weight.query.tensorBytes) (Allocation.pushed (.descriptor .key) v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inl (by goal_omega))
    rw [Pdef,loadApart _ q5 (by goal_omega) (by goal_omega) (by goal_omega),
      show p.outer.rsp-88=p.outer.rsp-136+48 by bv_omega,loadSame _ (by decide) (by decide)]
    rw [writable_memStore_iff,writable_memStore_iff,writable_memStore_iff,writable_memStore_iff,
      show p.outer.rsp-136+48=p.outer.rsp-BitVec.ofNat 64 88 by bv_omega]
    exact wrM 88 (by decide) (by decide)
  let kd : Grant := ⟨.descriptor .key,word o.values 0,rs⟩
  have atR : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val (Allocation.pushed (.descriptor .key) v m) →
      Fact p (g++[kd]) a bits val o.store := fun h => h.call r pushedLv out.keptCall out.keptAllocs
  have countR := atR countP
  have strideR := atR strideP
  have winR := out.window
  have seed : Family.Seed .key o.values o.store (word o.values 0) p.map := by
    refine ⟨rfl,r3,r14,r15',?_,?_⟩
    · change (word o.values 5).setWidth 32=64; rw [r5]; decide
    · intro k hk
      simp only [Family.reads,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl
      · rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 64=p.outer.rsp-BitVec.ofNat 64 72 by bv_omega]
        exact winR.readAt (by decide) (by omega)
      · rw [r4,show p.outer.rsp-136+BitVec.ofNat 64 56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]
        exact winR.readAt (by decide) (by omega)
  have access : word o.values 0≠0 → Writable Img.image.code o.store (word o.values 0) 512 := by
    intro nz
    have acc := (FileHeap.allocationAccess (out.live nz).heap.inv ((out.live nz).owns r (e:=kd) (List.mem_append_right _ List.mem_cons_self))).2
    rw [r.code] at acc; exact acc
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  rcases Family.dispatchWithPrefixes seed access winR.injective page s with
    ⟨z,u,span,stuck⟩|⟨nz,w15,out15,span,cur15,descs,fr15,kept,w₀,ex,k0⟩
  · exact .inl ⟨z,u,span.mono (by decide),stuck⟩
  · have lv13 : Live p (g++[kd]) H' o.store := out.live nz
    obtain ⟨kg,ksep⟩ := lv13.grantGeo r (e:=kd) (List.mem_append_right _ List.mem_cons_self)
    change (word o.values 0).toNat+512≤_ at kg
    change (word o.values 0).toNat+512≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at ksep
    have notOld : kd∉g := by
      intro h; have := List.mem_map_of_mem (f:=Grant.alloc) h; rw [at_.grants] at this; simp [kd] at this
    have fresh15 : ∀ x∈[(word o.values 0,512)], Fresh p (g++[kd]) g keySlots x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx; exact .inr (.inr ⟨kd,List.mem_append_right _ List.mem_cons_self,notOld,withinSelf _⟩)
    have pieces15 : ∀ x∈[(word o.values 0,512)], Piece p (g++[kd]) x := fun x hx => (fresh15 x hx).piece r lv13
    have lv15 := lv13.stores r fr15 pieces15
    have builtR := (at_.built.stores r lv (Allocation.pushFrame _ v m) fresh1).call r pushedLv out.keptCall
      out.keptAllocs (e:=kd)
    have builtS := builtR.add (atR slotP) (sealed':=g) (slots':=keySlots) (fun e he => List.mem_append_left _ he)
      (fun e he => he) (fun o h => List.mem_cons_of_mem _ h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inl ⟨32,by decide,by decide,by decide,withinSelf _⟩))
    have built15 := builtS.stores r lv13 fr15 fresh15
    have descC : Content p (g++[kd]) [(kd.ptr,16*32)] (fun m => Descriptors m p.map kd.ptr .key 32) out15 :=
      ⟨descs,Descriptors.stable _ _ _ _,fun x hx => by
        obtain rfl := List.mem_singleton.mp hx; right; right; exact ⟨kd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩⟩
    have builtV := built15.add descC (sealed':=g++[kd]) (slots':=keySlots) (fun e he => he)
      (fun e he => List.mem_append_left _ he) (fun o h => h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inr ⟨kd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩))
    have move : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits}, Fact p g a bits val m →
        (∀ y∈[(word p.outer.args 7+32,8),(p.outer.rsp-136+8,8),(p.outer.rsp-136+64,8),(p.outer.rsp-136+56,8),
          (p.outer.rsp-136+48,8),(p.outer.rsp-136-8,8)], NumDisjoint (a,bits/8) y) →
        NumDisjoint (a,bits/8) (word o.values 0,512) → Fact p (g++[kd]) a bits val out15 := by
      intro a bits val h a1 a2
      exact h.across r lv pieces (by rw [W1]; intro x hx; obtain rfl := List.mem_singleton.mp hx; exact a1)
        out nz fr15 pieces15
        (by intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact a2)
    have moveP : ∀ {a : BitVec 64} {bits : Nat} {val : BitVec bits},
        Fact p g a bits val (Allocation.pushed (.descriptor .key) v m) →
        NumDisjoint (a,bits/8) (word o.values 0,512) → Fact p (g++[kd]) a bits val out15 := by
      intro a bits val h a2
      exact h.afterCall r pushedLv rfl out nz fr15 pieces15
        (by intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact a2)
    have configV := move at_.configAt (by apart_all) (by goal_omega)
    have sharedV := move at_.sharedAt (by apart_all) (by goal_omega)
    have dimV := move at_.dimAt (by apart_all) (by goal_omega)
    have lessV := moveP lessP (by goal_omega)
    have tailV := moveP tailP (by goal_omega)
    have kk (i : Nat) (hi : i<Reg.count) (h : i∉Family.setupModified .key++Family.modified .key) :
        word w15 i hi=word o.values i hi := congrArg (Value.get 64) (kept.get i hi h)
    have k0w (i : Nat) (hi : i<Reg.count) (h : i∉Family.modified .key) : word w15 i hi=word w₀ i hi :=
      congrArg (Value.get 64) (k0.get i hi h)
    obtain ⟨e1,e6,e8⟩ := ex
    have atv : AtValue p (g++[kd]) (fun m => (C m ∧ Holds (word p.outer.args 7+32) 64 qd.ptr m) ∧
        Descriptors m p.map kd.ptr .key 32) kd H' w15 out15 := by
      refine ⟨lv15,by rw [List.map_append,at_.grants]; rfl,List.mem_append_right _ List.mem_cons_self,builtV,configV,sharedV,dimV,lessV,tailV,
        (k0w 1 (by decide) (by decide)).trans e1,?_,?_,cur15.stride,(kk 14 (by decide) (by decide)).trans r14,cur15.count,
        (kk 3 (by decide) (by decide)).trans r3,(kk 5 (by decide) (by decide)).trans r5,
        ((kk 13 (by decide) (by decide)).trans r13).trans at_.r13,
        (kk 4 (by decide) (by decide)).trans r4,(kk 12 (by decide) (by decide)).trans r12,?_,?_⟩
      · rw [k0w 6 (by decide) (by decide),e6,r4,show p.outer.rsp-136+64=p.outer.rsp-72 by bv_omega]; exact countR.1
      · rw [k0w 8 (by decide) (by decide),e8,r4,show p.outer.rsp-136+56=p.outer.rsp-80 by bv_omega]; exact strideR.1
      · rw [kept.get 22 (by decide) (by decide)]; exact out.df
      · exact (savedControls_of_kept kept (by decide) (by decide)).trans ctl
    exact .inr ⟨w15,out15,span,atv⟩

theorem AtKey.siteInputs {p : Plan} (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {qd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtKey p g C qd H v m) :
    SiteInputs p g H (.descriptor .key) v m (Allocation.all.drop 4) :=
  (at_.siteAndLanding r).1

/-- The key call, its null fault and the key table. -/
theorem keySite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {qd : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtKey p g C qd H v m) {n : Nat}
    (next : ∀ kd H' v' m', AtValue p (g++[kd]) (fun m => (C m ∧ Holds (word p.outer.args 7+32) 64 qd.ptr m) ∧
      Descriptors m p.map kd.ptr .key 32) kd H' v' m' → Walk LL p s obs base n (g++[kd]) (block 15 (b15 π) v' m' s)) :
    Walk LL p s obs base (16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((240+n)+1))) g (block 12 (b12 π) v m s) :=
  (at_.siteInputs r).walkLanding (at_.siteAndLanding r).2 r mallocA obs base next

end ProvableZdr.Llama2c.MapWeights
