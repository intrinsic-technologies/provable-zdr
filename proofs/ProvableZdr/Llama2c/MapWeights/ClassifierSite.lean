import ProvableZdr.Llama2c.MapWeights.SiteInputs
import ProvableZdr.Llama2c.MapWeights.UpSite
import ProvableZdr.Llama2c.MapWeights.ReturnExpiry

/-! # The classifier: branch, malloc, fill and the mapper's return (blocks 30–34, 32)

The unshared release flag selects the classifier malloc after installing the up table. A
null result faults at the classifier's first store. Otherwise the descriptor receives the
last tensor's two pointers, the epilogue installs it in the object, restores the six saved
registers and returns to the reader. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

theorem low8 {m : KernelData} {a : BitVec 64} (h : memLoad m a 32=0) : memLoad m a 8=0 := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  obtain rfl : i=0 := by omega
  rw [←storedByte_memLoad m a 0 (by decide : 0<32/8),h]; decide

def clsSlots : List Nat := 96::80::upSlots

/-- The mapper's return: the actual output with every grant and its content. -/
structure FinalAt (p : Plan) (g : List Grant) (C : KernelData → Prop) (o : Out) (H : HeapState) : Prop where
  live : Live p g H o.store
  built : Built p g g clsSlots C o.store
  grants : g.map Grant.alloc=Allocation.all
  abi : p.outer.Returns o
  df : o.values[22].get 1=0

theorem clsStart (map : BitVec 64) :
    BitVec.ofNat 64 Weight.up.tensorBytes+qAddr map .up 0+31*BitVec.ofNat 64 Weight.gate.tensorBytes=
      qAddr map .classifier 0 := by
  have t1 : Weight.tensor .up 0=5488066816 := by decide
  have t2 : Weight.tensor .classifier 0=7021084928 := by decide
  have tg : Weight.gate.tensorBytes=47906816 := by decide
  have tu : Weight.up.tensorBytes=47906816 := by decide
  unfold qAddr; rw [t1,t2,tg,tu]; bv_omega

theorem clsScale (map : BitVec 64) : qAddr map .classifier 0+131072000=scaleAddr map .classifier 0 := by
  have v : Weight.classifier.values=131072000 := by decide
  unfold scaleAddr; rw [v]; rfl

/-- The classifier's native inputs after the unshared branch has installed
    the up-projection table, at the start of block 33. -/
structure AtClassifier (p : Plan) (g : List Grant) (C : KernelData → Prop) (ud : Grant)
    (H : HeapState) (w : Regs) (m : KernelData) : Prop where
  live : Live p g H m
  grants : g.map Grant.alloc = Allocation.all.take 9
  built : Built p g g (80::upSlots) (fun k => C k ∧ Holds (word p.outer.args 7+80) 64 ud.ptr k) m
  sp : word w 4 = p.outer.rsp-136
  obj : word w 12 = word p.outer.args 7
  cursor : word w 14 = qAddr p.map .classifier 0
  r13 : word w 13 = 131072000
  df : w[22].get 1 = 0
  controls : savedControls w = savedControls p.outer.args

theorem AtCls.classifier {p g C ud H v m} (r : Ready p) (s : Frames) (at_ : AtCls p g C ud H v m) :
    ∃ w, MapperSteps 6 (block 30 (b30 π) v m s) (block 33 (b33 π) w (installUp v m) s) ∧
      AtClassifier p g C ud H w (installUp v m) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  have lv := at_.live
  have sp := at_.sp
  have obj := at_.obj
  have win := lv.heap.window
  have flag : Readable m (word v 4+44) 1 := by
    rw [sp,show p.outer.rsp-136+44=p.outer.rsp-BitVec.ofNat 64 92 by bv_omega]; exact win.readAt (by decide) (by omega)
  have separate : memLoad m (word v 4+44) 8=0 := by
    rw [sp,show p.outer.rsp-136+44=p.outer.rsp-92 by bv_omega]; exact low8 at_.sharedAt.1
  have slotW : Writable Img.image.code m (word v 12+80) 8 := by
    rw [obj]; exact lv.object.sub (by goal_omega) (by goal_omega)
  obtain ⟨w,start,w14,kept⟩ := classifierBranchWithPrefixes s flag separate slotW
  have kw (i : Nat) (hi : i<Reg.count) (h : i∉[14,19]) : word w i hi=word v i hi :=
    congrArg (Value.get 64) (kept.get i hi h)
  have sp' : word w 4=p.outer.rsp-136 := (kw 4 (by decide) (by decide)).trans sp
  have obj' : word w 12=word p.outer.args 7 := (kw 12 (by decide) (by decide)).trans obj
  have cur' : word w 14=qAddr p.map .classifier 0 := by rw [w14,at_.stride,at_.src,at_.tail,clsStart]
  have ctl' : savedControls w=savedControls p.outer.args := (savedControls_of_kept kept (by decide) (by decide)).trans at_.controls
  have r13' : word w 13=131072000 := (kw 13 (by decide) (by decide)).trans at_.r13
  have df' : w[22].get 1=0 := by rw [kept.get 22 (by decide) (by decide)]; exact at_.df
  -- the up table, installed by the branch
  have fr33 : KeptBytes m (installUp v m) [(word v 12+80,64/8)] := KeptBytes.store _ _ _
  have fresh33 : ∀ x∈[(word v 12+80,64/8)], Fresh p g g upSlots x := by
    intro x hx; obtain rfl := List.mem_singleton.mp hx; rw [obj]
    exact .inr (.inl ⟨80,by decide,by decide,by decide,withinSelf _⟩)
  have lv33 := lv.stores r fr33 (fun x hx => (fresh33 x hx).piece r lv)
  have slot80 : Fact p g (word p.outer.args 7+80) 64 ud.ptr (installUp v m) := by
    refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
    unfold installUp; rw [obj,at_.desc]
    exact loadSame _ (by decide) (by decide) (lv.object.sub (by goal_omega) (by goal_omega))
  have built33 := (at_.built.stores r lv fr33 fresh33).add slot80 (sealed':=g) (slots':=80::upSlots) (fun e he => he)
    (fun e he => he) (fun o h => List.mem_cons_of_mem _ h)
    (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact .inr (.inl ⟨80,by decide,by decide,by decide,withinSelf _⟩))
  exact ⟨w,start,lv33,at_.grants,built33,sp',obj',cur',r13',df',ctl'⟩

private theorem AtClassifier.admission {p g C ud H w m} (r : Ready p) (site : AtClassifier p g C ud H w m) :
    SiteInputs p g H (.descriptor .classifier) w m [] ∧
    (∀ x∈(Allocation.descriptor .classifier).writes w++[(word w 4-8,8)], Fresh p g g (80::upSlots) x) := by
  have win33 := site.live.heap.window
  have room : Allocation.Room (.descriptor .classifier) w m := by
    change Writable _ _ _ _; rw [site.sp,show p.outer.rsp-136-8=p.outer.rsp-BitVec.ofNat 64 144 by bv_omega]
    exact win33.writeAt (by decide) (by decide)
  have fresh1 : ∀ x∈(Allocation.descriptor .classifier).writes w++[(word w 4-8,8)], Fresh p g g (80::upSlots) x := by
    intro x hx
    simp only [Allocation.writes,List.nil_append,List.mem_singleton] at hx
    subst hx; rw [site.sp]; exact .inl (by goal_omega)
  have pieces : ∀ x∈(Allocation.descriptor .classifier).writes w++[(word w 4-8,8)], Piece p g x :=
    fun x hx => (fresh1 x hx).piece r site.live
  have fs : word w 53=p.tp := (congrArg Prod.fst site.controls).trans r.tls
  have order : g.map Grant.alloc++[Allocation.descriptor .classifier]=Allocation.all := by
    rw [site.grants]; rfl
  exact ⟨⟨site.live,room,trivial,pieces,site.sp,fs,site.df,order⟩,fresh1⟩

theorem AtClassifier.inputs {p g C ud H w m} (r : Ready p) (site : AtClassifier p g C ud H w m) :
    SiteInputs p g H (.descriptor .classifier) w m [] := (site.admission r).1

/-- The final block returns the selected classifier heap and the full
    weights object after restoring the saved registers. -/
def AtEpilogue (p : Plan) (g : List Grant) (C : KernelData → Prop) (ud cd : Grant)
    (J : HeapState) (v : Regs) (m : KernelData) : Prop :=
  ∃ o : Out, (block 32 (b32 π) v m []).blockStep Img.image = .done o ∧
    FinalAt p (g++[cd]) (fun k => ((C k ∧ Holds (word p.outer.args 7+80) 64 ud.ptr k) ∧
      Descriptors k p.map cd.ptr .classifier 1) ∧ Holds (word p.outer.args 7+96) 64 cd.ptr k) o J

theorem AtClassifier.siteAndLanding {p g C ud H w m} (r : Ready p)
    (site : AtClassifier p g C ud H w m) (sv : ∀ k, C k → Saves p k) :
    SiteInputs p g H (.descriptor .classifier) w m [] ∧
    SiteLanding p g H (.descriptor .classifier) w m 5 32 (b32 π) (AtEpilogue p g C ud) := by
  obtain ⟨low,high,abv,objAbove,objTop⟩ := r.geo
  obtain ⟨inputs,fresh1⟩ := site.admission r
  have pieces := inputs.pieces
  refine ⟨inputs,?_⟩
  intro s w' o rs H' out
  obtain ⟨r4,r12,ctl,r3,r5,r13,r14,r15⟩ := out.regs
  simp only [Allocation.rbxOf,Allocation.rbpOf,Allocation.r14Of,Allocation.r15Of] at r3 r5 r14 r15
  rw [site.sp] at r4; rw [site.obj] at r12; rw [site.controls] at ctl; rw [site.r13] at r13; rw [site.cursor] at r14
  have pushedLv := site.live.stores r (Allocation.pushFrame (.descriptor .classifier) w m) pieces
  let cd : Grant := ⟨.descriptor .classifier,word o.values 0,rs⟩
  have builtR := (site.built.stores r site.live (Allocation.pushFrame _ w _) fresh1).call r pushedLv out.keptCall
    out.keptAllocs (e:=cd)
  have winR := out.window
  have page : (Memory.space o.store).mappingAt? 0=none := out.perms.zero.trans r.nullPage
  have save : Writable Img.image.code o.store (word o.values 4+32) 8 := by
    rw [r4,show p.outer.rsp-136+32=p.outer.rsp-BitVec.ofNat 64 104 by bv_omega]; exact winR.writeAt (by decide) (by decide)
  have access : word o.values 0≠0 → Writable Img.image.code o.store (word o.values 0) 8 ∧
      Writable Img.image.code o.store (word o.values 0+8) 8 := by
    intro nz
    obtain ⟨cg,_⟩ := (out.live nz).grantGeo r (e:=cd) (List.mem_append_right _ List.mem_cons_self)
    change (word o.values 0).toNat+16≤_ at cg
    have acc := (FileHeap.allocationAccess (out.live nz).heap.inv
      ((out.live nz).owns r (e:=cd) (List.mem_append_right _ List.mem_cons_self))).2
    rw [r.code] at acc
    change Writable _ o.store (word o.values 0) 16 at acc
    exact ⟨acc.sub (Nat.le_refl _) (Nat.add_le_add_left (show 8≤16 by decide) _),
      acc.sub (by goal_omega) (by goal_omega)⟩
  rcases Classifier.dispatch s page save access with ⟨z,stuck⟩|⟨nz,w32,⟨k34,hk34,steps34⟩,w14',kept34⟩
  · exact .inl ⟨z,_,⟨0,by decide,.zero _,fun _ h => by omega⟩,stuck⟩
  · have lv34 : Live p (g++[cd]) H' o.store := out.live nz
    obtain ⟨cg,csep⟩ := lv34.grantGeo r (e:=cd) (List.mem_append_right _ List.mem_cons_self)
    change (word o.values 0).toNat+16≤_ at cg
    change (word o.values 0).toNat+16≤p.outer.rsp.toNat-1168 ∨ p.outer.rsp.toNat+p.above≤(word o.values 0).toNat at csep
    have notOld : cd∉g := by
      intro h; have := List.mem_map_of_mem (f:=Grant.alloc) h; rw [site.grants] at this; simp [Allocation.all,cd] at this
    have e8 : (word o.values 0+8).toNat=(word o.values 0).toNat+8 :=
      toNat_add_ofNat (n:=16) (by unfold Memory.userLimit; omega) (by decide)
    have fr32 : KeptBytes o.store (Classifier.finishPair o.values o.store)
        ([(word o.values 0,64/8)]++[(word o.values 4+32,64/8)]++[(word o.values 0+8,64/8)]) :=
      ((KeptBytes.store _ _ _).trans (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _)
    have fresh32 : ∀ x∈[(word o.values 0,64/8)]++[(word o.values 4+32,64/8)]++[(word o.values 0+8,64/8)],
        Fresh p (g++[cd]) g (80::upSlots) x := by
      intro x hx
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hx
      rcases hx with rfl|rfl|rfl
      · exact .inr (.inr ⟨cd,List.mem_append_right _ List.mem_cons_self,notOld,
          ⟨Nat.le_refl _,show (word o.values 0).toNat+8≤(word o.values 0).toNat+16 by omega⟩⟩)
      · rw [r4]; exact .inl (by goal_omega)
      · exact .inr (.inr ⟨cd,List.mem_append_right _ List.mem_cons_self,notOld,
          ⟨show (word o.values 0).toNat≤(word o.values 0+8).toNat by omega,
            show (word o.values 0+8).toNat+8≤(word o.values 0).toNat+16 by omega⟩⟩)
    have lv32 := lv34.stores r fr32 (fun x hx => (fresh32 x hx).piece r lv34)
    have built32 := builtR.stores r lv34 fr32 fresh32
    have inj : AllInjective (memStore (memStore (memStore o.store (word o.values 0) (word o.values 14))
        (word o.values 4+32) (word o.values 0)) (word o.values 0+8) (word o.values 14+word o.values 13)) :=
      lv32.heap.window.injective
    have i2 := injOf inj
    have i1 := injOf i2
    obtain ⟨accQ,accS⟩ := access nz
    have q0v : memLoad (Classifier.finishPair o.values o.store) (word o.values 0) 64=qAddr p.map .classifier 0 := by
      unfold Classifier.finishPair
      rw [loadApart _ i2 (by goal_omega) (by goal_omega) (by goal_omega),
        loadApart _ i1 (by goal_omega) (by rw [r4]; goal_omega) (by rw [r4]; goal_omega),
        loadSame _ (by decide) (by decide) accQ,r14]
    have s0v : memLoad (Classifier.finishPair o.values o.store) (word o.values 0+8) 64=scaleAddr p.map .classifier 0 := by
      unfold Classifier.finishPair
      rw [loadSame _ (by decide) (by decide) ((writable_memStore_iff _).mpr ((writable_memStore_iff _).mpr accS)),
        r14,r13,clsScale]
    have spill : memLoad (Classifier.finishPair o.values o.store) (p.outer.rsp-136+32) 64=word o.values 0 := by
      unfold Classifier.finishPair
      rw [loadApart _ i2 (by goal_omega) (by goal_omega) (by goal_omega),←r4,
        loadSame _ (by decide) (by decide) ((writable_memStore_iff _).mpr save)]
    have descC : Content p (g++[cd]) [(cd.ptr,16*1)] (fun m => Descriptors m p.map cd.ptr .classifier 1)
        (Classifier.finishPair o.values o.store) := by
      refine ⟨⟨fun i hi => ?_,fun i hi => ?_⟩,Descriptors.stable _ _ _ _,fun x hx => ?_⟩
      · obtain rfl : i=0 := by omega
        show memLoad _ (word o.values 0+BitVec.ofNat 64 (16*0)) 64=_
        rw [show word o.values 0+BitVec.ofNat 64 (16*0)=word o.values 0 by bv_omega]; exact q0v
      · obtain rfl : i=0 := by omega
        show memLoad _ (word o.values 0+BitVec.ofNat 64 (16*0)+8) 64=_
        rw [show word o.values 0+BitVec.ofNat 64 (16*0)+8=word o.values 0+8 by bv_omega]; exact s0v
      · obtain rfl := List.mem_singleton.mp hx
        exact .inr (.inr ⟨cd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩)
    have builtD := built32.add descC (sealed':=g++[cd]) (slots':=80::upSlots) (fun e he => he)
      (fun e he => List.mem_append_left _ he) (fun o h => h)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact .inr (.inr ⟨cd,List.mem_append_right _ List.mem_cons_self,withinSelf _⟩))
    have k32 (i : Nat) (hi : i<Reg.count) (h : i∉[14]) : word w32 i hi=word o.values i hi :=
      congrArg (Value.get 64) (kept34.get i hi h)
    have w4 : word w32 4=p.outer.rsp-136 := (k32 4 (by decide) (by decide)).trans r4
    have w12 : word w32 12=word p.outer.args 7 := (k32 12 (by decide) (by decide)).trans r12
    have ctl32 : savedControls w32=savedControls p.outer.args :=
      (savedControls_of_kept kept34 (by decide) (by decide)).trans ctl
    have df32 : w32[22].get 1=0 := by rw [kept34.get 22 (by decide) (by decide)]; exact out.df
    have win32 := lv32.heap.window
    have slotRead : Readable (Classifier.finishPair o.values o.store) (word w32 4+32) 8 := by
      rw [w4,show p.outer.rsp-136+32=p.outer.rsp-BitVec.ofNat 64 104 by bv_omega]; exact win32.readAt (by decide) (by omega)
    have slotWrite : Writable Img.image.code (Classifier.finishPair o.values o.store) (word w32 12+96) 8 := by
      rw [w12]; exact lv32.object.sub (by goal_omega) (by goal_omega)
    have instEq : Classifier.install w32 (Classifier.finishPair o.values o.store)=
        memStore (Classifier.finishPair o.values o.store) (word p.outer.args 7+96) (word o.values 0) := by
      unfold Classifier.install; rw [w12,w4,spill]
    have frI : KeptBytes (Classifier.finishPair o.values o.store) (Classifier.install w32 (Classifier.finishPair o.values o.store))
        [(word p.outer.args 7+96,64/8)] := by
      rw [instEq]; exact KeptBytes.store _ _ _
    have freshI : ∀ x∈[(word p.outer.args 7+96,64/8)], Fresh p (g++[cd]) (g++[cd]) (80::upSlots) x := by
      intro x hx; obtain rfl := List.mem_singleton.mp hx
      exact .inr (.inl ⟨96,by decide,by decide,by decide,withinSelf _⟩)
    have lvI := lv32.stores r frI (fun x hx => (freshI x hx).piece r lv32)
    have slot96 : Fact p (g++[cd]) (word p.outer.args 7+96) 64 cd.ptr
        (Classifier.install w32 (Classifier.finishPair o.values o.store)) := by
      refine Fact.mk ?_ (by goal_omega) (.inr (.inl (by goal_omega)))
      rw [instEq]; exact loadSame _ (by decide) (by decide) (lv32.object.sub (by goal_omega) (by goal_omega))
    have builtI := (builtD.stores r lv32 frI freshI).add slot96 (sealed':=g++[cd]) (slots':=clsSlots) (fun e he => he)
      (fun e he => he) (fun o h => List.mem_cons_of_mem _ h)
      (fun x hx => by
        obtain rfl := List.mem_singleton.mp hx
        exact .inr (.inl ⟨96,by decide,by decide,by decide,withinSelf _⟩))
    have savesI := sv _ builtI.holds.1.1.1
    have winI := lvI.heap.window
    have footer : Classifier.Footer p.outer w32 (Classifier.install w32 (Classifier.finishPair o.values o.store)) := by
      obtain ⟨s8,s16,s24,s32,s40,s48⟩ := savesI
      refine ⟨?_,?_,?_,r.ret.2,?_,?_,?_,?_,?_,?_,ctl32⟩
      · intro k hk
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
        rw [w4]
        rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · rw [show p.outer.rsp-136+BitVec.ofNat 64 88=p.outer.rsp-BitVec.ofNat 64 48 by bv_omega]
          exact winI.readAt (by decide) (by omega)
        · rw [show p.outer.rsp-136+BitVec.ofNat 64 96=p.outer.rsp-BitVec.ofNat 64 40 by bv_omega]
          exact winI.readAt (by decide) (by omega)
        · rw [show p.outer.rsp-136+BitVec.ofNat 64 104=p.outer.rsp-BitVec.ofNat 64 32 by bv_omega]
          exact winI.readAt (by decide) (by omega)
        · rw [show p.outer.rsp-136+BitVec.ofNat 64 112=p.outer.rsp-BitVec.ofNat 64 24 by bv_omega]
          exact winI.readAt (by decide) (by omega)
        · rw [show p.outer.rsp-136+BitVec.ofNat 64 120=p.outer.rsp-BitVec.ofNat 64 16 by bv_omega]
          exact winI.readAt (by decide) (by omega)
        · rw [show p.outer.rsp-136+BitVec.ofNat 64 128=p.outer.rsp-BitVec.ofNat 64 8 by bv_omega]
          exact winI.readAt (by decide) (by omega)
        · rw [show p.outer.rsp-136+BitVec.ofNat 64 136=p.outer.rsp-BitVec.ofNat 64 0 by bv_omega]
          exact winI.readAt (by decide) (by omega)
      · rw [w4]; bv_omega
      · rw [w4,show p.outer.rsp-136+136=p.outer.rsp by bv_omega]
        have kept : BytesKept p.outer.mem (Classifier.install w32 (Classifier.finishPair o.values o.store))
            [(p.outer.rsp,104)] := keptMono lvI.frame (fun x hx => by obtain rfl := List.mem_singleton.mp hx; simp [keep])
        exact stableWord (b:=p.outer.rsp) (n:=104) (memLoad p.outer.mem p.outer.rsp 64) (by goal_omega)
          ⟨Nat.le_refl _,by dsimp only; omega⟩ _ _ rfl kept
      · rw [w4,show p.outer.rsp-136+88=p.outer.rsp-48 by bv_omega]; exact s48
      · rw [w4,show p.outer.rsp-136+96=p.outer.rsp-40 by bv_omega]; exact s40
      · rw [w4,show p.outer.rsp-136+104=p.outer.rsp-32 by bv_omega]; exact s32
      · rw [w4,show p.outer.rsp-136+112=p.outer.rsp-24 by bv_omega]; exact s24
      · rw [w4,show p.outer.rsp-136+120=p.outer.rsp-16 by bv_omega]; exact s16
      · rw [w4,show p.outer.rsp-136+128=p.outer.rsp-8 by bv_omega]; exact s8
    obtain ⟨o',path,abi,store,df'⟩ := Classifier.epilogueBlock slotRead slotWrite footer
    have fa : FinalAt p (g++[cd]) (fun m => ((C m ∧ Holds (word p.outer.args 7+80) 64 ud.ptr m) ∧
        Descriptors m p.map cd.ptr .classifier 1) ∧ Holds (word p.outer.args 7+96) 64 cd.ptr m) o' H' := by
      refine ⟨by rw [store]; exact lvI,by rw [store]; exact builtI,by rw [List.map_append,site.grants]; rfl,abi,?_⟩
      rw [df']; exact df32
    exact .inr ⟨w32,_,MapperSteps.ofBlockPrefix lookup rfl steps34 hk34
      (Nat.le_trans hk34 (by decide : 5 ≤ max 1 (((ir π).counts 34).length-0))),o',path,fa⟩

theorem AtCls.siteInputs {p : Plan} (r : Ready p) (s : Frames)
    {g : List Grant} {C : KernelData → Prop} {ud : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtCls p g C ud H v m) :
    ∃ w, StepsLe Img.image 6 (block 30 (b30 π) v m s) (block 33 (b33 π) w (installUp v m) s) ∧
      SiteInputs p g H (.descriptor .classifier) w (installUp v m) [] := by
  obtain ⟨w,path,site⟩ := at_.classifier r s
  exact ⟨w,path.steps,site.inputs r⟩

/-- From the classifier branch to the mapper's return to the reader. -/
theorem finalSite (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {LL : Lifting Img.image K} {p : Plan} {s : Frames}
    {α : Type} (obs : KernelState → Decision → List α) (base : List α) (r : Ready p)
    {g : List Grant} {C : KernelData → Prop} {ud : Grant} {H : HeapState} {v : Regs} {m : KernelData}
    (at_ : AtCls p g C ud H v m) (sv : ∀ m, C m → Saves p m)
    (post : ∀ cd H' (o : Out), FinalAt p (g++[cd]) (fun m => ((C m ∧ Holds (word p.outer.args 7+80) 64 ud.ptr m) ∧
        Descriptors m p.map cd.ptr .classifier 1) ∧ Holds (word p.outer.args 7+96) 64 cd.ptr m) o H' →
      Returned p o (observed (g++[cd]))) :
    Walk LL p s obs base (6+(16+(callsBudget Img.image "malloc" Allocation.allocSpec 0+((5+10)+1)))) g
      (block 30 (b30 π) v m s) := by
  obtain ⟨w,⟨k,hk,steps,_⟩,site⟩ := at_.classifier r s
  obtain ⟨inputs,span⟩ := site.siteAndLanding r sv
  have call := inputs.walkLanding (s:=s) span r mallocA obs base (n:=10) (by
    rintro cd J v' m' ⟨o,path,fa⟩
    exact mapperReturn (L:=LL) (ExecWithin.doneAt lookup path (by decide)) rfl s (fun loc => loc _ _ 32 _ lookup rfl) (post cd J o fa))
  exact (CallsInvariant.steps (fun loc => loc "memory_map_weights" _ 30 _ lookup rfl) steps call).mono (by omega)

end ProvableZdr.Llama2c.MapWeights
