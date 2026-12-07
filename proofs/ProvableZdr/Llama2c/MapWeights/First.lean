import ProvableZdr.Llama2c.MapWeights.Content
import ProvableZdr.Llama2c.MapWeights.Initial
import ProvableZdr.Llama2c.MapWeights.Dispatch

/-! # From the mapper's entry to its first malloc (block 2)

The prologue saves six registers, spills two locals, stores the dimension and head count,
installs the attention RMS pointer and the division spill. `AtTokens` is the state at the
tokens-descriptor malloc: `Live`, the saved registers, the RMS slot and the register file. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Img.Fn.memory_map_weights

/-- Nat-level geometry of the reader's window and the object. -/
structure Geo (p : Plan) : Prop where
  low : 1168≤p.outer.rsp.toNat
  high : p.outer.rsp.toNat+p.above≤2^47
  above : 104≤p.above
  objAbove : p.outer.rsp.toNat≤(word p.outer.args 7).toNat
  objTop : (word p.outer.args 7).toNat+104≤p.outer.rsp.toNat+p.above

theorem Ready.geo {p} (r : Ready p) : Geo p := by
  have w := r.window
  have b : (p.outer.rsp-BitVec.ofNat 64 1168).toNat=p.outer.rsp.toNat-1168 := w.base
  have low := w.low
  have high := w.high
  have inside := r.objectInFrame
  have apart := r.objectApart
  unfold Memory.userLimit at high
  unfold Within at inside; unfold NumDisjoint at apart
  dsimp only at inside apart
  rw [b] at inside
  have b' : (p.outer.rsp-1168).toNat=p.outer.rsp.toNat-1168 := b
  rw [b'] at apart
  exact ⟨low,high,r.callerWords,by omega,by omega⟩

/-- Discharge numeric disjointness and containment of concrete stack, object and
    allocation ranges from `Nat` facts in the context. -/
macro "ranges_omega" : tactic => `(tactic| (
  simp only [NumDisjoint,Within,Memory.userLimit,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.ofNat_eq_ofNat,
    Nat.reducePow,Nat.reduceMod] at *
  omega))

/-! ## Stable loads -/

theorem stableWord {b a : BitVec 64} {n bits : Nat} (val : BitVec bits) (low : b.toNat+n≤Memory.userLimit)
    (sub : Within (a,bits/8) (b,n)) : Stable [(b,n)] (fun m => memLoad m a bits=val) := by
  intro m m' c kept
  have k := keptCover kept (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact low)
    (F:=[(a,bits/8)]) (fun y hy => by obtain rfl := List.mem_singleton.mp hy; exact ⟨_,List.mem_cons_self,sub⟩)
  have e := keptLoad k List.mem_cons_self (off:=0) (bits:=bits) (by omega)
  simp only [BitVec.add_zero] at e
  exact e.trans c

theorem Stable.both {F : List Range} {C D : KernelData → Prop} (h : Stable F C) (k : Stable F D) :
    Stable F (fun m => C m ∧ D m) := fun m m' c kept => ⟨h m m' c.1 kept,k m m' c.2 kept⟩

theorem Stable.widen {F G : List Range} {C : KernelData → Prop} (h : Stable F C) (sub : ∀ x∈F, x∈G) :
    Stable G C := fun m m' c kept => h m m' c (keptMono kept sub)

/-! ## The saved registers -/

abbrev savesRange (p : Plan) : Range := (p.outer.rsp-48,48)

def Saves (p : Plan) (m : KernelData) : Prop :=
  memLoad m (p.outer.rsp-8) 64=word p.outer.args 15 ∧ memLoad m (p.outer.rsp-16) 64=word p.outer.args 14 ∧
  memLoad m (p.outer.rsp-24) 64=word p.outer.args 13 ∧ memLoad m (p.outer.rsp-32) 64=word p.outer.args 12 ∧
  memLoad m (p.outer.rsp-40) 64=word p.outer.args 5 ∧ memLoad m (p.outer.rsp-48) 64=word p.outer.args 3

theorem Saves.stable {p} (g : Geo p) : Stable [savesRange p] (Saves p) := by
  obtain ⟨low,high,_,_,_⟩ := g
  have bound : (p.outer.rsp-48).toNat+48≤Memory.userLimit := by unfold Memory.userLimit; ranges_omega
  refine (stableWord _ bound ?_).both ((stableWord _ bound ?_).both ((stableWord _ bound ?_).both
    ((stableWord _ bound ?_).both ((stableWord _ bound ?_).both (stableWord _ bound ?_))))) <;> ranges_omega

theorem Saves.atSaved {p} (r : Ready p) : Saves p (RunState.saved p.outer) := by
  have room : StackWords.Room 6 p.outer := r.window.room _ rfl rfl (by decide) (by have := r.callerWords; omega)
  have ok : ∀ pair∈RunState.savedWords p.outer, pair.1≠0 := by
    intro pair h; simp only [RunState.savedWords,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
  have at_ (i : Fin 7) := StackWords.save_load p.outer room i (RunState.savedWords p.outer) p.outer.mem rfl ok
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact at_ 1
  · exact at_ 2
  · exact at_ 3
  · exact at_ 4
  · exact at_ 5
  · exact at_ 6

/-! ## Loads through store chains -/

theorem injOf {m : KernelData} {b : BitVec 64} {n : Nat} {x : BitVec n} (h : AllInjective (memStore m b x)) :
    AllInjective m := AllInjective.of_space (space_memStore m b x).symm h

theorem loadApart {m : KernelData} {a b : BitVec 64} {n k : Nat} (x : BitVec k) (inj : AllInjective m)
    (la : a.toNat+n/8≤Memory.userLimit) (lb : b.toNat+k/8≤Memory.userLimit) (d : NumDisjoint (a,n/8) (b,k/8)) :
    memLoad (memStore m b x) a n=memLoad m a n :=
  memLoad_memStore_apart_kernel m x la (inj.apart la lb d)

theorem loadSame {m : KernelData} {a : BitVec 64} {n : Nat} (x : BitVec n) (hn : n%8=0) (h128 : n≤128)
    (wr : Writable Img.image.code m a (n/8)) : memLoad (memStore m a x) a n=x :=
  memLoad_memStore_kernel Img.image.code m a hn h128 x wr

theorem writableOf {m : KernelData} {b a : BitVec 64} {n k : Nat} {x : BitVec n}
    (h : Writable Img.image.code (memStore m b x) a k) : Writable Img.image.code m a k :=
  (writable_memStore_iff x).mp h

/-! ## Single-word facts -/

def Holds (a : BitVec 64) (bits : Nat) (val : BitVec bits) (m : KernelData) : Prop := memLoad m a bits=val

/-- A word of the frame, the object or a grant with its value. -/
abbrev Fact (p : Plan) (g : List Grant) (a : BitVec 64) (bits : Nat) (val : BitVec bits) (m : KernelData) :=
  Content p g [(a,bits/8)] (Holds a bits val) m

theorem Fact.mk {p g a bits val m} (h : memLoad m a bits=val) (low : a.toNat+bits/8≤Memory.userLimit)
    (ret : Retained p g (a,bits/8)) : Fact p g a bits val m :=
  ⟨h,stableWord val low ⟨Nat.le_refl _,Nat.le_refl _⟩,fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact ret⟩

theorem Fact.load {p g a bits val m} (h : Fact p g a bits val m) : memLoad m a bits=val := h.1

/-! ## Entry to block 2 -/

abbrev rmsAtt (p : Plan) := Holds (word p.outer.args 7+16) 64 (p.map+256)

structure AtTokens (p : Plan) (v : Regs) (m : KernelData) : Prop where
  live : Live p [] p.initial m
  saves : Content p [] [savesRange p] (Saves p) m
  rms : Content p [] [(word p.outer.args 7+16,8)] (rmsAtt p) m
  dimAt : Fact p [] (p.outer.rsp-136) 32 4096 m
  headAt : Fact p [] (p.outer.rsp-120) 32 128 m
  configAt : Fact p [] (p.outer.rsp-112) 64 (word p.outer.args 6) m
  sharedAt : Fact p [] (p.outer.rsp-92) 32 0 m
  headsAt : Fact p [] (p.outer.rsp-80) 32 32 m
  sp : word v 4=p.outer.rsp-136
  obj : word v 12=word p.outer.args 7
  cursor : word v 7=p.map+256
  dimLayers : word v 0=131072
  dim : word v 6=4096
  layers : word v 15=32
  config : word v 1=word p.outer.args 6
  df : v[22]=p.outer.args[22]
  controls : savedControls v=savedControls p.outer.args

theorem atTokensOfCounts {p v0 w} (r : Ready p) (task : CallsTaskEntry p.outer.mem p.tid)
    (started : Prologue.Started p.outer v0) (counts : Prologue.Counts v0 w)
    (cursor : word w 7=p.map+256) (weights : word w 12=word p.outer.args 7) :
    AtTokens p w (Prologue.setupStore v0 (Prologue.locals p.outer)) := by
  have geo := r.geo
  have sp0 := started.sp
  have obj0 := started.weights
  have objT := r.destination
  change word v0 4=p.outer.rsp-136 at sp0
  let L := Prologue.locals p.outer
  have k2 : KeptBytes (RunState.saved p.outer) (Prologue.setupStore v0 L)
      ([(p.outer.rsp-112,64/8)]++[(p.outer.rsp-92,32/8)]++[(word v0 4,32/8)]++[(word v0 4+56,32/8)]++
        [(word v0 12+16,64/8)]++[(word v0 4+16,32/8)]) :=
    (((((KeptBytes.store (RunState.saved p.outer) (p.outer.rsp-112) (word p.outer.args 6)).trans
      (KeptBytes.store _ (p.outer.rsp-92) ((word p.outer.args 1).setWidth 32))).trans
      (KeptBytes.store L (word v0 4) ((word v0 0).setWidth 32))).trans
      (KeptBytes.store _ (word v0 4+56) (memLoad L (word v0 6+12) 32))).trans
      (KeptBytes.store _ (word v0 12+16) (word v0 7))).trans (KeptBytes.store _ (word v0 4+16) (128 : BitVec 32))
  have saveFrame : KeptBytes p.outer.mem (RunState.saved p.outer) [directStack p] := by
    apply (KeptBytes.refl p.outer.mem [directStack p]).absorb (StackWords.save_kept ..)
    intro x hx
    obtain ⟨⟨i,val⟩,member,rfl⟩ := List.mem_map.mp hx
    have nz : i ≠ 0 := by
      intro z
      subst i
      simp [RunState.savedWords] at member
    have positive : i.val ≠ 0 := fun z => nz (Fin.ext z)
    have small := i.isLt
    have slot : Within (p.outer.rsp - BitVec.ofNat 64 (8*i.val),8) (directStack p) := by
      unfold Within
      change (p.outer.rsp - BitVec.ofNat 64 144).toNat ≤ _ ∧ _ ≤ (p.outer.rsp - BitVec.ofNat 64 144).toNat + 144
      rw [r.window.at_ (k := 8*i.val) (by omega), r.window.at_ (k := 144) (by decide)]
      have low := r.window.low
      omega
    refine ⟨_,List.mem_singleton_self _,slot.1,slot.2,?_⟩
    have room := r.window.high
    have low := r.window.low
    change (p.outer.rsp - BitVec.ofNat 64 144).toNat + 144 ≤ _
    rw [r.window.at_ (k := 144) (by decide)]
    omega
  have fr := saveFrame.trans k2
  obtain ⟨low,high,abv,objAbove,objTop⟩ := geo
  have live := (Live.start r task).stores r fr (by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hx
    unfold Piece
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | exact .inl (withinSelf _)
      | (left; (try rw [sp0]); ranges_omega)
      | (right; left; rw [obj0]; ranges_omega))
  have injS : AllInjective (RunState.saved p.outer) := AllInjective.of_space (savesInScratch r).space r.window.injective
  have savesKept : BytesKept (RunState.saved p.outer) (Prologue.setupStore v0 L) [savesRange p] := by
    apply keptApart k2 injS
    · intro x hx; obtain rfl := List.mem_singleton.mp hx; ranges_omega
    · intro x hx
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> (try rw [sp0]) <;> (try rw [obj0]) <;> ranges_omega
    · intro x hx y hy
      obtain rfl := List.mem_singleton.mp hx
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl <;> (try rw [sp0]) <;> (try rw [obj0]) <;> ranges_omega
  have geo : Geo p := ⟨low,high,abv,objAbove,objTop⟩
  have injM : AllInjective (Prologue.setupStore v0 L) := live.heap.window.injective
  have spaceR : Memory.space (Prologue.setupStore v0 L)=Memory.space (Prologue.rmsStore v0 L) := by
    unfold Prologue.setupStore; rw [space_memStore]
  have wrObj : Writable Img.image.code (Prologue.headStore v0 L) (word v0 12+16) 8 := by
    have h := live.object.sub (b:=word p.outer.args 7+16) (k:=8) (by ranges_omega) (by ranges_omega)
    rw [obj0]; unfold Prologue.setupStore Prologue.rmsStore at h; simpa only [writable_memStore_iff] using h
  have atR : memLoad (Prologue.rmsStore v0 L) (word v0 12+16) 64=word v0 7 :=
    memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wrObj
  have keptR : BytesKept (Prologue.rmsStore v0 L) (Prologue.setupStore v0 L) [(word p.outer.args 7+16,8)] := by
    apply keptApart (KeptBytes.store _ (word v0 4+16) (128 : BitVec 32)) (AllInjective.of_space spaceR.symm injM)
    · intro x hx; obtain rfl := List.mem_singleton.mp hx; ranges_omega
    · intro x hx; obtain rfl := List.mem_singleton.mp hx; rw [sp0]; ranges_omega
    · intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; rw [sp0]; ranges_omega
  have rmsStable : Stable [(word p.outer.args 7+16,8)] (rmsAtt p) :=
    stableWord (p.map+256) (by ranges_omega) ⟨Nat.le_refl _,Nat.le_refl _⟩
  have atRms : rmsAtt p (Prologue.rmsStore v0 L) := by
    unfold rmsAtt Holds; rw [←obj0,atR,started.cursor,r.currentMap]
  have injR : AllInjective (Prologue.rmsStore v0 L) := injOf injM
  have injH : AllInjective (Prologue.headStore v0 L) := injOf injR
  have injD : AllInjective (Prologue.dimStore v0 L) := injOf injH
  have injL : AllInjective L := injOf injD
  have injL1 : AllInjective (memStore (RunState.saved p.outer) (p.outer.rsp-112) (word p.outer.args 6)) := injOf injL
  have wrM (k : Nat) (n : Nat) (hk : k≤1168) (hn : n≤k) := live.heap.window.writeAt (k:=k) (n:=n) hk hn
  have wrL (k n : Nat) (hk : k≤1168) (hn : n≤k) : Writable Img.image.code L (p.outer.rsp-BitVec.ofNat 64 k) n :=
    writableOf (writableOf (writableOf (writableOf (wrM k n hk hn))))
  have dimV : (word v0 0).setWidth 32=4096 := by rw [started.dim]; decide
  have nl := counts.layers
  have frameW (k n : Nat) (hk : n≤k) (hk' : k≤136) : Retained p [] (p.outer.rsp-BitVec.ofNat 64 k,n) := by
    left; ranges_omega
  have dimF : Fact p [] (p.outer.rsp-136) 32 4096 (Prologue.setupStore v0 L) := by
    refine Fact.mk ?_ (by ranges_omega) (frameW 136 4 (by decide) (by decide))
    unfold Prologue.setupStore; rw [loadApart _ injR (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    unfold Prologue.rmsStore; rw [loadApart _ injH (by ranges_omega) (by rw [obj0]; ranges_omega) (by rw [obj0]; ranges_omega)]
    unfold Prologue.headStore; rw [loadApart _ injD (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    unfold Prologue.dimStore; rw [sp0,loadSame _ (by decide) (by decide) (wrL 136 4 (by decide) (by decide)),dimV]
  have headF : Fact p [] (p.outer.rsp-120) 32 128 (Prologue.setupStore v0 L) := by
    refine Fact.mk ?_ (by ranges_omega) (frameW 120 4 (by decide) (by decide))
    unfold Prologue.setupStore
    rw [show p.outer.rsp-120=word v0 4+16 by rw [sp0]; bv_omega,loadSame _ (by decide) (by decide)]
    rw [sp0,show p.outer.rsp-136+16=p.outer.rsp-BitVec.ofNat 64 120 by bv_omega]
    exact writableOf (wrM 120 4 (by decide) (by decide))
  have configF : Fact p [] (p.outer.rsp-112) 64 (word p.outer.args 6) (Prologue.setupStore v0 L) := by
    refine Fact.mk ?_ (by ranges_omega) (frameW 112 8 (by decide) (by decide))
    unfold Prologue.setupStore; rw [loadApart _ injR (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    unfold Prologue.rmsStore; rw [loadApart _ injH (by ranges_omega) (by rw [obj0]; ranges_omega) (by rw [obj0]; ranges_omega)]
    unfold Prologue.headStore; rw [loadApart _ injD (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    unfold Prologue.dimStore; rw [loadApart _ injL (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    show memLoad (memStore (memStore (RunState.saved p.outer) (p.outer.rsp-112) (word p.outer.args 6)) (p.outer.rsp-92)
      ((word p.outer.args 1).setWidth 32)) (p.outer.rsp-112) 64=_
    rw [loadApart _ injL1 (by ranges_omega) (by ranges_omega) (by ranges_omega),loadSame _ (by decide) (by decide)]
    exact writableOf (writableOf (wrL 112 8 (by decide) (by decide)))
  have sharedF : Fact p [] (p.outer.rsp-92) 32 0 (Prologue.setupStore v0 L) := by
    refine Fact.mk ?_ (by ranges_omega) (frameW 92 4 (by decide) (by decide))
    unfold Prologue.setupStore; rw [loadApart _ injR (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    unfold Prologue.rmsStore; rw [loadApart _ injH (by ranges_omega) (by rw [obj0]; ranges_omega) (by rw [obj0]; ranges_omega)]
    unfold Prologue.headStore; rw [loadApart _ injD (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    unfold Prologue.dimStore; rw [loadApart _ injL (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    show memLoad (memStore (memStore (RunState.saved p.outer) (p.outer.rsp-112) (word p.outer.args 6)) (p.outer.rsp-92)
      ((word p.outer.args 1).setWidth 32)) (p.outer.rsp-92) 32=_
    rw [loadSame _ (by decide) (by decide),r.classifier]
    · decide
    · exact writableOf (wrL 92 4 (by decide) (by decide))
  have headsF : Fact p [] (p.outer.rsp-80) 32 32 (Prologue.setupStore v0 L) := by
    refine Fact.mk ?_ (by ranges_omega) (frameW 80 4 (by decide) (by decide))
    unfold Prologue.setupStore; rw [loadApart _ injR (by ranges_omega) (by rw [sp0]; ranges_omega) (by rw [sp0]; ranges_omega)]
    unfold Prologue.rmsStore; rw [loadApart _ injH (by ranges_omega) (by rw [obj0]; ranges_omega) (by rw [obj0]; ranges_omega)]
    unfold Prologue.headStore
    rw [show p.outer.rsp-80=word v0 4+56 by rw [sp0]; bv_omega,loadSame _ (by decide) (by decide)]
    · have scr := r.window.base
      have kept : BytesKept p.outer.mem L [(word p.outer.args 6,28)] := by
        apply keptApart (localsInScratch r) r.window.injective
        · intro x hx; obtain rfl := List.mem_singleton.mp hx; exact r.config.1
        · intro x hx; obtain rfl := List.mem_singleton.mp hx; ranges_omega
        · intro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy
          exact (r.disjoint (word p.outer.args 6,28) (by simp [keep])).2
      have e := keptLoad kept List.mem_cons_self (off:=12) (bits:=32) (by decide)
      rw [started.config]; exact e.trans (r.fields 12 32 (by decide))
    · rw [sp0,show p.outer.rsp-136+56=p.outer.rsp-BitVec.ofNat 64 80 by bv_omega]
      exact writableOf (writableOf (writableOf (wrM 80 4 (by decide) (by decide))))
  refine ⟨live,⟨Saves.stable geo _ _ (Saves.atSaved r) savesKept,Saves.stable geo,?_⟩,
    ⟨rmsStable _ _ atRms keptR,rmsStable,?_⟩,dimF,headF,configF,sharedF,headsF,counts.sp.trans sp0,weights,cursor,counts.dimLayers,counts.dim,
    counts.layers,counts.config.trans started.config,counts.df.trans started.df,counts.controls.trans started.controls⟩
  · intro x hx; obtain rfl := List.mem_singleton.mp hx; left; ranges_omega
  · intro x hx; obtain rfl := List.mem_singleton.mp hx; right; left; ranges_omega

theorem entryAt {p} (r : Ready p) (task : CallsTaskEntry p.outer.mem p.tid) (s : Frames) :
    ∃ v m, StepsLe Img.image 24 (block 0 (b0 π) p.outer.args p.outer.mem s) (block 2 (b2 π) v m s) ∧ AtTokens p v m := by
  obtain ⟨v0,w,path,started,counts,cursor,weights⟩ := firstAllocation r s
  exact ⟨w,_,path,atTokensOfCounts r task started counts cursor weights⟩

end ProvableZdr.Llama2c.MapWeights
