import ProvableZdr.Llama2c.MapWeights.ClassifierSite

/-! # `memory_map_weights` satisfies its reader-facing row

The walk runs the prologue, the ten malloc sites, the dequantization loop, the seven
descriptor loops, the classifier fill and the epilogue. A null result at any site ends at its
first store through that pointer with every reply so far. The return carries the full object,
all ten owned allocations, the embedding and the frames the reader and builder need. -/

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Llama2c.Calls Musl.Stdio Compute.Forward Spec.Llama2c
open Img.Fn.memory_map_weights

/-- The content at the return, as the walk builds it. -/
def FinalC (p : Plan) (tok emb qd kd vd ad gd dd ud cd : Grant) (m : KernelData) : Prop :=
  ((((((((((((((((EarlyC p tok emb m ∧ Descriptors m p.map qd.ptr .query 32) ∧
    Holds (word p.outer.args 7+32) 64 qd.ptr m) ∧ Descriptors m p.map kd.ptr .key 32) ∧
    Holds (word p.outer.args 7+40) 64 kd.ptr m) ∧ Descriptors m p.map vd.ptr .value 32) ∧
    Holds (word p.outer.args 7+48) 64 vd.ptr m) ∧ Descriptors m p.map ad.ptr .attentionOut 32) ∧
    Holds (word p.outer.args 7+56) 64 ad.ptr m) ∧ Descriptors m p.map gd.ptr .gate 32) ∧
    Holds (word p.outer.args 7+64) 64 gd.ptr m) ∧ Descriptors m p.map dd.ptr .down 32) ∧
    Holds (word p.outer.args 7+72) 64 dd.ptr m) ∧ Descriptors m p.map ud.ptr .up 32) ∧
    Holds (word p.outer.args 7+80) 64 ud.ptr m) ∧ Descriptors m p.map cd.ptr .classifier 1) ∧
    Holds (word p.outer.args 7+96) 64 cd.ptr m)

def pick (tok emb qd kd vd ad gd dd ud cd : Grant) : Allocation → Grant
  | .descriptor .tokens => tok | .embedding => emb | .descriptor .query => qd | .descriptor .key => kd
  | .descriptor .value => vd | .descriptor .attentionOut => ad | .descriptor .gate => gd
  | .descriptor .down => dd | .descriptor .up => ud | .descriptor .classifier => cd

theorem pick_mem (tok emb qd kd vd ad gd dd ud cd : Grant) (a : Allocation) :
    pick tok emb qd kd vd ad gd dd ud cd a∈[tok,emb,qd,kd,vd,ad,gd,dd,ud,cd] := by
  cases a with
  | embedding => simp [pick]
  | descriptor f => cases f <;> simp [pick]

/-- **The reader-facing post** from the walk's final state. -/
theorem FinalAt.returnedWithObject {p : Plan} (r : Ready p) {tok emb qd kd vd ad gd dd ud cd : Grant} {o : Out} {H : HeapState}
    (fa : FinalAt p [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd] (FinalC p tok emb qd kd vd ad gd dd ud cd) o H) :
    Returned p o (observed [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd]) ∧
    (∃ ptr : Allocation → BitVec 64,
      H.allocs=Allocation.all.foldl (fun old a => (ptr a,a.bytes)::old) p.initial.allocs ∧
      (∀ a, ptr a ≠ 0) ∧
      Object o.store (word p.outer.args 7) p.map (ptr .embedding) (fun f => ptr (.descriptor f))) := by
  have lv := fa.live
  have gr := fa.grants
  simp only [List.map_cons,List.map_nil,Allocation.all,List.cons.injEq,and_true] at gr
  obtain ⟨gt,ge,gq,gk,gv,ga,gg,gdn,gu,gc⟩ := gr
  let G := pick tok emb qd kd vd ad gd dd ud cd
  have galloc : ∀ a, (G a).alloc=a := by
    intro a; cases a with
    | embedding => exact ge
    | descriptor f => cases f <;> first | exact gt | exact gq | exact gk | exact gv | exact ga | exact gg | exact gdn | exact gu | exact gc
  have c := fa.built.holds
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨early,dq⟩,s32⟩,dk⟩,s40⟩,dv⟩,s48⟩,da⟩,s56⟩,dg⟩,s64⟩,ddn⟩,s72⟩,du⟩,s80⟩,dc⟩,s96⟩ := c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,rms⟩,ffn⟩,fin⟩,s0⟩,s8⟩,tq⟩,ts⟩,filled⟩ := early
  have keepIn : ∀ k∈keep p, k∈callKeep p := fun k hk => List.mem_append_left _ hk
  have readable : ∀ k∈keep p, Readable o.store k.1 k.2 := fun k hk =>
    (lv.heap.keepMapped k (keepIn k hk)).sub (Nat.le_refl _) (by have := Nat.le_max_right 1 k.2; omega)
  have recorded : H.allocs=Allocation.all.foldl (fun xs a => ((G a).ptr,a.bytes)::xs) p.initial.allocs := by
    rw [lv.allocs]
    simp only [allocated,List.foldl_cons,List.foldl_nil,Allocation.all]
    rw [gt,ge,gq,gk,gv,ga,gg,gdn,gu,gc]; rfl
  have access : ∀ a, (G a).ptr≠0 ∧ Readable o.store (G a).ptr a.bytes ∧ Writable p.env.code o.store (G a).ptr a.bytes := by
    intro a
    have own := lv.owns r (pick_mem tok emb qd kd vd ad gd dd ud cd a)
    have acc := FileHeap.allocationAccess lv.heap.inv own
    rw [galloc a] at acc
    exact ⟨lv.nonzero _ (pick_mem _ _ _ _ _ _ _ _ _ _ a),acc⟩
  have object : Object o.store (word p.outer.args 7) p.map (G .embedding).ptr (fun f => (G (.descriptor f)).ptr) := by
    have win := lv.heap.window
    have inObj := r.objectInFrame
    have read : Readable o.store (word p.outer.args 7) 104 := win.read.sub inObj.1 inObj.2
    refine ⟨read,s8,rms,ffn,fin,?_,?_⟩
    · intro f
      cases f with
      | tokens =>
        show memLoad o.store (word p.outer.args 7+BitVec.ofNat 64 0) 64=tok.ptr
        rw [BitVec.add_zero]; exact s0
      | query => exact s32
      | key => exact s40
      | value => exact s48
      | attentionOut => exact s56
      | gate => exact s64
      | down => exact s72
      | up => exact s80
      | classifier => exact s96
    · intro f
      cases f with
      | tokens =>
        refine ⟨fun i hi => ?_,fun i hi => ?_⟩
        · obtain rfl : i=0 := by change i<1 at hi; omega
          show memLoad o.store (tok.ptr+BitVec.ofNat 64 (16*0)) 64=_
          rw [show tok.ptr+BitVec.ofNat 64 (16*0)=tok.ptr by bv_omega]; exact tq
        · obtain rfl : i=0 := by change i<1 at hi; omega
          show memLoad o.store (tok.ptr+BitVec.ofNat 64 (16*0)+8) 64=_
          rw [show tok.ptr+BitVec.ofNat 64 (16*0)+8=tok.ptr+8 by bv_omega]; exact ts
      | query => exact dq
      | key => exact dk
      | value => exact dv
      | attentionOut => exact da
      | gate => exact dg
      | down => exact ddn
      | up => exact du
      | classifier => exact dc
  refine ⟨?_,fun a => (G a).ptr,recorded,fun a => (access a).1,object⟩
  refine ⟨lv.sentinels,fa.abi,fa.df,lv.kernel.tableQuiet r.quiet,lv.frame,lv.kernel,lv.perms,lv.initial,readable,
    readable (p.map,ckptLen) (by simp [keep]),lv.shutdown,lv.fatal.staged,fun a => (G a).ptr,fun a => (G a).trace,H,?_,?_,lv.heap.inv,lv.heap.sys,?_,recorded,
    access,object,filled,lv.base,?_⟩
  · rfl
  · intro a; exact lv.traces _ (pick_mem _ _ _ _ _ _ _ _ _ _ a)
  · exact ⟨lv.heap.window,lv.heap.inv,lv.heap.sys,lv.heap.errno,lv.heap.tpOut,lv.heap.stackOff,lv.heap.tpOff,
      lv.heap.errnoOff,lv.heap.auxv,fun k hk => lv.heap.keepOff k (keepIn k hk),fun k hk => lv.heap.keepMapped k (keepIn k hk)⟩
  · simpa only [fa.grants] using lv.charges

/-- **The reader-facing post** from the walk's final state. -/
theorem returned {p : Plan} (r : Ready p) {tok emb qd kd vd ad gd dd ud cd : Grant} {o : Out} {H : HeapState}
    (fa : FinalAt p [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd] (FinalC p tok emb qd kd vd ad gd dd ud cd) o H) :
    Returned p o (observed [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd]) := by
  exact (FinalAt.returnedWithObject r fa).1

theorem EarlyC.saves {p : Plan} {tok emb : Grant} {m : KernelData} (h : EarlyC p tok emb m) : Saves p m :=
  h.1.1.1.1.1.1.1.1

/-- The malloc budget every site reserves. -/
noncomputable def mcb : Nat := callsBudget Img.image "malloc" Allocation.allocSpec 0

/-- A descriptor site's budget before the remaining walk `n`. -/
noncomputable def descCost (n : Nat) : Nat := 16+(mcb+((240+n)+1))

/-- The walk's budget after the prologue. -/
noncomputable def cost : Nat :=
  16+(mcb+((9+(16+(mcb+((11+(12*Embedding.size+(16+(mcb+((245+descCost (descCost (descCost (descCost (descCost (descCost (6+(16+(mcb+((5+10)+1))))))))))+1)))))+1))))+1))

/-- **`memory_map_weights` meets its reader-facing row.**  supplies the allocator
    while R36 preserves the low pages. Each null result's
    first store is a represented store endpoint (`Allocation.endAt`). -/
theorem contract (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule)) :
    SatisfiesCalls Img.image "memory_map_weights" spec := by
  intro _
  refine ⟨24+cost,?_⟩
  intro p v m _ pre s
  obtain ⟨⟨rfl,rfl⟩,r⟩ := pre
  refine ⟨_,Prologue.enter p.outer s,?_⟩
  intro K L tid current alone α obs base
  obtain rfl := Option.some.inj (current.symm.trans r.task)
  obtain ⟨v2,m2,⟨k,hk,path⟩,at2⟩ := entryAt r ⟨current,alone⟩ s
  have run := tokensSite (LL:=L) (s:=s) mallocA obs base r at2 fun tok _ _ _ a4 =>
    embeddingSite mallocA obs base r a4 fun emb _ _ _ a8 =>
    querySite mallocA obs base r a8 fun qd _ _ _ a12 =>
    keySite mallocA obs base r a12 fun kd _ _ _ a15 =>
    valueSite mallocA obs base r a15 fun vd _ _ _ a18 =>
    attnSite mallocA obs base r a18 fun ad _ _ _ a21 =>
    gateSite mallocA obs base r a21 fun gd _ _ _ a24 =>
    downSite mallocA obs base r a24 fun dd _ _ _ a27 =>
    upSite mallocA obs base r a27 fun ud _ _ _ a30 =>
    finalSite mallocA obs base r a30 (fun _ c => c.1.1.1.1.1.1.1.1.1.1.1.1.1.saves)
      fun _ _ _ fa => returned r fa
  have full := (CallsInvariant.steps (fun loc => loc "memory_map_weights" _ 0 _ lookup rfl) path run).mono
    (Nat.add_le_add_right hk cost)
  have e : base++callsObserved obs (observed [])=base := by simp [observed,callsObserved]
  rw [e] at full
  exact full

end ProvableZdr.Llama2c.MapWeights
