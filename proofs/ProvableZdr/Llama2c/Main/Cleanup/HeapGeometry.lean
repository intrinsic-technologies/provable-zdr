import ProvableZdr.Llama2c.Main.Cleanup.Resources
import ProvableZdr.Llama2c.CallLegs.Shutdown
import ProvableZdr.Llama2c.Calls.SlotLayout

namespace ProvableZdr.Llama2c.Main.Cleanup

open X86 X86Proofs LinuxUser LinuxUserProofs Spec Composition Composition.Concrete Mallocng Llama2c.Calls

private theorem staticFacts : ∀ r ∈ staticKeep,
    (Within (keepRange r) (0x416fa0,0x1220) ∨ Within (keepRange r) (0x418060,0x150)) ∧
      NumDisjoint r (ctxAddr,ctxSize) ∧ NumDisjoint r (errnoAddr 0x418078,4) := by
  unfold Within NumDisjoint
  decide +kernel

private theorem staticFieldTop : ∀ f ∈ rodataFields ++ globalFields, f.range.1.toNat+f.range.2 ≤ 0x419000 := by
  decide +kernel

/-- One reached readable word on each page covers all of musl's retained
static data, including the eight unget bytes before the stdio buffers. -/
private theorem staticRead {m : KernelData} (exit : CallLegs.ExitReads m) (tls : Readable m 0x418078 8)
    {p : BitVec 64} {n : Nat} (lo : 0x416000 ≤ p.toNat) (hi : p.toNat+n ≤ 0x419000) : Readable m p n := by
  refine ⟨Nat.le_trans hi (by decide),?_⟩
  intro i inside
  have region : (p.toNat+i)/4096 = 0x416 ∨ (p.toNat+i)/4096 = 0x417 ∨ (p.toNat+i)/4096 = 0x418 := by omega
  rcases region with a | b | c
  · obtain ⟨mapping,found,perm⟩ := exit.fini.1.2 0 (by decide)
    exact ⟨mapping,by change (LinuxUserProofs.Memory.space m).mapping? ((p.toNat+i)/4096) = _; rw [a]; exact found,perm⟩
  · obtain ⟨mapping,found,perm⟩ := exit.lock.1.2 0 (by decide)
    exact ⟨mapping,by change (LinuxUserProofs.Memory.space m).mapping? ((p.toNat+i)/4096) = _; rw [b]; exact found,perm⟩
  · obtain ⟨mapping,found,perm⟩ := tls.2 0 (by decide)
    exact ⟨mapping,by change (LinuxUserProofs.Memory.space m).mapping? ((p.toNat+i)/4096) = _; rw [c]; exact found,perm⟩

private theorem inData (l : Launch) : (0x416fa0,0x1220) ∈ (heapEnv l).foreign := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

private theorem inTLS (l : Launch) : (0x418060,0x150) ∈ (heapEnv l).foreign := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

private theorem foreignOff {l H m} (inv : HeapInv (heapEnv l) m H) {x : Range}
    (foreign : Musl.Stdio.FileHeap.Foreign (heapEnv l) x.1 x.2) {r} (member : r ∈ H.regions) :
    NumDisjoint r.range x := by
  obtain ⟨area,mem,lo,hi⟩ := foreign
  exact Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ ⟨lo,hi⟩
    (inv.1.regionsForeign r member area mem)

theorem staticKeepBounds {r : Range} (member : r ∈ staticKeep) :
    0x416000 ≤ r.1.toNat ∧ r.1.toNat+max 1 r.2 ≤ 0x419000 := by
  have := (staticFacts r member).1
  change (0x416fa0 ≤ r.1.toNat ∧ r.1.toNat+max 1 r.2 ≤ 0x416fa0+0x1220) ∨
    (0x418060 ≤ r.1.toNat ∧ r.1.toNat+max 1 r.2 ≤ 0x418060+0x150) at this
  omega

set_option maxRecDepth 4096 in
/-- All allocations on the teardown path use main's fixed protected ranges.
The physical exit words and TLS give every required static mapping. A live
allocation rules out the allocator's cold path. -/
theorem Resources.heapHere {l s base} {H : HeapState} (h : Resources l s base)
    (inv : HeapInv (heapEnv l) s.external H) (sys : HeapSys s.external)
    (exit : CallLegs.ExitReads s.external) (initialized : H.ctx.initDone ≠ 0) :
    HeapHere (heapEnv l) H 0x418078 (mainKeep base) s.external (base+968) 32712 56 := by
  let w := h.window
  let region := windowRange (base+968) 32712 56
  have floor : 0x419000 ≤ region.1.toNat := by
    change 0x419000 ≤ ((base+968)-BitVec.ofNat 64 32712).toNat
    rw [w.base]; exact h.stackBase
  have basePos : base.toNat = (base+968).toNat-968 := by
    have pos := w.at_ (k:=968) (by decide)
    change ((base+968)-968).toNat = (base+968).toNat-968 at pos
    rwa [BitVec.add_sub_cancel] at pos
  have low := w.low
  have sub : Within (base,976) region := by
    unfold Within
    change ((base+968)-BitVec.ofNat 64 32712).toNat ≤ base.toNat ∧ _
    dsimp only [region,windowRange]
    rw [w.base,basePos]; omega
  have stack : OffHeapRange H region := by
    refine ⟨w.read.1,fun r hr => foreignOff inv h.foreignStack hr,.inl ?_,?_⟩
    · exact Nat.le_trans (by decide : ctxAddr.toNat+ctxSize ≤ 0x419000) floor
    · exact fun f hf => .inl (Nat.le_trans (staticFieldTop f hf) floor)
  have tlsOff (p : BitVec 64) (n : Nat) (span : Within (p,n) (0x418060,0x150)) :
      OffHeapRange H (p,n) := by
    have lo : 0x418060 ≤ p.toNat := span.1
    have hi : p.toNat+n ≤ 0x418060+0x150 := span.2
    refine ⟨Nat.le_trans hi (by decide),fun r hr => foreignOff inv ⟨_,inTLS l,span⟩ hr,
      .inl (Nat.le_trans (by decide : ctxAddr.toNat+ctxSize ≤ 0x418060) lo),?_⟩
    have bound : ∀ f ∈ rodataFields ++ globalFields, f.range.1.toNat+f.range.2 ≤ 0x418060 := by decide +kernel
    exact fun f hf => .inl (Nat.le_trans (bound f hf) lo)
  refine ⟨w,inv,sys,h.errno,⟨by decide, .inl (Nat.le_trans (by decide) h.stackBase)⟩,stack,
    tlsOff _ _ (by constructor <;> decide),tlsOff _ _ (by constructor <;> decide),fun z => (initialized z).elim,?_,?_⟩
  · intro k member
    rcases List.mem_cons.mp member with rfl | fixed
    · refine ⟨fun r hr => (Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub (stack.regions r hr)).symm,
        .inr (Nat.le_trans (by decide : ctxAddr.toNat+ctxSize ≤ 0x419000) (Nat.le_trans floor sub.1)),.inr ?_⟩
      exact Nat.le_trans (by decide : (errnoAddr (0x418078 : BitVec 64)).toNat+4 ≤ 0x419000) (Nat.le_trans floor sub.1)
    · refine ⟨?_,(staticFacts _ fixed).2⟩
      intro r hr
      rcases (staticFacts _ fixed).1 with data | tls
      · exact (foreignOff inv ⟨_,inData l,data⟩ hr).symm
      · exact (foreignOff inv ⟨_,inTLS l,tls⟩ hr).symm
  · intro k member
    rcases List.mem_cons.mp member with rfl | fixed
    · have rd := w.readAt (k:=968) (n:=976) (by decide) (by decide)
      change Readable s.external ((base+968)-968) 976 at rd
      rwa [BitVec.add_sub_cancel] at rd
    · exact staticRead exit h.errno.1 (staticKeepBounds fixed).1 (staticKeepBounds fixed).2

/-- Extend the retained ranges with the model mapping named by main's frame.
The next native free receives the entire checkpoint as a mapped, disjoint range. -/
theorem heapHereWithMapping {l H base} {s : KernelState}
    (here : HeapHere (heapEnv l) H 0x418078 (mainKeep base) s.external (base+968) 32712 56)
    (model : MappedModel l H s.external (modelBase s.external base)) :
    HeapHere (heapEnv l) H 0x418078 (freeKeep s.external base) s.external (base+968) 32712 56 := by
  refine { here with keepOff := ?_, keepMapped := ?_ }
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | main
    · refine ⟨model.2.2.2.1,?_,?_⟩
      · exact Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
          (by constructor <;> decide : Within (ctxAddr,ctxSize) (0x416fa0,0x1220)) (model.2.2.1 _ (inData l))
      · exact Mallocng.NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩
          (by constructor <;> decide : Within (errnoAddr 0x418078,4) (0x418060,0x150)) (model.2.2.1 _ (inTLS l))
    · exact here.keepOff k main
  · intro k hk
    rcases List.mem_cons.mp hk with rfl | main
    · exact model.2.2.2.2
    · exact here.keepMapped k main

end ProvableZdr.Llama2c.Main.Cleanup
