import ProvableZdr.Llama2c.RunState.Machine.Retained
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng Musl.Stdio
open Llama2c.Main Constructor Llama2c.Calls

set_option maxRecDepth 12000

structure KeptRange (m : KernelData) (H : HeapState) (r : Range) : Prop where
  off : (∀ g ∈ H.regions, NumDisjoint (keepRange r) g.range) ∧
    NumDisjoint r (ctxAddr,ctxSize) ∧ NumDisjoint r (errnoAddr 0x418078,4)
  read : Readable m r.1 (max 1 r.2)

theorem KeptRange.within {m H r a} (old : KeptRange m H a) (inside : Within r a) (pos : 1 ≤ r.2) :
    KeptRange m H r := by
  have bigger : Within r (keepRange a) := ⟨inside.1,Nat.le_trans inside.2 (Nat.add_le_add_left (Nat.le_max_right _ _) _)⟩
  have exact_ : keepRange r = r := Prod.ext rfl (Nat.max_eq_right pos)
  refine ⟨⟨fun g hg => by rw [exact_]; exact NumDisjoint.within bigger (ByteFrame.withinSelf _) (old.off.1 g hg),
    NumDisjoint.within inside (ByteFrame.withinSelf _) old.off.2.1,
    NumDisjoint.within inside (ByteFrame.withinSelf _) old.off.2.2⟩,?_⟩
  rw [Nat.max_eq_right pos]
  exact old.read.sub bigger.1 bigger.2

private def exitRanges : List Range :=
  [(0x416fa8,8),(0x416fe0,8),(0x417328,4),(0x417320,1),(0x418078,8),(0x4180a8,4)]

private theorem exitCells {l ds H} (cut : CutState l .state ds H) :
    ∀ r ∈ exitRanges, KeptRange (atPrefix l ds).external H r := by
  let s := atPrefix l ds
  have slot : StateSlot l ds H s := cut.extra
  have facts : ∀ r ∈ exitRanges, 1 ≤ r.2 ∧ Within r (0x416fa0,0x1220) ∧
      NumDisjoint r (ctxAddr,ctxSize) ∧ NumDisjoint r (errnoAddr 0x418078,4) := by unfold exitRanges Within NumDisjoint;decide +kernel
  intro r hr
  obtain ⟨len,sub,ctx,errno⟩ := facts r hr
  have span : keepRange r = r := Prod.ext rfl (Nat.max_eq_right len)
  have apart (g : Region) (hg : g ∈ H.regions) : NumDisjoint (keepRange r) g.range := by
    rw [span]
    exact NumDisjoint.within sub (ByteFrame.withinSelf _)
      ((cut.heap.inv.1.regionsForeign g hg _ slot.layout.dataSeg).symm)
  refine ⟨⟨apart,ctx,errno⟩,?_⟩
  rw [Nat.max_eq_right len]
  simp only [exitRanges,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cut.shutdown.fini.1
  · exact cut.shutdown.weak.1
  · exact cut.shutdown.lock.1
  · exact cut.shutdown.flag
  · exact slot.heap.errno.1
  · exact cut.shutdown.tid

theorem retainedAccess {l ds H} (cut : CutState l .state ds H) :
    let s := atPrefix l ds
    let base := reg s .rsp + 8
    ∀ r ∈ retained s base, KeptRange s.external H r := by
  intro s base
  have slot : StateSlot l ds H s := cut.extra
  have old (r) (hr : r ∈ BuildTokenizerSampler.samplerKeep s.external base) : KeptRange s.external H r :=
    ⟨slot.heap.keepOff r hr,slot.heap.keepMapped r hr⟩
  have main := old (base,976) (by simp [BuildTokenizerSampler.samplerKeep])
  have high : base.toNat + 976 ≤ Memory.userLimit := main.read.1
  have argTok := slot.path
  have next : (base+344).toNat = base.toNat+344 := toNat_add_ofNat high (by decide : 344<976)
  have floor := slot.layout.stackBase
  have above := slot.path.2.2.2.2.1
  change (base+968).toNat ≤ (memLoad s.external (base+16) 64).toNat at above
  change 0x419000 ≤ (base+968).toNat-32712 at floor
  apply retainedPieces (KeptRange s.external H)
  · exact main.within ⟨Nat.le_refl _,by change base.toNat+216≤base.toNat+976;omega⟩ (by decide : 1 ≤ 216)
  · apply main.within _ (by decide : 1 ≤ 632)
    change base.toNat≤(base+344).toNat ∧ (base+344).toNat+632≤base.toNat+976
    omega
  · exact old _ (by simp [BuildTokenizerSampler.samplerKeep])
  · let t := memLoad s.external (base+16) 64
    have pos : (errnoAddr (0x418078 : BitVec 64)).toNat + 4 ≤ 0x419000 := by decide
    have off := argTok.2.2.2.2.2.2
    exact ⟨⟨fun g hg => off g.range (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,hg,rfl⟩)),
      off _ List.mem_cons_self,Or.inr (Nat.le_trans pos (Nat.le_trans (Nat.le_trans floor (Nat.sub_le _ _)) above))⟩,argTok.1⟩
  · exact old _ (by simp [BuildTokenizerSampler.samplerKeep])
  · exact old _ (by simp [BuildTokenizerSampler.samplerKeep])
  · let p := memLoad s.external (base+80+272) 64
    have maps := slot.weights.mapping
    have foreign := maps.2.2.1 (0x416fa0,0x1220) slot.layout.dataSeg
    refine ⟨⟨maps.2.2.2.1,NumDisjoint.within (ByteFrame.withinSelf _)
      (show Within (ctxAddr,ctxSize) (0x416fa0,0x1220) by unfold Within;decide) foreign,
      NumDisjoint.within (ByteFrame.withinSelf _)
        (show Within (errnoAddr 0x418078,4) (0x416fa0,0x1220) by unfold Within;decide) foreign⟩,maps.2.2.2.2⟩
  · exact old _ (by simp [BuildTokenizerSampler.samplerKeep])
  · exact old _ (by simp [BuildTokenizerSampler.samplerKeep])
  · have sub : Within ((0x417324 : BitVec 64), 4) (0x416fa0, 0x1220) := by unfold Within; decide
    have apart (g : Region) (hg : g ∈ H.regions) :
        NumDisjoint (keepRange ((0x417324 : BitVec 64), 4)) g.range :=
      NumDisjoint.within sub (ByteFrame.withinSelf _)
        ((cut.heap.inv.1.regionsForeign g hg _ slot.layout.dataSeg).symm)
    exact ⟨⟨apart, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩, slot.compute.gs.1⟩
  · intro r globals
    change r ∈ FileHeap.staticRanges ++ exitRanges at globals
    rcases List.mem_append.mp globals with stdio|exit_
    · exact old _ (List.mem_append_right _ stdio)
    · exact exitCells cut r exit_

end ProvableZdr.Llama2c.RunState.Machine
