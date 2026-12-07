import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry

namespace ProvableZdr.Llama2c.Parts.Forward.InitialWrites
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Forward Llama2c.ChatLoop HqFault LayerNorm Llama2c.Calls
open Spec Composition Composition.Concrete
open Parts.Forward (PositionVisit)
set_option maxRecDepth 20000

theorem entryCover {c : Call} {pos : Nat} {W : List Range}
    (stack : ∀ w : Range, (Entry.sp c).toNat - 128 ≤ w.1.toNat →
      w.1.toNat + w.2 ≤ (Entry.sp c).toNat + 360 → Run.Contained [w] W)
    (heap : Run.Contained [(Entry.x c,16384)] W)
    (low : 128 ≤ (Entry.sp c).toNat) (high : (Entry.sp c).toNat + 368 ≤ Memory.userLimit) :
    Run.Contained (Entry.writes c pos) W := by
  have slot (s : Compute.Forward.Slot) (hs : s.off + s.bits/8 ≤ 360) :
      Run.Contained [Slot.range (Entry.sp c) s] W := by
    have addr := toNat_add_ofNat high (by omega : s.off < 368)
    apply stack <;> dsimp only [Slot.range] <;> omega
  intro w hw
  simp only [Entry.writes, List.mem_append, Entry.copyWrites, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with ((he | hl) | (rfl | rfl)) | hi
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
    simp only [Entry.entrySlots, Entry.pushes, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    apply slot _ _ _ (List.mem_singleton_self _)
    rcases hs with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl <;> dsimp only <;> decide
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    simp only [Entry.dimSlots, Entry.dimsBeforeHidden, Entry.embedSlots, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    apply slot _ _ _ (List.mem_singleton_self _)
    rcases hs with ((rfl|rfl|rfl|rfl|rfl)|rfl)|(rfl|rfl) <;> dsimp only <;> decide
  · have sub : (Entry.sp c - 8).toNat = (Entry.sp c).toNat - 8 := by
      exact rsp_sub_toNat (k := 8) (by omega)
    apply stack _ _ _ _ (List.mem_singleton_self _) <;> dsimp only <;> omega
  · exact heap _ (List.mem_singleton_self _)
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hi
    have fit := (Entry.initRoom s hs).ending
    exact slot s (by omega) _ (List.mem_singleton_self _)

theorem entryFacts {l : Launch} (v : PositionVisit l) (geo : v.geometryAt v.store)
    (owned : Parts.Forward.RunBuffersOwned v.entry v.store v.heap) :
    let a := v.activation
    Run.Contained (Entry.writes a.call a.pos) a.writable ∧
      Readable a.call.mem (Entry.x a.call) 16384 ∧
      Run.Preserves a.call a.pos [(Entry.sp a.call + 44, 4)] a.writable ∧
      Readable a.call.mem (Run.logits a.call) 128000 := by
  intro a
  have g := geom v geo
  have spEq : Entry.sp a.call = ChatZoneGeom.sp (top v) := callSp v
  have trEq : Entry.model a.call = ChatZoneGeom.tr (top v) := callModel v
  have lo := g.top_low
  have hi := g.top_high
  have spN := g.sp_toNat
  have trN := g.tr_toNat
  have reg : word v.regs 4 = top v - 3352 := v.selected.stack.trans (chatCaller_sp_eq v.entry)
  have base : word v.regs 4 - 496 = top v - 3848 := by rw [reg]; bv_omega
  have push : word v.regs 4 - 8 = top v - 3360 := by rw [reg]; bv_omega
  have bn : (word v.regs 4 - 496).toNat = (top v).toNat - 3848 := by
    rw [base]; exact g.window.at_ (by decide : 3848 ≤ 32712)
  have pn : (word v.regs 4 - 8).toNat = (top v).toNat - 3360 := by
    rw [push]; exact g.window.at_ (by decide : 3360 ≤ 32712)
  have fr : KeptBytes v.store a.call.mem [(word v.regs 4 - 8,8)] := KeptBytes.store ..
  have away : Projection.Outside (ChatZoneGeom.tr (top v),264) [(word v.regs 4 - 8,8)] := by
    intro w hw; rcases List.mem_singleton.mp hw with rfl
    exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
  have x : Entry.x a.call = statePtr v .x := by
    unfold Entry.x; rw [trEq]
    exact (away.field fr g.injective g.model_read (bits := 64) (⟨by decide,by decide⟩ : Fits 136 8 264)).trans g.load_x
  have logits : Run.logits a.call = statePtr v .logits := by
    unfold Run.logits; rw [trEq]
    exact (away.field fr g.injective g.model_read (bits := 64) (⟨by decide,by decide⟩ : Fits 240 8 264)).trans g.load_logits
  have stack (w : Range) (lower : (Entry.sp a.call).toNat - 128 ≤ w.1.toNat)
      (upper : w.1.toNat + w.2 ≤ (Entry.sp a.call).toNat + 360) :
      Run.Contained [w] a.writable := by
    intro z hz; rcases List.mem_singleton.mp hz with rfl
    rw [spEq] at lower upper
    exact ⟨(word v.regs 4 - 496,488), List.mem_cons_self, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega⟩
  have heap : Run.Contained [(Entry.x a.call,16384)] a.writable := by
    rw [x]; intro w hw; rcases List.mem_singleton.mp hw with rfl
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun f : ProvableZdr.Llama2c.RunState.Field =>
      (statePtr v f,f.bytes)) (by decide : .x ∈ ProvableZdr.Llama2c.RunState.Field.all)), Nat.le_refl _, Nat.le_refl _, ?_⟩
    exact (g.sRW .x (owned .x).1).2.2
  have add (off : Nat) (h : off ≤ 3720) :
      (Entry.sp a.call + BitVec.ofNat 64 off).toNat = (Entry.sp a.call).toNat + off := by
    rw [spEq]; exact g.sp_add_toNat h
  have spillNat : (Entry.sp a.call + 44).toNat = (Entry.sp a.call).toNat + 44 := add 44 (by decide)
  have spill (off len : Nat) (h : off ≤ 3720) (sep : off + len ≤ 44 ∨ 48 ≤ off) :
      Projection.Outside (Entry.sp a.call + BitVec.ofNat 64 off,len) [(Entry.sp a.call+44,4)] := by
    intro w hw; rcases List.mem_singleton.mp hw with rfl
    have t := add off h
    rw [← spEq] at spN
    exact ⟨by dsimp only; omega, by unfold NumDisjoint; dsimp only; omega⟩
  refine ⟨entryCover stack heap (by rw [spEq]; omega) (by rw [spEq]; omega), ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [x]; exact fr.readable (g.sRW .x (owned .x).1).1
  · apply stack <;> dsimp only <;> omega
  · exact spill 312 56 (by decide) (by decide)
  · intro s hs
    simp only [Run.permanent,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      apply spill <;> dsimp only <;> decide
  · intro w hw; rcases List.mem_singleton.mp hw with rfl
    rw [← spEq] at spN
    rw [trEq]
    exact ⟨by dsimp only; omega, Or.inr (by dsimp only; omega)⟩
  · rw [logits]; exact fr.readable (g.sRW .logits (owned .logits).1).1

end ProvableZdr.Llama2c.Parts.Forward.InitialWrites
