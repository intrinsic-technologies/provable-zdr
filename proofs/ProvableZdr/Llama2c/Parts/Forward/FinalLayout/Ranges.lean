import ProvableZdr.Llama2c.Parts.Forward.FinalLayout.Geometry

namespace ProvableZdr.Llama2c.Parts.Forward.FinalLayout
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward Llama2c.ChatLoop Llama2c.ChatLoop.HqFault
open HqFault.ChatZoneGeom (sp tr)
open Projection (Outside)
set_option maxRecDepth 24000

/-- From the deepest matmul scratch up through the final RMS spill at sp+8. -/
def scratch (t : BitVec 64) : Range := (sp t - 128, 140)

def FinalWrite (t : BitVec 64) (ptr : ProvableZdr.Llama2c.RunState.Pointers) (w : Range) :=
  Within w (scratch t) ∨ ∃ f, Within w (ptr f, f.bytes)

variable {m t file wp ptr} (g : HqFault.ChatZoneGeom m t file wp ptr)

include g in
theorem scratchSub {d n : Nat} (hd : d ≤ 128) (hn : n ≤ d + 12) :
    FinalWrite t ptr (sp t - BitVec.ofNat 64 d, n) := by
  left
  have := g.sp_toNat
  have := g.top_low
  have h := g.sp_sub_toNat (d := d) (by omega)
  have b : (sp t - 128).toNat = (sp t).toNat - 128 := g.sp_sub_toNat (d := 128) (by decide)
  change (sp t - 128).toNat ≤ _ ∧ _ + n ≤ (sp t - 128).toNat + 140
  dsimp only
  omega

include g in
theorem scratchAdd {d n : Nat} (hn : d+n ≤ 12) :
    FinalWrite t ptr (sp t + BitVec.ofNat 64 d, n) := by
  left
  have := g.sp_toNat
  have := g.top_low
  have h := g.sp_add_toNat (off := d) (by omega)
  have b : (sp t - 128).toNat = (sp t).toNat - 128 := g.sp_sub_toNat (d := 128) (by decide)
  change (sp t - 128).toNat ≤ _ ∧ _ + n ≤ (sp t - 128).toNat + 140
  dsimp only
  omega

theorem bufferWrite (f : ProvableZdr.Llama2c.RunState.Field) {n : Nat} (hn : n ≤ f.bytes) :
    FinalWrite t ptr (ptr f,n) :=
  Or.inr ⟨f,Nat.le_refl _,Nat.add_le_add_left hn _⟩

include g in
theorem scratchWin : Within (scratch t) (windowRange t 32712 56) :=
  g.stackSub_within_window (d := 128) (by decide) (by decide)

include g in
theorem outside {W : List Range} {p : Range} (nn : ∀ f, ptr f ≠ 0)
    (hs : NumDisjoint p (scratch t))
    (hp : ∀ f, NumDisjoint p (ptr f,f.bytes))
    (hw : ∀ w ∈ W, FinalWrite t ptr w) : Outside p W := by
  intro w h
  rcases hw w h with s | ⟨f,s⟩
  · exact ⟨Nat.le_trans s.2 (g.window_userLimit (scratchWin g)), numDisjoint_within_right_cg s hs⟩
  · exact ⟨Nat.le_trans s.2 (g.sRW f (nn f)).2.2, numDisjoint_within_right_cg s (hp f)⟩

include g in
theorem outsideWindowPart {W : List Range} {p : Range} (nn : ∀ f, ptr f ≠ 0)
    (hw : ∀ w ∈ W, FinalWrite t ptr w) (pw : Within p (windowRange t 32712 56))
    (after : (scratch t).1.toNat + (scratch t).2 ≤ p.1.toNat) : Outside p W :=
  outside g nn (Or.inr after)
    (fun f => numDisjoint_within_left_cg pw (g.sDisjWin f (nn f)).symm) hw

include g in
theorem outsideSlot {W : List Range} (nn : ∀ f, ptr f ≠ 0)
    (hw : ∀ w ∈ W, FinalWrite t ptr w) {off n : Nat} (lo : 12 ≤ off) (hi : off+n ≤ 368) :
    Outside (sp t + BitVec.ofNat 64 off,n) W := by
  apply outsideWindowPart g nn hw (g.stackAdd_within_window (by omega) (by omega))
  have := g.sp_toNat
  have := g.top_low
  have := g.sp_add_toNat (off := off) (by omega)
  have b : (sp t - 128).toNat = (sp t).toNat - 128 := g.sp_sub_toNat (d := 128) (by decide)
  change (sp t - 128).toNat + 140 ≤ (sp t + BitVec.ofNat 64 off).toNat
  omega

include g in
theorem outsideModel {W : List Range} (nn : ∀ f, ptr f ≠ 0)
    (hw : ∀ w ∈ W, FinalWrite t ptr w) : Outside (tr t,264) W := by
  apply outsideWindowPart g nn hw g.model_within_window
  have := g.sp_toNat
  have := g.tr_toNat
  have := g.top_low
  have b : (sp t - 128).toNat = (sp t).toNat - 128 := g.sp_sub_toNat (d := 128) (by decide)
  change (sp t - 128).toNat + 140 ≤ (tr t).toNat
  omega

include g in
theorem outsideWeight {W : List Range} (nn : ∀ f, ptr f ≠ 0)
    (hw : ∀ w ∈ W, FinalWrite t ptr w) : Outside (wp (.descriptor .classifier),16) W :=
  outside g nn (numDisjoint_within_right_cg (scratchWin g) (g.wDisjWin (.descriptor .classifier)))
    (fun f => (g.sDisjW f (.descriptor .classifier) (nn f)).symm) hw

include g in
theorem outsideGroup {W : List Range} (nn : ∀ f, ptr f ≠ 0)
    (hw : ∀ w ∈ W, FinalWrite t ptr w) : Outside (0x417324,4) W :=
  outside g nn (numDisjoint_within_right_cg (scratchWin g) g.window_disj_gs)
    (fun f => (g.sDisjGs f (nn f)).symm) hw

open Parts.Forward (PositionVisit)
theorem covered {l : Launch} (v : PositionVisit l) {m} (gv : v.geometryAt m)
    (nn : ∀ f, statePtr v f ≠ 0) {W} (hw : ∀ w ∈ W, FinalWrite (top v) (statePtr v) w) :
    Run.Contained W v.activation.writable := by
  have g := geom v gv
  have base : word v.regs 4 - 496 = sp (top v) - 128 := by
    rw [← callSp v]
    change _ = (ForwardSite.call v.site v.regs v.store).rsp - 360 - 128
    rw [ForwardSite.stack]
    bv_omega
  intro w h
  rcases hw w h with s | ⟨f,s⟩
  · refine ⟨(word v.regs 4 - 496,488),List.mem_cons_self,?_,?_,?_⟩
    · rw [base]; exact s.1
    · rw [base]; exact Nat.le_trans s.2 (Nat.add_le_add_left (by decide : 140 ≤ 488) _)
    · rw [base]; exact g.window_userLimit (g.stackSub_within_window (d := 128) (n := 488) (by decide) (by decide))
  · refine ⟨(statePtr v f,f.bytes),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,?_,rfl⟩),s.1,s.2,(g.sRW f (nn f)).2.2⟩
    cases f <;> decide

end ProvableZdr.Llama2c.Parts.Forward.FinalLayout
