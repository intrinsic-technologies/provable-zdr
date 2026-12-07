import ProvableZdr.Llama2c.Parts.Forward.FfnMatrices.Body
import ProvableZdr.Llama2c.Parts.Forward.InitialWrites.Stable
import ProvableZdr.Llama2c.Parts.Forward.FfnProtect.Writes
namespace ProvableZdr.Llama2c.Parts.Forward.HqDown
open LayerNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward
open Compute.Forward.Projection (Outside)

set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

open Llama2c.ChatLoop
open Llama2c.ChatLoop.HqFault

private theorem mem_writesFrom {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) {v : Regs} {pos more h0 : Nat}
    (hSp : word v 4 = ChatZoneGeom.sp top) (hMod : Scores.model v m = ChatZoneGeom.tr top)
    (hPos : pos < 512) (hBound : h0 + more ≤ 32) {w : Range}
    (hw : w ∈ Heads.Layer.writesFrom v m pos more h0) :
    (w = (ChatZoneGeom.sp top + 96, 8) ∨ w = (ChatZoneGeom.sp top + 104, 8) ∨
     w = (ChatZoneGeom.sp top + 32, 8) ∨ w = (ChatZoneGeom.sp top + 64, 8) ∨
     w = (ChatZoneGeom.sp top + 80, 4) ∨ w = (ChatZoneGeom.sp top + 24, 4) ∨
     w = (ChatZoneGeom.sp top + 8, 4) ∨ w = (ChatZoneGeom.sp top - 8, 8) ∨
     w = (ChatZoneGeom.sp top - 12, 4) ∨ w = (ChatZoneGeom.sp top + 8, 8) ∨
     w = (ChatZoneGeom.sp top + 24, 8) ∨ w = (ChatZoneGeom.sp top + 72, 4)) ∨
    HeapWrite sptr w := by
  have hAttNe := g.checked_ne_zero .att rfl
  have hXbNe := g.checked_ne_zero .xb rfl
  induction more generalizing h0 with
  | zero => cases hw
  | succ more ih =>
    simp only [Heads.Layer.writesFrom, List.mem_append] at hw
    rcases hw with hStep | hRest
    · have hLt : h0 < 32 := by omega
      have hAttEq : Scores.headRow v m h0 = sptr .att + BitVec.ofNat 64 (16384 * h0) := by
        unfold Scores.headRow Scores.table Scores.headIndex
        rw [hMod, g.load_att, BitVec.shiftLeft_eq_mul_twoPow,
          show BitVec.twoPow 64 2 = BitVec.ofNat 64 4 by rfl, ← BitVec.ofNat_mul]
        congr 2; omega
      have hOutEq : Heads.Layer.output v m h0 = sptr .xb + BitVec.ofNat 64 (512 * h0) := by
        unfold Heads.Layer.output
        rw [hMod, g.load_xb, BitVec.add_comm]
      simp only [Heads.Layer.stepWrites, Heads.Layer.footprint, Scores.Slots.writes,
        Softmax.Scan.writes, Softmax.Scan.expWrites, Softmax.Exp.stackWrites,
        WeightedSum.Clear.writes, hSp, hAttEq, hOutEq,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hStep
      rw [show ChatZoneGeom.sp top - 8 - 4 = ChatZoneGeom.sp top - 12 by bv_omega] at hStep
      rcases hStep with ((rfl | rfl | rfl | rfl) | (((rfl | rfl) | ((rfl | rfl | rfl) | rfl)) | (rfl | rfl | rfl | rfl))) | rfl
      all_goals first
        | solve | left; simp
        | exact Or.inr (isHeap_of_sub .att (by slot_bound)
            (within_offset_field g .att hAttNe (by change 16384 * h0 + 4 * (pos + 1) ≤ 524288; omega)))
        | exact Or.inr (isHeap_of_sub .xb (by slot_bound)
            (within_offset_field g .xb hXbNe (by change 512 * h0 + 512 ≤ 16384; omega)))
    · exact ih (by omega) hRest

/-- Extend the head footprint through normalization and the hidden quantizer. -/
private theorem mem_hiddenWrites {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr)
    {v : Regs} {pos i : Nat}
    (hSp : word v 4 = ChatZoneGeom.sp top) (hMod : Scores.model v m = ChatZoneGeom.tr top)
    (hDesc : memLoad m (word v 4 + 112) 64 = ChatZoneGeom.tr top + 176)
    (hOff : memLoad m (word v 4 + 208) 64 = QKV.delta i)
    (hRes : memLoad m (word v 4 + 264) 64 = sptr .x)
    (hPos : pos < 512) {w : Range}
    (hw : w ∈ FFN.hiddenWrites v m pos i file (sptr .xq) (sptr .xs)) :
    (w = (ChatZoneGeom.sp top + 96, 8) ∨ w = (ChatZoneGeom.sp top + 104, 8) ∨
     w = (ChatZoneGeom.sp top + 32, 8) ∨ w = (ChatZoneGeom.sp top + 64, 8) ∨
     w = (ChatZoneGeom.sp top + 80, 4) ∨ w = (ChatZoneGeom.sp top + 24, 4) ∨
     w = (ChatZoneGeom.sp top + 8, 4) ∨ w = (ChatZoneGeom.sp top - 8, 8) ∨
     w = (ChatZoneGeom.sp top - 12, 4) ∨ w = (ChatZoneGeom.sp top + 8, 8) ∨
     w = (ChatZoneGeom.sp top + 24, 8) ∨ w = (ChatZoneGeom.sp top + 72, 4) ∨
     w = (ChatZoneGeom.sp top - 92, 84) ∨ w = (ChatZoneGeom.sp top - 128, 120)) ∨
    HeapWrite sptr w := by
  have hQlay : Heads.Layer.qLayout v m (sptr .xq) (sptr .xs) =
      ⟨ChatZoneGeom.sp top, sptr .xb, ChatZoneGeom.tr top + 176, sptr .xq, sptr .xs, 4096⟩ := by
    unfold Heads.Layer.qLayout; rw [hDesc, hMod, hSp, g.load_xb]
  have hMat : Heads.Layer.matrix v m i file (sptr .xq) (sptr .xs) =
      ⟨.attentionOut, i, file, sptr .xq, sptr .xs, ChatZoneGeom.tr top + 176,
       wptr (.descriptor .attentionOut) + QKV.delta i, sptr .xb2, ChatZoneGeom.sp top⟩ := by
    unfold Heads.Layer.matrix; rw [hDesc, hOff, hMod, hSp, g.load_wAttOut, g.load_xb2, BitVec.add_comm (QKV.delta i)]
  have hNormOut : FFN.normOutput v m = sptr .xb := by
    unfold FFN.normOutput; rw [hMod]; exact g.load_xb
  rw [hSp] at hRes
  simp only [FFN.hiddenWrites, FFN.normalizedWrites, FFN.beforeScale, FFN.projectedWrites,
    Heads.Layer.beforeMatmul, Heads.Layer.callWrites, RMSNorm.Root.writes,
    hSp, hQlay, hMat, hRes, hNormOut, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((((hWF | ((rfl | rfl) | hQL1)) | (hMW | rfl)) | (rfl | rfl)) | rfl) | ((rfl | rfl) | hQL2))
  · rcases mem_writesFrom g hSp hMod hPos (by slot_bound) hWF with hS | hH
    · left; rcases hS with h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h]
    · exact Or.inr hH
  · left; simp
  · left; simp
  · rcases mem_quantLayoutWrites rfl hQL1 with hS | hH
    · left; simp [hS]
    · exact Or.inr hH
  · rcases mem_matrixWrites rfl (by slot_bound) rfl hMW with (hS | hS) | hH
    · left; simp [hS]
    · left; simp [hS]
    · exact Or.inr hH
  · exact Or.inr (isHeap_of_field .x (by slot_bound))
  · left; simp
  · left; simp
  · exact Or.inr (isHeap_of_field .xb (by slot_bound))
  · left; simp
  · left; simp
  · rcases mem_quantLayoutWrites rfl hQL2 with hS | hH
    · left; simp [hS]
    · exact Or.inr hH

/-- Establish the FFN input obligations in the reconstructed reference memory. -/
theorem layout {m top file wptr sptr} (g : HqFault.ChatZoneGeom m top file wptr sptr)
    (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0) (hHqNull : sptr .hq = 0 ∨ sptr .hs = 0)
    {v : Regs} {c : Call} {pos : Nat} {W} (hStart : Run.Shape c pos 0 v m W)
    (weights : AttentionNorm.LayerWeights v m 0)
    (hSpEq : Entry.sp c = ChatZoneGeom.sp top) (hModEq : Entry.model c = ChatZoneGeom.tr top)
    (hPosLt : pos < 512) :
    Run.DownFaultLayout v m 0 pos file (sptr .xq) (sptr .xs) (sptr .hq) (sptr .hs) := by
  have hSpV := hStart.regs.sp.trans hSpEq
  have hModM := (Run.modelAt hStart.memory hStart.regs.sp).trans hModEq
  have hXEq : Entry.x c = sptr .x := by
    apply (hStart.memory.fields 136 64 ⟨by decide,by decide⟩).symm.trans
    change memLoad m (Entry.model c + 136) 64 = _
    rw [hModEq]; exact g.load_x
  have hSpNat := g.sp_toNat; have hT := g.top_low; have hTrNat := g.tr_toNat
  have hApart : Apart m (Scores.model v m) 264 (word v 4) 280 := by
    rw [hModM, hSpV]
    exact g.injective.apart g.model_read.1 (g.stack_region (n := 280) (by slot_bound)).read.1
      (Or.inr (by change (ChatZoneGeom.sp top).toNat + 280 ≤ (ChatZoneGeom.tr top).toNat; omega))
  -- Transport `HqFault.ChatZoneGeom` to `ref := FFN.Incoming.reference v m 0`
  let ref := FFN.Incoming.reference v m 0
  have hSlotLayer : ∀ w ∈ FFN.Incoming.slotWrites v 0, LayerWrite top sptr w := by
    intro w hw
    simp only [FFN.Incoming.slotWrites, FFN.Incoming.slots, hSpV, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain ⟨sl, hsl, rfl⟩ := hw
    rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [Slot.range] <;> first
      | exact Or.inl (stackBand_of_add g (n := 8) (by slot_bound) (by slot_bound))
      | exact Or.inl (stackBand_of_add g (n := 4) (by slot_bound) (by slot_bound))
  have hRefFrame : KeptBytes m ref (FFN.Incoming.slotWrites v 0) :=
    Slot.frame (word v 4) m (FFN.Incoming.slots v 0)
  have gr : HqFault.ChatZoneGeom ref top file wptr sptr :=
    g.afterKept hRefFrame
      (outside_model_of_layer g hXq hXs hSlotLayer)
      (outside_rodata_of_layer g hXq hXs hSlotLayer)
      (outside_gs_of_layer g hXq hXs hSlotLayer)
      (fun wf => outside_weightDesc_of_layer g hXq hXs wf hSlotLayer)
  have hRefers := FFN.Incoming.refers (layer := 0) (hSpV ▸ g.stack_region (n := 280) (by slot_bound))
    (hModM ▸ g.model_read) hApart
  have hModRef : Scores.model v ref = ChatZoneGeom.tr top := hRefers.model.trans hModM
  have hPtrRef : memLoad ref (word v 4 + 112) 64 = ChatZoneGeom.tr top + 176 := by
    rw [hRefers.ptr, hSpV, ← hSpEq]; exact hStart.memory.ptr.trans (congrArg (· + 176) hModEq)
  have hOffRef : memLoad ref (word v 4 + 208) 64 = QKV.delta 0 := hRefers.offset
  have hResRef : memLoad ref (word v 4 + 264) 64 = sptr .x :=
    hRefers.residual.trans (hStart.regs.residual.trans hXEq)
  have hXNe := gr.checked_ne_zero .x rfl
  have hXb2Ne := gr.checked_ne_zero .xb2 rfl
  -- Exact equality of matrices and layouts at `ref`
  have hQlayRef : Heads.Layer.qLayout v ref (sptr .xq) (sptr .xs) =
      ⟨ChatZoneGeom.sp top, sptr .xb, ChatZoneGeom.tr top + 176, sptr .xq, sptr .xs, 4096⟩ := by
    unfold Heads.Layer.qLayout; rw [hPtrRef, hModRef, hSpV, gr.load_xb]
  have hFfnMatRef (site : Projection.Hidden.Site) :
      FFN.mat site v ref 0 file (sptr .xq) (sptr .xs) =
      ⟨site.kind, 0, file, sptr .xq, sptr .xs, ChatZoneGeom.tr top + 176,
       wptr (.descriptor site.kind) + QKV.delta 0,
       sptr (match site with | .gate => .hb | .up => .hb2), ChatZoneGeom.sp top⟩ := by
    unfold FFN.mat; rw [hPtrRef, hOffRef, hModRef, hSpV]
    cases site with
    | gate =>
      simp [Projection.Hidden.Site.kind, Projection.Hidden.Site.weightField,
        Projection.Hidden.Site.outputField]
      exact ⟨gr.load_wGate,gr.load_hb⟩
    | up =>
      simp [Projection.Hidden.Site.kind, Projection.Hidden.Site.weightField,
        Projection.Hidden.Site.outputField]
      exact ⟨gr.load_wUp,gr.load_hb2⟩
  have hHidW := fun (w : Range) hw => mem_hiddenWrites (w := w) (i := 0) (pos := pos) gr hSpV hModRef hPtrRef hOffRef hResRef hPosLt hw
  have hHidLayer : ∀ w ∈ FFN.hiddenWrites v ref pos 0 file (sptr .xq) (sptr .xs), LayerWrite top sptr w := by
    intro w hw; rcases hHidW w hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | hH
    · exact Or.inl (stackBand_of_add gr (off := 96) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 104) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 32) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 64) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 80) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 24) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 8) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub gr (d := 12) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 8) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 24) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 72) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub gr (d := 92) (n := 84) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
    · exact Or.inr hH
  have hHidSlot (off len : Nat) (hoff : off ≤ 368) (hlen : off + len ≤ 368)
      (hOk : ∀ a b, (a, b) ∈ [(96,8),(104,8),(32,8),(64,8),(80,4),(24,8),(8,8),(72,4)] → a + b ≤ off ∨ off + len ≤ a) :
      Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len)
        (FFN.hiddenWrites v ref pos 0 file (sptr .xq) (sptr .xs)) := by
    apply outside_stackSlot_of_split gr hXq hXs (by omega) (by omega)
    intro w hw; rcases hHidW w hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | hH
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 96 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 104 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 32 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 64 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 80 4 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (a := 24) (b := 4) (by slot_bound) (by slot_bound) (by have := hOk 24 8 (by slot_bound); omega))
    · exact Or.inl (stackRange_disj gr (a := 8) (b := 4) (by slot_bound) (by slot_bound) (by have := hOk 8 8 (by slot_bound); omega))
    · exact Or.inl (stackSubRange_disj gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackSubRange_disj gr (d := 12) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 8 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 24 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 72 4 (by slot_bound)))
    · exact Or.inl (stackSubRange_disj gr (d := 92) (n := 84) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackSubRange_disj gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
    · exact Or.inr hH
  have hSub_WF : ∀ w ∈ Heads.Layer.writesFrom v ref pos 32 0,
      w ∈ FFN.hiddenWrites v ref pos 0 file (sptr .xq) (sptr .xs) := fun w hw => by
    simp [FFN.hiddenWrites, FFN.normalizedWrites, FFN.beforeScale, FFN.projectedWrites,
      Heads.Layer.beforeMatmul, hw]
  have hSub_BM : ∀ w ∈ Heads.Layer.beforeMatmul v ref pos (sptr .xq) (sptr .xs),
      w ∈ FFN.hiddenWrites v ref pos 0 file (sptr .xq) (sptr .xs) := fun w hw => by
    simp [FFN.hiddenWrites, FFN.normalizedWrites, FFN.beforeScale, FFN.projectedWrites, hw]
  have hSub_PW : ∀ w ∈ FFN.projectedWrites v ref pos 0 file (sptr .xq) (sptr .xs),
      w ∈ FFN.hiddenWrites v ref pos 0 file (sptr .xq) (sptr .xs) := fun w hw => by
    simp [FFN.hiddenWrites, FFN.normalizedWrites, FFN.beforeScale, hw]
  have hCallL0 : ∀ w ∈ Heads.Layer.callWrites (word v 4), LayerWrite top sptr w := by
    intro w hw; simp only [Heads.Layer.callWrites, hSpV, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (stackBand_of_add gr (off := 8) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
  have hActFrameL0 : ∀ w ∈ FFN.activationFrame v
      (FFN.mat .gate v ref 0 file (sptr .xq) (sptr .xs))
      (FFN.mat .up v ref 0 file (sptr .xq) (sptr .xs)), LayerWrite top sptr w := by
    intro w hw
    simp only [FFN.activationFrame, SwiGLU.projectionWrites, Projection.Hidden.gateWrites,
      Projection.Hidden.Site.spills, SwiGLU.activationWrites, hSpV,
      hFfnMatRef .gate, hFfnMatRef .up, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | hMG) | hMU) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (stackBand_of_add gr (off := 112) (n := 8) (by slot_bound) (by slot_bound))
    · rcases mem_matrixWrites rfl (by slot_bound) rfl hMG with (rfl|rfl) | hH
      · exact Or.inl (stackBand_of_sub gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_sub gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · rcases mem_matrixWrites rfl (by slot_bound) rfl hMU with (rfl|rfl) | hH
      · exact Or.inl (stackBand_of_sub gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_sub gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · exact Or.inl (stackBand_of_add gr (off := 32) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 24) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add gr (off := 8) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · have hEq : ChatZoneGeom.sp top - 8 - 4 = ChatZoneGeom.sp top - BitVec.ofNat 64 12 := by bv_omega
      rw [hEq]; exact Or.inl (stackBand_of_sub gr (d := 12) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inr (isHeap_of_field .hb (by slot_bound))
  have hActL0 : ∀ w ∈ FFN.activatedWrites v ref pos 0 file (sptr .xq) (sptr .xs), LayerWrite top sptr w := by
    intro w hw; rcases List.mem_append.mp hw with h1 | h2
    · exact hHidLayer w h1
    · exact hActFrameL0 w h2
  have hActSlot (off len : Nat) (hoff : off ≤ 368) (hlen : off + len ≤ 368) (hGe120 : 120 ≤ off) :
      Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len)
        (FFN.activatedWrites v ref pos 0 file (sptr .xq) (sptr .xs)) := by
    apply outside_append_cg (hHidSlot off len hoff hlen (by
      intro a b hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      omega))
    apply outside_stackSlot_of_split gr hXq hXs (by omega) (by omega)
    intro w hw
    simp only [FFN.activationFrame, SwiGLU.projectionWrites, Projection.Hidden.gateWrites,
      Projection.Hidden.Site.spills, SwiGLU.activationWrites, hSpV,
      hFfnMatRef .gate, hFfnMatRef .up, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | hMG) | hMU) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (stackRange_disj gr (a := 112) (b := 8) (by decide) (by decide) (by omega))
    · rcases mem_matrixWrites rfl (by slot_bound) rfl hMG with (rfl|rfl) | hH
      · exact Or.inl (stackSubRange_disj gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · rcases mem_matrixWrites rfl (by slot_bound) rfl hMU with (rfl|rfl) | hH
      · exact Or.inl (stackSubRange_disj gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · exact Or.inl (stackRange_disj gr (a := 32) (b := 8) (by decide) (by decide) (by omega))
    · exact Or.inl (stackRange_disj gr (a := 24) (b := 4) (by decide) (by decide) (by omega))
    · exact Or.inl (stackRange_disj gr (a := 8) (b := 4) (by decide) (by decide) (by omega))
    · exact Or.inl (stackSubRange_disj gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · have hEq : ChatZoneGeom.sp top - 8 - 4 = ChatZoneGeom.sp top - BitVec.ofNat 64 12 := by bv_omega
      rw [hEq]; exact Or.inl (stackSubRange_disj gr (d := 12) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inr (isHeap_of_field .hb (by slot_bound))
  -- Build each field of `DownFaultBody` at `ref`
  have hProjMatRef : Heads.Layer.matrix v ref 0 file (sptr .xq) (sptr .xs) =
      ⟨.attentionOut, 0, file, sptr .xq, sptr .xs, ChatZoneGeom.tr top + 176,
       wptr (.descriptor .attentionOut) + 0, sptr .xb2, ChatZoneGeom.sp top⟩ := by
    unfold Heads.Layer.matrix; rw [hOffRef, hPtrRef, hSpV, hModRef, gr.load_wAttOut, gr.load_xb2, BitVec.add_comm (QKV.delta 0)]
    rfl
  have hHidPtrRef : memLoad ref (word v 4 + 224) 64 = ChatZoneGeom.tr top + 192 := by
    rw [hRefers.hiddenPtr, hStart.regs.sp]
    exact (hStart.memory.slots ⟨224,64,Entry.model c+192⟩ (by simp [Run.permanent])).trans (congrArg (· + 192) hModEq)
  have hDownLayRef : FFN.downLayout v ref (sptr .hq) (sptr .hs) =
      ⟨ChatZoneGeom.sp top, sptr .hb, ChatZoneGeom.tr top + 192, sptr .hq, sptr .hs, 11008⟩ := by
    unfold FFN.downLayout
    rw [hHidPtrRef, hModRef, hSpV, gr.load_hb]
  have hCacheRef := hRefers.cache
  have hBoundRef := hRefers.bound.trans (congrArg (BitVec.setWidth 32) hStart.regs.bound)
  have hQuantizer : Heads.Layer.Quantizer v ref (sptr .xq) (sptr .xs) pos :=
    ⟨hQlayRef ▸ gr.quantizeSpaceXq hXq hXs,
     by rw [hQlayRef]; exact outside_modelSub_of_layer gr hXq hXs (off := 176) (len := 16) (by slot_bound)
          (fun w hw => hHidLayer w (hSub_WF w hw)),
     by rw [quantizeGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs (fun w hw => hHidLayer w (hSub_WF w hw)),
     by rw [hQlayRef]; exact outside_modelSub_of_layer gr hXq hXs (off := 176) (len := 16) (by slot_bound) hCallL0,
     by rw [quantizeGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs hCallL0, by
       rw [hQlayRef,hSpV]
       apply outside_stackSlot_of_split gr hXq hXs (off := 8) (len := 4) (by slot_bound) (by slot_bound)
       intro w hw
       rcases List.mem_append.mp hw with h | h
       · rcases List.mem_singleton.mp h with rfl
         exact Or.inl (stackSubRange_disj gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
       · rcases mem_quantLayoutWrites rfl h with rfl | hh
         · exact Or.inl (stackSubRange_disj gr (d := 92) (n := 84) (by slot_bound) (by slot_bound))
         · exact Or.inr hh⟩
  have hProjector : Heads.Layer.Projector v ref pos 0 file (sptr .xq) (sptr .xs) :=
    ⟨hCacheRef,
     by rw [hProjMatRef]; exact gr.projectionMemoryPre .attentionOut .xb2 rfl rfl hXb2Ne hXq hXs (by slot_bound),
     hBoundRef,
     by rw [hProjMatRef]; exact outside_modelSub_of_layer gr hXq hXs (off := 176) (len := 16) (by slot_bound)
          (fun w hw => hHidLayer w (hSub_BM w hw)),
     by rw [hProjMatRef]; exact outside_weightDesc16_of_layer gr hXq hXs .attentionOut (i := 0) (by decide)
          (fun w hw => hHidLayer w (hSub_BM w hw)),
     by rw [matmulGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs (fun w hw => hHidLayer w (hSub_BM w hw)),
     hSpV ▸ (fun w hw => hHidSlot 208 8 (by slot_bound) (by slot_bound) (by slot_bound) w (hSub_BM w hw)),
     hSpV ▸ (fun w hw => hHidSlot 192 4 (by slot_bound) (by slot_bound) (by slot_bound) w (hSub_BM w hw)),
     hModRef ▸ outside_model_of_layer gr hXq hXs (fun w hw => hHidLayer w (hSub_BM w hw)),
     by rw [hProjMatRef]; exact (gr.sRW .xb2 hXb2Ne).1,
     hResRef ▸ (gr.sRW .x hXNe).1,
     hResRef ▸ (gr.sRW .x hXNe).2.1,
     by rw [hProjMatRef, hResRef]; exact gr.sDisjS .xb2 .x (by slot_bound) hXb2Ne hXNe,
     by rw [hSpV, hProjMatRef]
        exact (numDisjoint_within_right_cg (by simpa using gr.stackAdd_within_window (off := 0) (n := 196) (by slot_bound) (by slot_bound))
          (gr.sDisjWin .xb2 hXb2Ne)).symm⟩
  have hFields : FFN.Fields v ref pos 0 file (sptr .xq) (sptr .xs) :=
    ⟨hSpV ▸ (fun w hw => hHidSlot 56 8 (by slot_bound) (by slot_bound) (by slot_bound) w (hSub_PW w hw)),
     hModRef ▸ outside_model_of_layer gr hXq hXs (fun w hw => hHidLayer w (hSub_PW w hw))⟩
  have hDownIn : Run.DownFaultInput v ref (sptr .hq) (sptr .hs)
      (FFN.activatedWrites v ref pos 0 file (sptr .xq) (sptr .xs)) :=
    ⟨hDownLayRef ▸ gr.quantizeFaultSpaceHq,
     hSpV ▸ hActSlot 224 8 (by slot_bound) (by slot_bound) (by slot_bound),
     hSpV ▸ hActSlot 272 4 (by slot_bound) (by slot_bound) (by slot_bound),
     by rw [hDownLayRef]; exact outside_modelSub_of_layer gr hXq hXs (off := 192) (len := 16) (by slot_bound) hActL0,
     by rw [quantizeGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs hActL0,
     by rw [hDownLayRef]; exact outside_modelSub_of_layer gr hXq hXs (off := 192) (len := 16) (by slot_bound) hCallL0,
     by rw [quantizeGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs hCallL0,
     hHqNull⟩
  obtain ⟨hScaleIn,hQuantFields,hMatrices,hActivation⟩ :=
    FfnMatrices.body g hXq hXs (by slot_bound) hStart weights hSpEq hModEq hPosLt
  have hBody : Run.DownFaultBody v ref pos 0 file (sptr .xq) (sptr .xs) (sptr .hq) (sptr .hs) :=
    ⟨hQuantizer, hProjector, hFields, hScaleIn, hQuantFields, hMatrices, hActivation,
     hSpV ▸ hHidSlot 248 8 (by slot_bound) (by slot_bound) (by slot_bound), hDownIn⟩
  have xb : word v 3 = sptr .xb := by
    apply hStart.regs.out.trans ((hStart.memory.fields 144 64 ⟨by decide, by decide⟩).symm.trans ?_)
    change memLoad m (Entry.model c + 144) 64 = _
    rw [hModEq]; exact g.load_xb
  have hProtL0 := FfnProtect.layerWrites g (by slot_bound) hStart hSpEq hModEq xb hPosLt
  have hProtect : Run.DownFaultProtect v ref 0 file (sptr .xq) (sptr .xs)
      (FFN.Incoming.slotWrites v 0 ++ AttentionNorm.toHeadWrites v m 0 pos file (sptr .xq) (sptr .xs)) :=
    ⟨hPtrRef ▸ outside_modelSub_of_layer gr hXq hXs (off := 176) (len := 16) (by slot_bound) hProtL0,
     hHidPtrRef ▸ outside_modelSub_of_layer gr hXq hXs (off := 192) (len := 16) (by slot_bound) hProtL0,
     by rw [matmulGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs hProtL0,
     by rw [quantizeGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs hProtL0,
     by rw [hProjMatRef]; exact outside_weightDesc16_of_layer gr hXq hXs .attentionOut (i := 0) (by decide) hProtL0,
     fun site => by
       rw [hFfnMatRef site]
       exact outside_weightDesc16_of_layer gr hXq hXs site.kind (i := 0)
         (by cases site <;> decide) hProtL0⟩
  exact ⟨hBody, hProtect, InitialWrites.stableOutside g hXq hXs (by slot_bound) hStart hSpEq hModEq xb hPosLt, hApart⟩

end ProvableZdr.Llama2c.Parts.Forward.HqDown
