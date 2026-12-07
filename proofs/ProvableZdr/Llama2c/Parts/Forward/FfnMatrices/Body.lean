import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry
namespace ProvableZdr.Llama2c.Parts.Forward.FfnMatrices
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

/-- The gate and up projections select a 16-byte descriptor for the current layer. -/
private theorem projectionMemoryPre {m top file wptr sptr} (g : HqFault.ChatZoneGeom m top file wptr sptr)
    (f : Weight) (outF : ProvableZdr.Llama2c.RunState.Field)
    (hCols : f.cols = 4096) (hRows : 4 * f.rows = outF.bytes)
    (hOutNe : sptr outF ≠ 0) (hXqNe : sptr .xq ≠ 0) (hXsNe : sptr .xs ≠ 0)
    {layer : Nat} (hLayer : layer < f.layers) :
    Projection.MemoryPre Img.image.code Img.place_matmul m
      ⟨f, layer, file, sptr .xq, sptr .xs, ChatZoneGeom.tr top + 176, wptr (.descriptor f) + BitVec.ofNat 64 (16*layer), sptr outF, ChatZoneGeom.sp top⟩ := by
  have hSpNat := g.sp_toNat; have hT := g.top_low; have hTrNat := g.tr_toNat
  have hBotEq : (Projection.Matrix.bottom
      ⟨f, layer, file, sptr .xq, sptr .xs, ChatZoneGeom.tr top + 176, wptr (.descriptor f) + BitVec.ofNat 64 (16*layer), sptr outF, ChatZoneGeom.sp top⟩) =
      ChatZoneGeom.sp top - 128 := by
    unfold Projection.Matrix.bottom; bv_omega
  have hDescNat : (ChatZoneGeom.tr top + 176).toNat = (ChatZoneGeom.tr top).toNat + 176 :=
    toNat_add_ofNat g.model_read.1 (by slot_bound)
  have hDescWin : Within (ChatZoneGeom.tr top + 176, 16) (windowRange top 32712 56) :=
    g.window_sub_range (by omega) (by omega)
  have hBotWin : Within (ChatZoneGeom.sp top - 128, 128) (windowRange top 32712 56) :=
    g.stackSub_within_window (by slot_bound) (by slot_bound)
  have hBotNat : (ChatZoneGeom.sp top - 128).toNat = (ChatZoneGeom.sp top).toNat - 128 :=
    g.sp_sub_toNat (by slot_bound)
  have hWtFit : Within (wptr (.descriptor f) + BitVec.ofNat 64 (16*layer), 16)
      (wptr (.descriptor f), (ProvableZdr.Llama2c.MapWeights.Allocation.descriptor f).bytes) := descWithin g f hLayer
  have hXqRW := g.sRW .xq hXqNe
  have hXsRW := g.sRW .xs hXsNe
  have hOutRW := g.sRW outF hOutNe
  have hWtRW := g.wRW (.descriptor f)
  have hXsBytes : ProvableZdr.Llama2c.RunState.Field.xs.bytes = 16384 := rfl
  refine ⟨hLayer, by dsimp only; omega,
    hBotEq ▸ g.stackSub_read (d := 128) (n := 128) (by slot_bound) (by slot_bound),
    hBotEq ▸ g.stackSub_write (d := 128) (n := 128) (by slot_bound) (by slot_bound),
    g.fileRead,
    by rw [hCols]; exact hXqRW.1,
    by rw [hCols]; exact hXsRW.1.sub (Nat.le_refl _) (by dsimp only; rw [hXsBytes]; omega),
    by rw [hRows]; exact hOutRW.2.1,
    (⟨by decide, by decide⟩ : Fits 176 16 264).read g.model_read,
    hWtRW.1.sub hWtFit.1 hWtFit.2,
    g.load_xq,
    by
      dsimp only
      have addr : ChatZoneGeom.tr top + 176 + 8 = ChatZoneGeom.tr top + 184 := by bv_omega
      rw [addr]; exact g.load_xs,
    by simpa [Projection.Matrix.buffers, Matmul.Buffers.weightQ] using g.load_weightQuant f hLayer,
    by simpa [Projection.Matrix.buffers, Matmul.Buffers.weightS] using g.load_weightScale f hLayer,
    by rw [matmulGS_eq_cg]; exact g.gs.1,
    by rw [matmulGS_eq_cg]; exact g.gs.2,
    by rw [hBotEq, matmulGS_eq_cg]; exact numDisjoint_within_right_cg hBotWin g.window_disj_gs,
    by rw [hBotEq, hRows]; exact (numDisjoint_within_right_cg hBotWin (g.sDisjWin outF hOutNe)).symm,
    by rw [hBotEq]; unfold NumDisjoint; right; dsimp only; omega,
    by
      rw [hBotEq]
      exact numDisjoint_within_left_cg hWtFit
        (numDisjoint_within_right_cg hBotWin (g.wDisjWin (.descriptor f))),
    by rw [hRows]; exact (numDisjoint_within_right_cg hDescWin (g.sDisjWin outF hOutNe)).symm,
    by rw [hRows]; exact (numDisjoint_within_right_cg hWtFit (g.sDisjW outF (.descriptor f) hOutNe)).symm,
    g.injective⟩

/-- Bound the per-head writes by concrete stack slots and their owning run buffers. -/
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
        | exact Or.inr (isHeap_of_sub .att (by decide)
            (within_offset_field g .att hAttNe (by change 16384 * h0 + 4 * (pos + 1) ≤ 524288; omega)))
        | exact Or.inr (isHeap_of_sub .xb (by decide)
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
theorem body {m top file wptr sptr} (g : HqFault.ChatZoneGeom m top file wptr sptr)
    (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {v : Regs} {c : Call} {pos i : Nat} {W} (hi : i < 32) (hStart : Run.Shape c pos i v m W)
    (weights : AttentionNorm.LayerWeights v m i)
    (hSpEq : Entry.sp c = ChatZoneGeom.sp top) (hModEq : Entry.model c = ChatZoneGeom.tr top)
    (hPosLt : pos < 512) :
    let ref := FFN.Incoming.reference v m i
    FFN.ScaleInput v ref pos i file (sptr .xq) (sptr .xs) ∧
    FFN.QuantFields v ref pos i file (sptr .xq) (sptr .xs) ∧
    FFN.Matrices v ref i file (sptr .xq) (sptr .xs) (FFN.hiddenWrites v ref pos i file (sptr .xq) (sptr .xs)) ∧
    SwiGLU.ProductSpace v ref (FFN.mat .gate v ref i file (sptr .xq) (sptr .xs))
      (FFN.mat .up v ref i file (sptr .xq) (sptr .xs)) := by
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
  -- Transport `HqFault.ChatZoneGeom` to `ref := FFN.Incoming.reference v m i`
  let ref := FFN.Incoming.reference v m i
  have hSlotLayer : ∀ w ∈ FFN.Incoming.slotWrites v i, LayerWrite top sptr w := by
    intro w hw
    simp only [FFN.Incoming.slotWrites, FFN.Incoming.slots, hSpV, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain ⟨sl, hsl, rfl⟩ := hw
    rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [Slot.range] <;> first
      | exact Or.inl (stackBand_of_add g (n := 8) (by decide) (by decide))
      | exact Or.inl (stackBand_of_add g (n := 4) (by decide) (by decide))
  have hRefFrame : KeptBytes m ref (FFN.Incoming.slotWrites v i) :=
    Slot.frame (word v 4) m (FFN.Incoming.slots v i)
  have gr : HqFault.ChatZoneGeom ref top file wptr sptr :=
    g.afterKept hRefFrame
      (outside_model_of_layer g hXq hXs hSlotLayer)
      (outside_rodata_of_layer g hXq hXs hSlotLayer)
      (outside_gs_of_layer g hXq hXs hSlotLayer)
      (fun wf => outside_weightDesc_of_layer g hXq hXs wf hSlotLayer)
  have hRefers := FFN.Incoming.refers (layer := i) (hSpV ▸ g.stack_region (n := 280) (by slot_bound))
    (hModM ▸ g.model_read) hApart
  have hModRef : Scores.model v ref = ChatZoneGeom.tr top := hRefers.model.trans hModM
  have hPtrRef : memLoad ref (word v 4 + 112) 64 = ChatZoneGeom.tr top + 176 := by
    rw [hRefers.ptr, hSpV, ← hSpEq]; exact hStart.memory.ptr.trans (congrArg (· + 176) hModEq)
  have hOffRef : memLoad ref (word v 4 + 208) 64 = QKV.delta i := hRefers.offset
  have hResRef : memLoad ref (word v 4 + 264) 64 = sptr .x :=
    hRefers.residual.trans (hStart.regs.residual.trans hXEq)
  have hHidCountRef : memLoad ref (word v 4 + 272) 32 = 11008 := by
    rw [hRefers.hidden, hSpV, ← hSpEq]; exact hStart.memory.slots ⟨272,32,11008⟩ (by simp [Run.permanent])
  have hHidBytesRef : memLoad ref (word v 4 + 248) 64 = 44032 := by
    rw [hRefers.hiddenBytes, hSpV, ← hSpEq]; exact hStart.memory.slots ⟨248,64,44032⟩ (by simp [Run.permanent])
  have hXNe := gr.checked_ne_zero .x rfl
  have hXbNe := gr.checked_ne_zero .xb rfl
  have hHbNe := gr.checked_ne_zero .hb rfl
  have hHb2Ne := gr.checked_ne_zero .hb2 rfl
  -- Exact equality of matrices and layouts at `ref`
  have hQlayRef : Heads.Layer.qLayout v ref (sptr .xq) (sptr .xs) =
      ⟨ChatZoneGeom.sp top, sptr .xb, ChatZoneGeom.tr top + 176, sptr .xq, sptr .xs, 4096⟩ := by
    unfold Heads.Layer.qLayout; rw [hPtrRef, hModRef, hSpV, gr.load_xb]
  have hFfnMatRef (site : Projection.Hidden.Site) :
      FFN.mat site v ref i file (sptr .xq) (sptr .xs) =
      ⟨site.kind, i, file, sptr .xq, sptr .xs, ChatZoneGeom.tr top + 176,
       wptr (.descriptor site.kind) + QKV.delta i,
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
  have hHidW := fun (w : Range) hw => mem_hiddenWrites (w := w) (i := i) (pos := pos) gr hSpV hModRef hPtrRef hOffRef hResRef hPosLt hw
  have hHidLayer : ∀ w ∈ FFN.hiddenWrites v ref pos i file (sptr .xq) (sptr .xs), LayerWrite top sptr w := by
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
        (FFN.hiddenWrites v ref pos i file (sptr .xq) (sptr .xs)) := by
    apply outside_stackSlot_of_split gr hXq hXs (by omega) (by omega)
    intro w hw; rcases hHidW w hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | hH
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 96 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 104 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 32 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 64 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 80 4 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (a := 24) (b := 4) (by decide) (by decide) (by have := hOk 24 8 (by slot_bound); omega))
    · exact Or.inl (stackRange_disj gr (a := 8) (b := 4) (by decide) (by decide) (by have := hOk 8 8 (by slot_bound); omega))
    · exact Or.inl (stackSubRange_disj gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackSubRange_disj gr (d := 12) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 8 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 24 8 (by slot_bound)))
    · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) (hOk 72 4 (by slot_bound)))
    · exact Or.inl (stackSubRange_disj gr (d := 92) (n := 84) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackSubRange_disj gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
    · exact Or.inr hH
  have hSub_BS : ∀ w ∈ FFN.beforeScale v ref pos i file (sptr .xq) (sptr .xs),
      w ∈ FFN.hiddenWrites v ref pos i file (sptr .xq) (sptr .xs) := fun w hw => by
    simp [FFN.hiddenWrites, FFN.normalizedWrites, hw]
  have hSub_NW : ∀ w ∈ FFN.normalizedWrites v ref pos i file (sptr .xq) (sptr .xs),
      w ∈ FFN.hiddenWrites v ref pos i file (sptr .xq) (sptr .xs) := fun w hw => by
    simp [FFN.hiddenWrites, hw]
  have hGateSpillLayer : ∀ w ∈ FFN.gateSpill (word v 4), LayerWrite top sptr w := by
    intro w hw; simp only [FFN.gateSpill, hSpV, List.mem_singleton] at hw; subst hw
    exact Or.inl (stackBand_of_add gr (off := 112) (n := 8) (by slot_bound) (by slot_bound))
  have hGateFrameLayer : ∀ w ∈ FFN.gateFrame (word v 4) (FFN.mat .gate v ref i file (sptr .xq) (sptr .xs)),
      LayerWrite top sptr w := by
    intro w hw
    simp only [FFN.gateFrame, hFfnMatRef .gate, List.mem_append] at hw
    rcases hw with hS | hM
    · exact hGateSpillLayer w hS
    · rcases mem_matrixWrites rfl (by slot_bound) rfl hM with (rfl|rfl) | hH
      · exact Or.inl (stackBand_of_sub gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_sub gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
  have hFfnNormConsts := ffnNormConsts_of_rodata gr.rodata

  have hDispRef : memLoad ref (word v 4 + 200) 64 = FFN.offset i :=
    hRefers.displacement.trans weights.displacement
  let off := 524544 + i*16384
  have hRmsFfnEq : FFN.normWeights v ref i = file + BitVec.ofNat 64 off := by
    unfold FFN.normWeights FFN.offset off
    rw [hModRef, gr.load_rmsFfn, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have hRmsFfnWithin : Within (file + BitVec.ofNat 64 off, 16384) (file, Spec.Llama2c.ckptLen) := by
    have fit : off + 16384 ≤ Spec.Llama2c.ckptLen := by
      have : 1048832 ≤ Spec.Llama2c.ckptLen := by decide
      dsimp only [off]; omega
    have hA := toNat_add_ofNat gr.fileRead.1 (by omega : off < Spec.Llama2c.ckptLen)
    unfold Within; dsimp only; rw [hA]; omega
  have hNormOutRef : FFN.normOutput v ref = sptr .xb := by
    unfold FFN.normOutput; rw [hModRef]; exact gr.load_xb
  have hScaleIn : FFN.ScaleInput v ref pos i file (sptr .xq) (sptr .xs) := by
    have hS8 : (ChatZoneGeom.sp top - 8).toNat = (ChatZoneGeom.sp top).toNat - 8 := gr.sp_sub_toNat (by slot_bound)
    have hA8 : (ChatZoneGeom.sp top + 8).toNat = (ChatZoneGeom.sp top).toNat + 8 := gr.sp_add_toNat (by slot_bound)
    refine ⟨⟨⟨hSpV ▸ gr.stackAdd_read (off := 8) (n := 4) (by slot_bound) (by slot_bound),
      hSpV ▸ gr.stackAdd_write (off := 8) (n := 4) (by slot_bound) (by slot_bound),
      hSpV ▸ gr.stackSub_read (d := 8) (n := 8) (by slot_bound) (by slot_bound),
      hSpV ▸ gr.stackSub_write (d := 8) (n := 8) (by slot_bound) (by slot_bound),
      by rw [hSpV]; exact gr.injective.apart
           (gr.stackAdd_read (off := 8) (n := 4) (by slot_bound) (by slot_bound)).1
           (gr.stackSub_read (d := 8) (n := 8) (by slot_bound) (by slot_bound)).1
           (Or.inr (by change (ChatZoneGeom.sp top - 8).toNat + 8 ≤ (ChatZoneGeom.sp top + 8).toNat; omega))⟩,
      hFfnNormConsts.1, hFfnNormConsts.2,
      hSpV ▸ gr.stackAdd_read (off := 196) (n := 4) (by slot_bound) (by slot_bound)⟩,
      hDispRef,
      hSpV ▸ (fun w hw => hHidSlot 200 8 (by slot_bound) (by slot_bound) (by slot_bound) w (hSub_BS w hw)),
      hSpV ▸ (fun w hw => hHidSlot 192 4 (by slot_bound) (by slot_bound) (by slot_bound) w (hSub_BS w hw)),
      hRmsFfnEq ▸ gr.fileRead.sub hRmsFfnWithin.1 hRmsFfnWithin.2,
      hNormOutRef ▸ (gr.sRW .xb hXbNe).2.1,
      by rw [hRmsFfnEq, hNormOutRef]; exact (numDisjoint_within_right_cg hRmsFfnWithin (gr.sDisjFile .xb hXbNe)).symm,
      by rw [hResRef, hNormOutRef]; exact gr.sDisjS .x .xb (by slot_bound) hXNe hXbNe⟩
  have hQuantFields : FFN.QuantFields v ref pos i file (sptr .xq) (sptr .xs) :=
    ⟨hSpV ▸ (fun w hw => hHidSlot 112 8 (by slot_bound) (by slot_bound) (by slot_bound) w (hSub_NW w hw)),
     by rw [hQlayRef]; exact outside_modelSub_of_layer gr hXq hXs (off := 176) (len := 16) (by slot_bound)
          (fun w hw => hHidLayer w (hSub_NW w hw)),
     by rw [quantizeGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs (fun w hw => hHidLayer w (hSub_NW w hw))⟩
  have hMatrices : FFN.Matrices v ref i file (sptr .xq) (sptr .xs)
      (FFN.hiddenWrites v ref pos i file (sptr .xq) (sptr .xs)) :=
    ⟨hHidCountRef,
     hSpV ▸ hHidSlot 56 8 (by slot_bound) (by slot_bound) (by slot_bound),
     hSpV ▸ hHidSlot 208 8 (by slot_bound) (by slot_bound) (by slot_bound),
     hSpV ▸ hHidSlot 272 4 (by slot_bound) (by slot_bound) (by slot_bound),
     hModRef ▸ outside_model_of_layer gr hXq hXs hHidLayer,
     hModRef ▸ outside_model_of_layer gr hXq hXs hGateSpillLayer,
     fun site => by
       rw [hFfnMatRef site]
       cases site with
       | gate => exact projectionMemoryPre gr .gate .hb rfl rfl hHbNe hXq hXs hi
       | up => exact projectionMemoryPre gr .up .hb2 rfl rfl hHb2Ne hXq hXs hi,
     hPtrRef ▸ outside_modelSub_of_layer gr hXq hXs (off := 176) (len := 16) (by slot_bound) hHidLayer,
     fun site => by
       rw [hFfnMatRef site]; exact outside_weightDesc16_of_layer gr hXq hXs site.kind
         (by cases site <;> exact hi) hHidLayer,
     by rw [matmulGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs hHidLayer,
     hPtrRef ▸ outside_modelSub_of_layer gr hXq hXs (off := 176) (len := 16) (by slot_bound) hGateSpillLayer,
     by rw [hFfnMatRef .gate]; exact outside_weightDesc16_of_layer gr hXq hXs .gate hi hGateSpillLayer,
     by rw [matmulGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs hGateSpillLayer,
     by rw [hModRef]; simpa using outside_modelSub_of_layer gr hXq hXs (off := 0) (len := 176) (by slot_bound) hGateFrameLayer,
     hPtrRef ▸ outside_modelSub_of_layer gr hXq hXs (off := 176) (len := 16) (by slot_bound) hGateFrameLayer,
     by rw [hFfnMatRef .up]; exact outside_weightDesc16_of_layer gr hXq hXs .up hi hGateFrameLayer,
     by rw [matmulGS_eq_cg]; exact outside_gs_of_layer gr hXq hXs hGateFrameLayer,
     by rw [hSpV, hFfnMatRef .gate]
        exact (numDisjoint_within_right_cg (by simpa using gr.stackAdd_within_window (off := 0) (n := 276) (by slot_bound) (by slot_bound))
          (gr.sDisjWin .hb hHbNe)).symm⟩
  have hSwigluConsts := swigluConsts_of_rodata gr.rodata
  have hActivation : SwiGLU.ProductSpace v ref
      (FFN.mat .gate v ref i file (sptr .xq) (sptr .xs))
      (FFN.mat .up v ref i file (sptr .xq) (sptr .xs)) := by
    have hSub12Eq : ChatZoneGeom.sp top - 8 - 4 = ChatZoneGeom.sp top - 12 := by bv_omega
    have hS8 : (ChatZoneGeom.sp top - 8).toNat = (ChatZoneGeom.sp top).toNat - 8 := gr.sp_sub_toNat (by slot_bound)
    have hS12 : (ChatZoneGeom.sp top - 12).toNat = (ChatZoneGeom.sp top).toNat - 12 := gr.sp_sub_toNat (by slot_bound)
    have hA32 : (ChatZoneGeom.sp top + 32).toNat = (ChatZoneGeom.sp top).toNat + 32 := gr.sp_add_toNat (by slot_bound)
    have hA24 : (ChatZoneGeom.sp top + 24).toNat = (ChatZoneGeom.sp top).toNat + 24 := gr.sp_add_toNat (by slot_bound)
    have hA8 : (ChatZoneGeom.sp top + 8).toNat = (ChatZoneGeom.sp top).toNat + 8 := gr.sp_add_toNat (by slot_bound)
    have hProjSlot (off len : Nat) (hoff : off ≤ 368) (hlen : off + len ≤ 368)
        (h112 : 112 + 8 ≤ off ∨ off + len ≤ 112) :
        Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len)
          (SwiGLU.projectionWrites v (FFN.mat .gate v ref i file (sptr .xq) (sptr .xs))
            (FFN.mat .up v ref i file (sptr .xq) (sptr .xs))) := by
      apply outside_stackSlot_of_split gr hXq hXs (by omega) (by omega)
      intro w hw
      simp only [SwiGLU.projectionWrites, Projection.Hidden.gateWrites, Projection.Hidden.Site.spills,
        hSpV, hFfnMatRef .gate, hFfnMatRef .up, List.mem_append, List.mem_singleton] at hw
      rcases hw with (rfl | hMG) | hMU
      · exact Or.inl (stackRange_disj gr (by slot_bound) (by slot_bound) h112)
      · rcases mem_matrixWrites rfl (by slot_bound) rfl hMG with (rfl|rfl) | hH
        · exact Or.inl (stackSubRange_disj gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
        · exact Or.inl (stackSubRange_disj gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
        · exact Or.inr hH
      · rcases mem_matrixWrites rfl (by slot_bound) rfl hMU with (rfl|rfl) | hH
        · exact Or.inl (stackSubRange_disj gr (d := 8) (n := 8) (by slot_bound) (by slot_bound))
        · exact Or.inl (stackSubRange_disj gr (d := 128) (n := 120) (by slot_bound) (by slot_bound))
        · exact Or.inr hH
    refine ⟨⟨hSwigluConsts.1, hSwigluConsts.2.1, expfReads_of_rodata gr.rodata, swigluRetBelow_cg,
      hSpV ▸ gr.stackAdd_write (off := 8) (n := 4) (by slot_bound) (by slot_bound),
      hSpV ▸ gr.stackSub_write (d := 8) (n := 8) (by slot_bound) (by slot_bound),
      hSpV ▸ gr.stackSub_read (d := 8) (n := 8) (by slot_bound) (by slot_bound),
      hSpV ▸ (hSub12Eq ▸ gr.stackSub_write (d := 12) (n := 4) (by slot_bound) (by slot_bound)),
      hSpV ▸ (hSub12Eq ▸ gr.stackSub_read (d := 12) (n := 4) (by slot_bound) (by slot_bound)),
      by rw [hSpV]; exact gr.injective.apart
           (gr.stackSub_read (d := 8) (n := 8) (by slot_bound) (by slot_bound)).1
           (hSub12Eq ▸ gr.stackSub_read (d := 12) (n := 4) (by slot_bound) (by slot_bound)).1
           (Or.inr (by rw [hSub12Eq]; change (ChatZoneGeom.sp top - 12).toNat + 4 ≤ (ChatZoneGeom.sp top - 8).toNat; omega))⟩,
      hHidBytesRef,
      hSpV ▸ hProjSlot 248 8 (by slot_bound) (by slot_bound) (by slot_bound),
      hSpV ▸ hProjSlot 8 4 (by slot_bound) (by slot_bound) (by slot_bound),
      hSwigluConsts.2.2,
      hSpV ▸ (gr.stack_region (n := 40) (by slot_bound)).write,
      by rw [hFfnMatRef .gate]; exact (gr.sRW .hb hHbNe).1,
      by rw [hFfnMatRef .up]; exact (gr.sRW .hb2 hHb2Ne).1,
      ?_⟩
    intro r hr
    rw [hSpV, hFfnMatRef .gate] at hr
    rw [hSpV]
    simp only [SwiGLU.activationWrites, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hRd32 := gr.stackAdd_read (off := 32) (n := 8) (by slot_bound) (by slot_bound)
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact gr.injective.apart hRd32.1 (gr.stackAdd_read (off := 24) (n := 4) (by slot_bound) (by slot_bound)).1
        (Or.inr (by dsimp only; omega))
    · exact gr.injective.apart hRd32.1 (gr.stackAdd_read (off := 8) (n := 4) (by slot_bound) (by slot_bound)).1
        (Or.inr (by dsimp only; omega))
    · exact gr.injective.apart hRd32.1 (gr.stackSub_read (d := 8) (n := 8) (by slot_bound) (by slot_bound)).1
        (Or.inr (by dsimp only; omega))
    · exact gr.injective.apart hRd32.1 (hSub12Eq ▸ gr.stackSub_read (d := 12) (n := 4) (by slot_bound) (by slot_bound)).1
        (Or.inr (by rw [hSub12Eq]; dsimp only; omega))
    · exact gr.injective.apart hRd32.1 (gr.sRW .hb hHbNe).2.2
        (numDisjoint_within_right_cg (gr.stackAdd_within_window (off := 32) (n := 8) (by slot_bound) (by slot_bound))
          (gr.sDisjWin .hb hHbNe)).symm
  exact ⟨hScaleIn,hQuantFields,hMatrices,hActivation⟩

end ProvableZdr.Llama2c.Parts.Forward.FfnMatrices
