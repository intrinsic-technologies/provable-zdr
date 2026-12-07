import ProvableZdr.Llama2c.ChatLoop.ComputeGeometry
import ProvableZdr.Llama2c.Parts.Forward

namespace ProvableZdr.Llama2c.Parts.Forward.LayerNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward
open Compute.Forward.Projection (Outside)

set_option maxRecDepth 24000

open Llama2c.ChatLoop
open Llama2c.ChatLoop.HqFault
/-- Decide fixed byte intervals, including finite lists of stack slots. -/
scoped macro "slot_bound" : tactic =>
  `(tactic| first
    | decide
    | (dsimp only <;> decide)
    | (intro a b h
       simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
       omega))

def heapFields : List ProvableZdr.Llama2c.RunState.Field :=
  [.x, .xb, .xb2, .hb, .hb2, .xq, .xs, .q, .k, .v, .att, .keyCache, .valueCache]

/-- `w` lies inside one of the RunState heap allocations used by attention. -/
def HeapWrite (sptr : ProvableZdr.Llama2c.RunState.Pointers) (w : Range) : Prop :=
  ∃ f ∈ heapFields, Within w (sptr f, f.bytes)

/-- `w` lies inside `forward`'s active stack band `[sp - 128, sp + 368)` (below `mainBase`)
    or inside one of the RunState heap buffers used by attention. -/
def LayerWrite (top : BitVec 64) (sptr : ProvableZdr.Llama2c.RunState.Pointers) (w : Range) : Prop :=
  ((ChatZoneGeom.sp top).toNat - 128 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (ChatZoneGeom.sp top).toNat + 368) ∨
  HeapWrite sptr w

theorem heapField_ne_zero {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {f : ProvableZdr.Llama2c.RunState.Field} (hf : f ∈ heapFields) : sptr f ≠ 0 := by
  simp only [heapFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g.checked_ne_zero .x rfl
  · exact g.checked_ne_zero .xb rfl
  · exact g.checked_ne_zero .xb2 rfl
  · exact g.checked_ne_zero .hb rfl
  · exact g.checked_ne_zero .hb2 rfl
  · exact hXq
  · exact hXs
  · exact g.checked_ne_zero .q rfl
  · exact g.checked_ne_zero .k rfl
  · exact g.checked_ne_zero .v rfl
  · exact g.checked_ne_zero .att rfl
  · exact g.checked_ne_zero .keyCache rfl
  · exact g.checked_ne_zero .valueCache rfl

theorem heapWrite_facts {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {w : Range} (hw : HeapWrite sptr w) :
    w.1.toNat + w.2 ≤ Memory.userLimit ∧
    NumDisjoint (windowRange top 32712 56) w ∧
    NumDisjoint (0x413000, 0x2de8) w ∧
    NumDisjoint (0x417324, 4) w ∧
    (∀ wf : Weight, NumDisjoint (wptr (.descriptor wf), 16 * wf.layers) w) ∧
    NumDisjoint (file, Spec.Llama2c.ckptLen) w := by
  obtain ⟨f, hf, hSub⟩ := hw
  have hne := heapField_ne_zero g hXq hXs hf
  have hLim := (g.sRW f hne).2.2
  refine ⟨by simp only [Within] at hSub; omega,
    (numDisjoint_within_left_cg hSub (g.sDisjWin f hne)).symm,
    (numDisjoint_within_left_cg hSub (g.sDisjRo f hne)).symm,
    (numDisjoint_within_left_cg hSub (g.sDisjGs f hne)).symm,
    fun wf => (numDisjoint_within_left_cg hSub (g.sDisjW f (.descriptor wf) hne)).symm,
    (numDisjoint_within_left_cg hSub (g.sDisjFile f hne)).symm⟩

theorem layerWrite_facts {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {w : Range} (hw : LayerWrite top sptr w) :
    w.1.toNat + w.2 ≤ Memory.userLimit ∧
    NumDisjoint (ChatZoneGeom.tr top, 264) w ∧
    NumDisjoint (0x413000, 0x2de8) w ∧
    NumDisjoint (0x417324, 4) w ∧
    (∀ wf : Weight, NumDisjoint (wptr (.descriptor wf), 16 * wf.layers) w) ∧
    NumDisjoint (file, Spec.Llama2c.ckptLen) w := by
  rcases hw with ⟨hLo, hHi⟩ | hHeap
  · have hS := g.sp_toNat; have hT := g.top_low; have hHiT := g.top_high; have hM := g.tr_toNat
    have hWin : Within w (windowRange top 32712 56) := g.window_sub_range (by omega) (by omega)
    refine ⟨g.window_userLimit hWin,
      Or.inr (by change w.1.toNat + w.2 ≤ (ChatZoneGeom.tr top).toNat; omega),
      numDisjoint_within_right_cg hWin g.window_disj_rodata,
      numDisjoint_within_right_cg hWin g.window_disj_gs,
      fun wf => numDisjoint_within_right_cg hWin (g.wDisjWin (.descriptor wf)),
      numDisjoint_within_right_cg hWin g.fileDisjWin⟩
  · obtain ⟨h1, hWin, hRo, hGs, hWf, hFile⟩ := heapWrite_facts g hXq hXs hHeap
    exact ⟨h1, numDisjoint_within_left_cg g.model_within_window hWin, hRo, hGs, hWf, hFile⟩

theorem outside_model_of_layer {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {W : List Range} (hW : ∀ w ∈ W, LayerWrite top sptr w) :
    Outside (ChatZoneGeom.tr top, 264) W := fun w hw =>
  let f := layerWrite_facts g hXq hXs (hW w hw); ⟨f.1, f.2.1⟩

theorem outside_rodata_of_layer {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {W : List Range} (hW : ∀ w ∈ W, LayerWrite top sptr w) :
    Outside (0x413000, 0x2de8) W := fun w hw =>
  let f := layerWrite_facts g hXq hXs (hW w hw); ⟨f.1, f.2.2.1⟩

theorem outside_rom8192_of_layer {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {W : List Range} (hW : ∀ w ∈ W, LayerWrite top sptr w) :
    Outside (0x413000, 8192) W :=
  outside_within_left_cg (by unfold Within; decide) (outside_rodata_of_layer g hXq hXs hW)

theorem outside_gs_of_layer {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {W : List Range} (hW : ∀ w ∈ W, LayerWrite top sptr w) :
    Outside (0x417324, 4) W := fun w hw =>
  let f := layerWrite_facts g hXq hXs (hW w hw); ⟨f.1, f.2.2.2.1⟩

theorem outside_weightDesc_of_layer {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    (wf : Weight) {W : List Range} (hW : ∀ w ∈ W, LayerWrite top sptr w) :
    Outside (wptr (.descriptor wf), 16 * wf.layers) W := fun w hw =>
  let f := layerWrite_facts g hXq hXs (hW w hw); ⟨f.1, f.2.2.2.2.1 wf⟩

theorem descWithin {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (wf : Weight) {i : Nat} (hi : i < wf.layers) :
    Within (wptr (.descriptor wf) + BitVec.ofNat 64 (16*i),16) (wptr (.descriptor wf), 16*wf.layers) := by
  have limit := (g.wRW (.descriptor wf)).2.2
  change (wptr (.descriptor wf)).toNat + 16*wf.layers ≤ Memory.userLimit at limit
  have addr := toNat_add_ofNat limit (by omega : 16*i < 16*wf.layers)
  unfold Within
  dsimp only
  rw [addr]
  omega

theorem outside_weightDesc16_of_layer {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    (wf : Weight) {i : Nat} (hi : i < wf.layers) {W : List Range} (hW : ∀ w ∈ W, LayerWrite top sptr w) :
    Outside (wptr (.descriptor wf) + BitVec.ofNat 64 (16*i),16) W :=
  outside_within_left_cg (descWithin g wf hi) (outside_weightDesc_of_layer g hXq hXs wf hW)

theorem outside_modelSub_of_layer {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {off len : Nat} (hFit : off + len ≤ 264) {W : List Range}
    (hW : ∀ w ∈ W, LayerWrite top sptr w) :
    Outside (ChatZoneGeom.tr top + BitVec.ofNat 64 off, len) W := by
  have hA : (ChatZoneGeom.tr top + BitVec.ofNat 64 off).toNat = (ChatZoneGeom.tr top).toNat + off := by
    by_cases hlt : off < 264
    · exact toNat_add_ofNat g.model_read.1 hlt
    · have : off = 264 := by omega
      subst this; have := g.model_read.1
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      exact Nat.mod_eq_of_lt (by unfold Memory.userLimit at *; omega)
  exact outside_within_left_cg (by unfold Within; dsimp only; rw [hA]; omega) (outside_model_of_layer g hXq hXs hW)

theorem outside_stackSlot_of_split {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {off len : Nat} (hoff : off ≤ 3720) (hlen : off + len ≤ 3720 + 56)
    {W : List Range}
    (hW : ∀ w ∈ W,
      ((w.1.toNat + w.2 ≤ (ChatZoneGeom.sp top).toNat + off ∨
        (ChatZoneGeom.sp top).toNat + off + len ≤ w.1.toNat) ∧
       w.1.toNat + w.2 ≤ Memory.userLimit) ∨
      HeapWrite sptr w) :
    Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len) W := by
  have hWin := g.stackAdd_within_window hoff hlen
  have hAdd := g.sp_add_toNat hoff
  intro w hw
  rcases hW w hw with ⟨hDisj, hLim⟩ | hHeap
  · exact ⟨hLim, by unfold NumDisjoint; rw [hAdd]; omega⟩
  · obtain ⟨hLim, hDisjWin, _⟩ := heapWrite_facts g hXq hXs hHeap
    exact ⟨hLim, numDisjoint_within_left_cg hWin hDisjWin⟩

/-! ### Stack-interval membership helpers -/

theorem stackBand_of_sub {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) {d n : Nat} (hd : d ≤ 128) (hn : n ≤ d + 368) :
    (ChatZoneGeom.sp top).toNat - 128 ≤ (ChatZoneGeom.sp top - BitVec.ofNat 64 d).toNat ∧
    (ChatZoneGeom.sp top - BitVec.ofNat 64 d).toNat + n ≤ (ChatZoneGeom.sp top).toNat + 368 := by
  have hSub := g.sp_sub_toNat (d := d) (by omega)
  have hS := g.sp_toNat; have hT := g.top_low
  omega

theorem stackBand_of_add {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) {off n : Nat} (hoff : off ≤ 368) (hn : off + n ≤ 368) :
    (ChatZoneGeom.sp top).toNat - 128 ≤ (ChatZoneGeom.sp top + BitVec.ofNat 64 off).toNat ∧
    (ChatZoneGeom.sp top + BitVec.ofNat 64 off).toNat + n ≤ (ChatZoneGeom.sp top).toNat + 368 := by
  have hAdd := g.sp_add_toNat (off := off) (by omega)
  have hS := g.sp_toNat; have hT := g.top_low
  omega

theorem isHeap_of_field {sptr : ProvableZdr.Llama2c.RunState.Pointers} (f : ProvableZdr.Llama2c.RunState.Field)
    (hf : f ∈ heapFields) : HeapWrite sptr (sptr f, f.bytes) :=
  ⟨f, hf, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

theorem isHeap_of_sub {sptr : ProvableZdr.Llama2c.RunState.Pointers} (f : ProvableZdr.Llama2c.RunState.Field)
    (hf : f ∈ heapFields) {w : Range} (hw : Within w (sptr f, f.bytes)) :
    HeapWrite sptr w :=
  ⟨f, hf, hw⟩

theorem within_offset_field {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (f : ProvableZdr.Llama2c.RunState.Field) (hne : sptr f ≠ 0)
    {off len : Nat} (hFit : off + len ≤ f.bytes) :
    Within (sptr f + BitVec.ofNat 64 off, len) (sptr f, f.bytes) := by
  have hLim := (g.sRW f hne).2.2
  have hA : (sptr f + BitVec.ofNat 64 off).toNat = (sptr f).toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by unfold Memory.userLimit at *; omega),
      Nat.mod_eq_of_lt (by unfold Memory.userLimit at *; omega)]
  unfold Within; dsimp only; rw [hA]; omega

theorem stackRange_disj {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) {a b off len : Nat}
    (ha : a ≤ 368) (hab : a + b ≤ 368) (hDisj : a + b ≤ off ∨ off + len ≤ a) :
    ((ChatZoneGeom.sp top + BitVec.ofNat 64 a).toNat + b ≤ (ChatZoneGeom.sp top).toNat + off ∨
     (ChatZoneGeom.sp top).toNat + off + len ≤ (ChatZoneGeom.sp top + BitVec.ofNat 64 a).toNat) ∧
    (ChatZoneGeom.sp top + BitVec.ofNat 64 a).toNat + b ≤ Memory.userLimit := by
  have hAdd := g.sp_add_toNat (off := a) (by omega)
  have hWin := g.stackAdd_within_window (off := a) (n := b) (by omega) (by omega)
  exact ⟨by omega, g.window_userLimit hWin⟩

theorem stackSubRange_disj {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) {d n off len : Nat}
    (hd : d ≤ 128) (hn : n ≤ d) :
    ((ChatZoneGeom.sp top - BitVec.ofNat 64 d).toNat + n ≤ (ChatZoneGeom.sp top).toNat + off ∨
     (ChatZoneGeom.sp top).toNat + off + len ≤ (ChatZoneGeom.sp top - BitVec.ofNat 64 d).toNat) ∧
    (ChatZoneGeom.sp top - BitVec.ofNat 64 d).toNat + n ≤ Memory.userLimit := by
  have hSub := g.sp_sub_toNat (d := d) (by omega)
  have hWin := g.stackSub_within_window (d := d) (n := n) (by omega) (by omega)
  have hS := g.sp_toNat; have hT := g.top_low
  exact ⟨Or.inl (by omega), g.window_userLimit hWin⟩

/-- Classify every element of `AttentionNorm.normWrites v`: either a stack slot in
    `[sp - 8, sp + 68)` (`sp-8,8`, `sp+8,8`, `sp+16,8`, `sp+24,4`, `sp+32,4`, `sp+64,4`)
    or `(sptr .xb, 16384)`. -/
theorem mem_normWrites {v : Regs} {top : BitVec 64} {sptr : ProvableZdr.Llama2c.RunState.Pointers}
    (hSp : word v 4 = ChatZoneGeom.sp top) (hOut : word v 3 = sptr .xb) {w : Range}
    (hw : w ∈ AttentionNorm.normWrites v) :
    (w = (ChatZoneGeom.sp top + 32, 4) ∨ w = (ChatZoneGeom.sp top + 24, 4) ∨
     w = (ChatZoneGeom.sp top + 16, 8) ∨ w = (ChatZoneGeom.sp top + 8, 8) ∨
     w = (ChatZoneGeom.sp top + 64, 4) ∨ w = (ChatZoneGeom.sp top - 8, 8)) ∨
    HeapWrite sptr w := by
  simp only [AttentionNorm.normWrites, AttentionNorm.writes, AttentionNorm.savedSlots, hSp, hOut,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((rfl | rfl | rfl | rfl | rfl) | rfl) | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact Or.inr (isHeap_of_field .xb (by decide))

theorem mem_prepSlots {v : Regs} {pos : Nat} {top : BitVec 64}
    (hSp : word v 4 = ChatZoneGeom.sp top) {w : Range}
    (hw : w ∈ (AttentionNorm.prepSlots v pos).map (Slot.range (word v 4))) :
    w = (ChatZoneGeom.sp top + 16, 8) ∨ w = (ChatZoneGeom.sp top + 144, 8) ∨
    w = (ChatZoneGeom.sp top + 200, 8) ∨ w = (ChatZoneGeom.sp top + 184, 8) ∨
    w = (ChatZoneGeom.sp top + 256, 8) ∨ w = (ChatZoneGeom.sp top + 160, 8) ∨
    w = (ChatZoneGeom.sp top + 192, 4) ∨ w = (ChatZoneGeom.sp top + 196, 4) := by
  simp only [AttentionNorm.prepSlots, hSp, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain ⟨sl, hsl, rfl⟩ := hw
  rcases hsl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Slot.range]

theorem mem_quantLayoutWrites {top : BitVec 64} {sptr : ProvableZdr.Llama2c.RunState.Pointers}
    {sp_ inp desc : BitVec 64} (hSp : sp_ = ChatZoneGeom.sp top) {w : Range}
    (hw : w ∈ (Quantization.Layout.mk sp_ inp desc (sptr .xq) (sptr .xs) 4096).writes) :
    w = (ChatZoneGeom.sp top - 92, 84) ∨ HeapWrite sptr w := by
  simp only [Quantization.Layout.writes, Quantization.Layout.bottom, hSp,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · left; congr 1; bv_omega
  · exact Or.inr (isHeap_of_field .xq (by decide))
  · exact Or.inr (isHeap_of_sub .xs (by decide) ⟨Nat.le_refl _, Nat.add_le_add_left (by decide : 256 ≤ 16384) _⟩)

theorem mem_matrixWrites {f : Weight} {layer : Nat} {file q sc iD wD sp_ : BitVec 64}
    {outF : ProvableZdr.Llama2c.RunState.Field} {top : BitVec 64} {sptr : ProvableZdr.Llama2c.RunState.Pointers}
    (hSp : sp_ = ChatZoneGeom.sp top) (hOutF : outF ∈ heapFields)
    (hRows : 4 * f.rows = outF.bytes) {w : Range}
    (hw : w ∈ (Projection.Matrix.mk f layer file q sc iD wD (sptr outF) sp_).writes) :
    (w = (ChatZoneGeom.sp top - 8, 8) ∨ w = (ChatZoneGeom.sp top - 128, 120)) ∨
    HeapWrite sptr w := by
  simp only [Projection.Matrix.writes, Projection.Matrix.bottom, hSp,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (by congr 1; bv_omega))
  · exact Or.inr (by rw [hRows]; exact isHeap_of_field outF hOutF)

theorem mem_rotationFootprint {top : BitVec 64} {sptr : ProvableZdr.Llama2c.RunState.Pointers}
    {b : Rope.Rotation.Buffers} (hSp : b.sp = ChatZoneGeom.sp top)
    (hQ : b.q = sptr .q) (hK : b.k = sptr .k) {w : Range}
    (hw : w ∈ Rope.Rotation.footprint b) :
    (w = (ChatZoneGeom.sp top - 104, 104) ∨ w = (ChatZoneGeom.sp top + 296, 8)) ∨
    HeapWrite sptr w := by
  simp only [Rope.Rotation.footprint, Rope.Rotation.writes, hSp, hQ, hK,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | rfl) | (rfl | rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr (isHeap_of_field .q (by decide))
  · exact Or.inr (isHeap_of_field .k (by decide))

theorem mem_cacheInstalledWrites {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) {v : Regs} {pos layer : Nat} (hl : layer < 32)
    (hSp : word v 4 = ChatZoneGeom.sp top) (hMod : Cache.model v m = ChatZoneGeom.tr top)
    (hPos : pos < 512) {w : Range}
    (hw : w ∈ Cache.installedWrites v m layer pos) :
    (w = (ChatZoneGeom.sp top + 8, 4) ∨ w = (ChatZoneGeom.sp top + 128, 8) ∨
     w = (ChatZoneGeom.sp top - 8, 8) ∨ w = (ChatZoneGeom.sp top + 72, 4) ∨
     w = (ChatZoneGeom.sp top + 44, 4) ∨ w = (ChatZoneGeom.sp top + 276, 4) ∨
     w = (ChatZoneGeom.sp top + 264, 8)) ∨
    HeapWrite sptr w := by
  have hKcNe := g.checked_ne_zero .keyCache rfl
  have hVcNe := g.checked_ne_zero .valueCache rfl
  have hKeyEq : Cache.keyAt v m layer pos = sptr .keyCache + BitVec.ofNat 64 (layer * 67108864 + pos * 16384) := by
    unfold Cache.keyAt Cache.byteIndex; rw [hMod, g.load_keyCache, BitVec.add_comm]
  have hValEq : Cache.valueAt v m layer pos = sptr .valueCache + BitVec.ofNat 64 (layer * 67108864 + pos * 16384) := by
    unfold Cache.valueAt Cache.byteIndex; rw [hMod, g.load_valueCache]
  simp only [Cache.installedWrites, Cache.beforeHeads, Cache.rowWrites,
    Cache.firstWrites, Cache.lastWrites, Cache.headWrites, hSp, hKeyEq, hValEq,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | ((rfl | rfl | rfl) | (rfl | rfl))) | (rfl | rfl | rfl | rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (isHeap_of_sub .keyCache (by decide)
      (within_offset_field g .keyCache hKcNe (by change layer * 67108864 + pos * 16384 + 16384 ≤ 2147483648; omega)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (isHeap_of_sub .valueCache (by decide)
      (within_offset_field g .valueCache hVcNe (by change layer * 67108864 + pos * 16384 + 16384 ≤ 2147483648; omega)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

open Spec
open Parts.Forward (PositionVisit)
variable {l : Launch} (v : PositionVisit l)
noncomputable abbrev top := mainBase v.entry + 968
noncomputable abbrev statePtr (f : ProvableZdr.Llama2c.RunState.Field) :=
  memLoad v.store ((mainBase v.entry + 80 + 136) + BitVec.ofNat 64 f.offset) 64
noncomputable abbrev weightPtr (a : ProvableZdr.Llama2c.MapWeights.Allocation) :=
  let off := match a with
    | .embedding => 8
    | .descriptor f => ProvableZdr.Llama2c.MapWeights.member f
  memLoad v.store ((mainBase v.entry + 80 + 32) + BitVec.ofNat 64 off) 64

theorem geom {m} (g : v.geometryAt m) :
    ChatZoneGeom m (top v) v.buffers.file (weightPtr v) (statePtr v) := by
  rcases g with ⟨a,b,c,d,e,f,g,h,i,j,k,n,o,p,q,r,s,t,u,x,y,z,A,B,C⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,n,o,p,q,r,s,t,u,x,y,z,A,B,C⟩

theorem callSp : Entry.sp v.activation.call = ChatZoneGeom.sp (top v) :=
  ChatZoneGeom.sp_eq_entrySp v.selected.stack

theorem callModel : Entry.model v.activation.call = ChatZoneGeom.tr (top v) := by
  rw [ChatZoneGeom.tr_eq_mainBase]
  change memLoad v.store (word v.regs 4 + 24) 64 = _
  rw [v.selected.stack]
  exact v.memory.transformer.trans (chatTrObj_of_cut v.cut)

end ProvableZdr.Llama2c.Parts.Forward.LayerNorm
