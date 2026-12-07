import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry
namespace ProvableZdr.Llama2c.Parts.Forward.LayerNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward
open Compute.Forward.Projection (Outside)

set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

open Llama2c.ChatLoop
open Llama2c.ChatLoop.HqFault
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

theorem projection {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {c : Call} {v : Regs} {pos layer : Nat} {W : List Range} (hl : layer < 32)
    (hStart : Run.Shape c pos layer v m W)
    (hSpEq : Entry.sp c = ChatZoneGeom.sp top)
    (hModEq : Entry.model c = ChatZoneGeom.tr top)
    (hI : memLoad m (Entry.sp c+44) 32 = BitVec.ofNat 32 layer)
    (hDf : c.args[22].get 1 = 0)
    (hOutEq : word v 3 = sptr .xb)
    (hPosLt : pos < 512) :
    AttentionNorm.HeadLayout v m layer pos file (sptr .xq) (sptr .xs) := by
  let qv := AttentionNorm.queryArgs v m
  let cv := QKV.cacheArgs qv m
  have hSpV : word v 4 = ChatZoneGeom.sp top := hStart.regs.sp.trans hSpEq
  have hSpQ : word qv 4 = ChatZoneGeom.sp top := by simpa [qv, AttentionNorm.queryArgs, word] using hSpV
  have hSpC : word cv 4 = ChatZoneGeom.sp top := (QKV.cacheSP qv m).trans hSpQ

  have hModQ : QKV.model qv m = ChatZoneGeom.tr top := by
    unfold QKV.model; rw [hSpQ, ← hSpEq]; exact (hStart.memory.slots ⟨56,64,Entry.model c⟩ (by simp [Run.permanent])).trans hModEq
  have hModC : Cache.model cv m = ChatZoneGeom.tr top := (QKV.cacheModel qv m).trans hModQ
  have hPtr112 : memLoad m (ChatZoneGeom.sp top + 112) 64 = ChatZoneGeom.tr top + 176 := by
    rw [← hSpEq]; exact hStart.memory.ptr.trans (congrArg (· + 176) hModEq)
  have hQ5 : word qv 5 = ChatZoneGeom.tr top + 176 := by
    have ptr : word qv 5 = memLoad m (word v 4+112) 64 := by
      simp [qv, word, AttentionNorm.queryArgs] <;> rfl
    rw [ptr, hSpV, hPtr112]
  have hQ12 : word qv 12 = 4096 := by simp [qv, AttentionNorm.queryArgs, word]
  have hC3 : word cv 3 = 128 := by simp [cv, QKV.cacheArgs, word]
  have hC5 : word cv 5 = sptr .k := by
    rw [QKV.cacheKey, hModQ]; exact g.load_k
  have hC12 : word cv 12 = 4096 := by simpa [cv, QKV.cacheArgs, word] using hQ12
  have hDfV : v[22].get 1 = 0 := by rw [hStart.regs.df]; exact hDf
  have hDfC : cv[22].get 1 = 0 := by simpa [cv, qv, QKV.cacheArgs, AttentionNorm.queryArgs] using hDfV
  have hQNe := g.checked_ne_zero .q rfl
  have hKNe := g.checked_ne_zero .k rfl
  have hVNe := g.checked_ne_zero .v rfl
  have hKcNe := g.checked_ne_zero .keyCache rfl
  have hVcNe := g.checked_ne_zero .valueCache rfl
  have hMatEq (st : QKV.Site) :
      QKV.matrix st qv m layer file (sptr .xq) (sptr .xs) =
      ⟨st.kind, layer, file, sptr .xq, sptr .xs, ChatZoneGeom.tr top + 176,
       wptr (.descriptor st.kind) + BitVec.ofNat 64 (16*layer),
       sptr (match st with | .query => .q | .key => .k | .value => .v),
       ChatZoneGeom.sp top⟩ := by
    unfold QKV.matrix QKV.delta; rw [hQ5, hModQ, hSpQ]
    cases st with
    | query => simp [QKV.Site.kind, QKV.Site.weight, QKV.Site.out]; exact ⟨g.load_wQuery, g.load_q⟩
    | key => simp [QKV.Site.kind, QKV.Site.weight, QKV.Site.out]; exact ⟨g.load_wKey, g.load_k⟩
    | value => simp [QKV.Site.kind, QKV.Site.weight, QKV.Site.out]; exact ⟨g.load_wValue, g.load_v⟩
  have hRotBuf : QKV.buffers qv m = ⟨ChatZoneGeom.sp top, sptr .q, sptr .k⟩ := by
    unfold QKV.buffers; rw [hSpQ, hModQ, g.load_q, g.load_k]
  -- Classify QKV.writes, QKV.rotatedWrites, AttentionNorm.beforeWrites, AttentionNorm.toHeadWrites
  have hQkvW : ∀ w ∈ QKV.writes qv m layer file (sptr .xq) (sptr .xs),
      (w = (ChatZoneGeom.sp top + 112, 8) ∨ w = (ChatZoneGeom.sp top + 208, 8) ∨
       w = (ChatZoneGeom.sp top - 8, 8) ∨ w = (ChatZoneGeom.sp top - 128, 120)) ∨
      HeapWrite sptr w := by
    intro w hw
    simp only [QKV.writes, QKV.throughKey, QKV.queryWrites, QKV.Site.saves, hSpQ,
      hMatEq .query, hMatEq .key, hMatEq .value, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (((rfl | rfl) | hM1) | hM2) | hM3
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · rcases mem_matrixWrites rfl (by slot_bound) rfl hM1 with (rfl|rfl) | hH
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr hH
    · rcases mem_matrixWrites rfl (by slot_bound) rfl hM2 with (rfl|rfl) | hH
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr hH
    · rcases mem_matrixWrites rfl (by slot_bound) rfl hM3 with (rfl|rfl) | hH
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr hH
  have hQkvWrites : ∀ w ∈ QKV.writes qv m layer file (sptr .xq) (sptr .xs), LayerWrite top sptr w := by
    intro w hw; rcases hQkvW w hw with (rfl|rfl|rfl|rfl) | hH
    · exact Or.inl (stackBand_of_add g (off := 112) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add g (off := 208) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub g (d := 128) (n := 120) (by slot_bound) (by slot_bound))
    · exact Or.inr hH
  have hQueryWWrites : ∀ w ∈ QKV.queryWrites qv m layer file (sptr .xq) (sptr .xs), LayerWrite top sptr w :=
    fun w hw => hQkvWrites w (by simp [QKV.writes, QKV.throughKey, hw])
  have hThroughKeyWrites : ∀ w ∈ QKV.throughKey qv m layer file (sptr .xq) (sptr .xs), LayerWrite top sptr w :=
    fun w hw => hQkvWrites w (by simp [QKV.writes, hw])
  have hRotExW : ∀ w ∈ Rope.Rotation.exactWrites (QKV.buffers qv m),
      (w = (ChatZoneGeom.sp top + 64, 8) ∨ w = (ChatZoneGeom.sp top + 32, 4) ∨
       w = (ChatZoneGeom.sp top + 8, 4) ∨ w = (ChatZoneGeom.sp top + 24, 4) ∨
       w = (ChatZoneGeom.sp top - 104, 104) ∨ w = (ChatZoneGeom.sp top + 296, 8)) ∨
      HeapWrite sptr w := by
    intro w hw
    simp only [Rope.Rotation.exactWrites, Rope.Setup.stores, hRotBuf,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | hF
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rcases mem_rotationFootprint (b := ⟨ChatZoneGeom.sp top, sptr .q, sptr .k⟩) rfl rfl rfl hF with (h|h) | hH
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr hH
  have hRotWrites : ∀ w ∈ QKV.rotatedWrites qv m layer file (sptr .xq) (sptr .xs), LayerWrite top sptr w := by
    intro w hw
    simp only [QKV.rotatedWrites, List.mem_append] at hw
    rcases hw with h1 | h2
    · exact hQkvWrites w h1
    · rcases hRotExW w h2 with (rfl|rfl|rfl|rfl|rfl|rfl) | hH
      · exact Or.inl (stackBand_of_add g (off := 64) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_add g (off := 32) (n := 4) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_add g (off := 8) (n := 4) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_add g (off := 24) (n := 4) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_sub g (d := 104) (n := 104) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_add g (off := 296) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
  have hQlayV : AttentionNorm.quantLayout v m (sptr .xq) (sptr .xs) =
      ⟨ChatZoneGeom.sp top, sptr .xb, ChatZoneGeom.tr top + 176, sptr .xq, sptr .xs, 4096⟩ := by
    unfold AttentionNorm.quantLayout; rw [hSpV, hOutEq, hPtr112]
  have hBeforeWrites : ∀ w ∈ AttentionNorm.beforeWrites v m pos (sptr .xq) (sptr .xs),
      LayerWrite top sptr w := by
    intro w hw
    simp only [AttentionNorm.beforeWrites, AttentionNorm.preparedWrites, AttentionNorm.setupWrites,
      hSpV, hQlayV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hN | hP) | ((rfl | rfl) | hQL)
    · rcases mem_normWrites hSpV hOutEq hN with (rfl|rfl|rfl|rfl|rfl|rfl) | hH
      · exact Or.inl (stackBand_of_add g (off := 32) (n := 4) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_add g (off := 24) (n := 4) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_add g (off := 16) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_add g (off := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_add g (off := 64) (n := 4) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackBand_of_sub g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · rcases mem_prepSlots hSpV (by simpa only [hSpV] using hP) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact Or.inl (stackBand_of_add g (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add g (off := 8) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · rcases mem_quantLayoutWrites rfl hQL with rfl | hH
      · exact Or.inl (stackBand_of_sub g (d := 92) (n := 84) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
  have hCacheWrites : ∀ w ∈ Cache.installedWrites cv m layer pos, LayerWrite top sptr w := by
    intro w hw
    rcases mem_cacheInstalledWrites g hl hSpC hModC hPosLt hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl) | hH
    · exact Or.inl (stackBand_of_add g (off := 8) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add g (off := 128) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_sub g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add g (off := 72) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add g (off := 44) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add g (off := 276) (n := 4) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackBand_of_add g (off := 264) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inr hH
  have hQkvSlotDisj (off len : Nat) (hoff : off ≤ 368) (hlen : off + len ≤ 368)
      (h112 : 112 + 8 ≤ off ∨ off + len ≤ 112) (h208 : 208 + 8 ≤ off ∨ off + len ≤ 208) :
      Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len)
        (QKV.writes qv m layer file (sptr .xq) (sptr .xs)) := by
    apply outside_stackSlot_of_split g hXq hXs (by omega) (by omega)
    intro w hw; rcases hQkvW w hw with (rfl|rfl|rfl|rfl) | hH
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) h112)
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) h208)
    · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackSubRange_disj g (d := 128) (n := 120) (by slot_bound) (by slot_bound))
    · exact Or.inr hH
  -- 1. QKV.Before
  have hSavesWrites : ∀ w ∈ QKV.Site.query.saves (word qv 4), LayerWrite top sptr w := by
    intro w hw
    simp only [QKV.Site.saves, hSpQ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact Or.inl (stackBand_of_add g (by slot_bound) (by slot_bound))
  have hKVOnly (off len : Nat) (hoff : off ≤ 368) (hlen : off + len ≤ 368) :
      Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len)
        ((QKV.matrix .key qv m layer file (sptr .xq) (sptr .xs)).writes ++
         (QKV.matrix .value qv m layer file (sptr .xq) (sptr .xs)).writes) := by
    apply outside_stackSlot_of_split g hXq hXs (by omega) (by omega)
    intro w hw
    rw [hMatEq .key, hMatEq .value] at hw
    rcases List.mem_append.mp hw with h1 | h2
    · rcases mem_matrixWrites rfl (by slot_bound) rfl h1 with (rfl|rfl) | hH
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj g (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · rcases mem_matrixWrites rfl (by slot_bound) rfl h2 with (rfl|rfl) | hH
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj g (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
  have hQueryIn : QKV.QueryInput qv m layer file (sptr .xq) (sptr .xs) := by
    refine ⟨hSpQ ▸ g.stack_region (n := 216) (by slot_bound),
      hModQ ▸ g.model_read.sub (Nat.le_refl _) (by omega),
      by rw [hSpQ, ← hSpEq]; exact hStart.memory.counter, hQ12,
      by rw [hSpQ, ← hSpEq]; exact hStart.memory.slots ⟨136,32,4096⟩ (by simp [Run.permanent]),
      by rw [hMatEq .query]; exact projectionMemoryPre g .query .q rfl rfl hQNe hXq hXs hl,
      by rw [hModQ]; simpa using outside_modelSub_of_layer g hXq hXs (off := 0) (len := 232) (by slot_bound)
           (fun w hw => hSavesWrites w (by simp [QKV.Site.saves, List.mem_singleton.mp hw])),
      by rw [hQ5]; exact outside_modelSub_of_layer g hXq hXs (off := 176) (len := 16) (by slot_bound) hSavesWrites,
      by rw [hMatEq .query]; exact outside_weightDesc16_of_layer g hXq hXs .query hl hSavesWrites,
      by rw [matmulGS_eq_cg]; exact outside_gs_of_layer g hXq hXs hSavesWrites,
      ?_, ?_⟩
    · rw [hSpQ, hMatEq .query]; apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
      intro w hw; rcases mem_matrixWrites rfl (by slot_bound) rfl hw with (rfl|rfl) | hH
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj g (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · rw [hSpQ, hMatEq .query]; apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
      intro w hw; rcases mem_matrixWrites rfl (by slot_bound) rfl hw with (rfl|rfl) | hH
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj g (d := 128) (n := 120) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
  have hRotEntry : Rope.Rotation.Entry m (QKV.buffers qv m) pos := by
    rw [hRotBuf]
    have hSpNat := g.sp_toNat; have hT := g.top_low
    refine ⟨g.injective, powfCoefficients_of_rodata g.rodata,
      ⟨by change 104 ≤ (ChatZoneGeom.sp top).toNat; omega, g.stackSub_read (d := 104) (n := 104) (by slot_bound) (by slot_bound),
       g.stackSub_write (d := 104) (n := 104) (by slot_bound) (by slot_bound),
       (g.stack_region (n := 304) (by slot_bound)).read,
       g.stackAdd_write (off := 296) (n := 8) (by slot_bound) (by slot_bound)⟩,
      (g.stack_region (n := 72) (by slot_bound)).write,
      by unfold Rope.Setup.slot; rw [← hSpEq]; exact hStart.memory.slots ⟨76,32,BitVec.ofNat 32 pos⟩ (by simp [Run.permanent]),
      by rw [← hSpEq]; exact hStart.memory.slots ⟨136,32,4096⟩ (by simp [Run.permanent]),
      (g.sRW .q hQNe).1, (g.sRW .q hQNe).2.1,
      (g.sRW .k hKNe).1, (g.sRW .k hKNe).2.1, ?_, ?_⟩
    · intro w hw
      have hWrites : LayerWrite top sptr w := by
        simp only [Rope.Rotation.phaseWrites, Rope.Setup.footprint, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | hF
        · exact Or.inl (by simpa using stackBand_of_add g (off := 0) (n := 72) (by decide) (by decide))
        · rcases mem_rotationFootprint (b := ⟨ChatZoneGeom.sp top, sptr .q, sptr .k⟩) rfl rfl rfl hF with (rfl|rfl) | hH
          · exact Or.inl (stackBand_of_sub g (d := 104) (n := 104) (by slot_bound) (by slot_bound))
          · exact Or.inl (stackBand_of_add g (off := 296) (n := 8) (by slot_bound) (by slot_bound))
          · exact Or.inr hH
      exact (outside_rom8192_of_layer g hXq hXs (fun z hz => by rcases List.mem_singleton.mp hz with rfl; exact hWrites)
        w (List.mem_singleton_self _)).2
    · intro w hw
      rcases mem_rotationFootprint (b := ⟨ChatZoneGeom.sp top, sptr .q, sptr .k⟩) rfl rfl rfl hw with (rfl|rfl) | hH
      · have hS104 : (ChatZoneGeom.sp top - 104).toNat = (ChatZoneGeom.sp top).toNat - 104 := g.sp_sub_toNat (by slot_bound)
        exact Or.inr (by change (ChatZoneGeom.sp top - 104).toNat + 104 ≤ (ChatZoneGeom.sp top).toNat; omega)
      · have hA296 : (ChatZoneGeom.sp top + 296).toNat = (ChatZoneGeom.sp top).toNat + 296 := g.sp_add_toNat (by slot_bound)
        exact Or.inl (by change (ChatZoneGeom.sp top).toNat + 140 ≤ (ChatZoneGeom.sp top + 296).toNat; omega)
      · obtain ⟨_, hDisjWin, _⟩ := heapWrite_facts g hXq hXs hH
        exact numDisjoint_within_left_cg (by simpa using g.stackAdd_within_window (off := 0) (n := 140) (by slot_bound) (by slot_bound)) hDisjWin
  have hQkvBefore : QKV.Before qv m layer pos file (sptr .xq) (sptr .xs) := by
    refine ⟨hQueryIn,
      ⟨by rw [hMatEq .key]; exact projectionMemoryPre g .key .k rfl rfl hKNe hXq hXs hl,
       by rw [hModQ]; simpa using outside_modelSub_of_layer g hXq hXs (off := 0) (len := 232) (by slot_bound) hQueryWWrites,
       hSpQ ▸ (fun w hw => hQkvSlotDisj 136 4 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound) w
         (by simp [QKV.writes, QKV.throughKey, hw])),
       by rw [hQ5]; exact outside_modelSub_of_layer g hXq hXs (off := 176) (len := 16) (by slot_bound) hQueryWWrites,
       by rw [hMatEq .key]; exact outside_weightDesc16_of_layer g hXq hXs .key hl hQueryWWrites,
       by rw [matmulGS_eq_cg]; exact outside_gs_of_layer g hXq hXs hQueryWWrites⟩,
      ⟨by rw [hMatEq .value]; exact projectionMemoryPre g .value .v rfl rfl hVNe hXq hXs hl,
       by rw [hModQ]; simpa using outside_modelSub_of_layer g hXq hXs (off := 0) (len := 232) (by slot_bound) hThroughKeyWrites,
       hSpQ ▸ (fun w hw => hQkvSlotDisj 136 4 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound) w
         (by simp [QKV.writes, hw])),
       by rw [hQ5]; exact outside_modelSub_of_layer g hXq hXs (off := 176) (len := 16) (by slot_bound) hThroughKeyWrites,
       by rw [hMatEq .value]; exact outside_weightDesc16_of_layer g hXq hXs .value hl hThroughKeyWrites,
       by rw [matmulGS_eq_cg]; exact outside_gs_of_layer g hXq hXs hThroughKeyWrites⟩,
      hSpQ ▸ hKVOnly 112 8 (by slot_bound) (by slot_bound),
      hSpQ ▸ hKVOnly 208 8 (by slot_bound) (by slot_bound),
      hSpQ ▸ hQkvSlotDisj 8 4 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
      ⟨hRotEntry, hPosLt,
       hSpQ ▸ hQkvSlotDisj 76 4 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
       hSpQ ▸ hQkvSlotDisj 136 4 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
       outside_rom8192_of_layer g hXq hXs hQkvWrites,
       ?_, ?_⟩⟩
    · rw [hSpQ]; apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
      intro w hw; rcases hRotExW w hw with (rfl|rfl|rfl|rfl|rfl|rfl) | hH
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj g (d := 104) (n := 104) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · rw [hSpQ]; apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
      intro w hw; rcases hRotExW w hw with (rfl|rfl|rfl|rfl|rfl|rfl) | hH
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj g (d := 104) (n := 104) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
  -- 2. QKV.CacheInput
  have hKeyAtEq : Cache.keyAt cv m layer pos = sptr .keyCache + BitVec.ofNat 64 (layer * 67108864 + pos * 16384) := by
    unfold Cache.keyAt Cache.byteIndex; rw [hModC, g.load_keyCache, BitVec.add_comm]
  have hValAtEq : Cache.valueAt cv m layer pos = sptr .valueCache + BitVec.ofNat 64 (layer * 67108864 + pos * 16384) := by
    unfold Cache.valueAt Cache.byteIndex; rw [hModC, g.load_valueCache]
  have hSrcVEq : Cache.sourceV cv m = sptr .v := by
    unfold Cache.sourceV; rw [hModC]; exact g.load_v
  have hKcWithin : Within (Cache.keyAt cv m layer pos, 16384) (sptr .keyCache, ProvableZdr.Llama2c.RunState.Field.keyCache.bytes) := by
    rw [hKeyAtEq]; exact within_offset_field g .keyCache hKcNe (by change layer * 67108864 + pos * 16384 + 16384 ≤ 2147483648; omega)
  have hVcWithin : Within (Cache.valueAt cv m layer pos, 16384) (sptr .valueCache, ProvableZdr.Llama2c.RunState.Field.valueCache.bytes) := by
    rw [hValAtEq]; exact within_offset_field g .valueCache hVcNe (by change layer * 67108864 + pos * 16384 + 16384 ≤ 2147483648; omega)
  have hKcLim : (Cache.keyAt cv m layer pos).toNat + 16384 ≤ Memory.userLimit :=
    Nat.le_trans hKcWithin.2 (g.sRW .keyCache hKcNe).2.2
  have hVcLim : (Cache.valueAt cv m layer pos).toNat + 16384 ≤ Memory.userLimit :=
    Nat.le_trans hVcWithin.2 (g.sRW .valueCache hVcNe).2.2
  have hSub8Win := g.stackSub_within_window (d := 8) (n := 8) (by slot_bound) (by slot_bound)
  have hCacheBufs : Cache.Buffers cv m layer pos := by
    have hSpNat := g.sp_toNat; have hT := g.top_low; have hTrNat := g.tr_toNat
    refine ⟨⟨hl, hC3, hSpC ▸ (g.stack_region (n := 240) (by slot_bound)).read,
      hSpC ▸ g.stackAdd_write (off := 8) (n := 4) (by slot_bound) (by slot_bound),
      hModC ▸ g.model_read,
      by rw [hModC, hSpC]; exact g.injective.apart g.model_read.1 (g.stack_region (n := 240) (by slot_bound)).read.1
           (Or.inr (by change (ChatZoneGeom.sp top).toNat + 240 ≤ (ChatZoneGeom.tr top).toNat; omega)),
      by rw [hSpC, ← hSpEq]; exact hI,
      by rw [hSpC, ← hSpEq]; exact hStart.memory.slots ⟨136,32,4096⟩ (by simp [Run.permanent]),
      by rw [hSpC, ← hSpEq]; exact hStart.memory.slots ⟨48,64,16384⟩ (by simp [Run.permanent]),
      hModC ▸ g.load_seqLen, g.injective⟩,
      hSpC ▸ g.stack_region (n := 280) (by slot_bound), hPosLt,
      by rw [hSpC, ← hSpEq]; exact hStart.memory.slots ⟨232,64,BitVec.ofNat 64 (pos*4096)⟩ (by simp [Run.permanent]),
      hC5 ▸ (g.sRW .k hKNe).1, hSrcVEq ▸ (g.sRW .v hVNe).1,
      (g.sRW .keyCache hKcNe).2.1.sub hKcWithin.1 hKcWithin.2,
      (g.sRW .valueCache hVcNe).2.1.sub hVcWithin.1 hVcWithin.2,
      hSpC ▸ g.stackSub_write (d := 8) (n := 8) (by slot_bound) (by slot_bound),
      hSpC ▸ g.stackSub_read (d := 8) (n := 8) (by slot_bound) (by slot_bound),
      by rw [hC5]; exact numDisjoint_within_right_cg hKcWithin (g.sDisjS .k .keyCache (by slot_bound) hKNe hKcNe),
      by rw [hSrcVEq]; exact numDisjoint_within_right_cg hVcWithin (g.sDisjS .v .valueCache (by slot_bound) hVNe hVcNe),
      by rw [hSpC]; exact (numDisjoint_within_left_cg hKcWithin (numDisjoint_within_right_cg hSub8Win (g.sDisjWin .keyCache hKcNe))).symm,
      by rw [hSpC]; exact (numDisjoint_within_left_cg hVcWithin (numDisjoint_within_right_cg hSub8Win (g.sDisjWin .valueCache hVcNe))).symm,
      ?_, ?_, ?_, ?_, ?_, hDfC⟩
    · -- keyScratch
      intro w hw
      rw [hC5]; simp only [hSpC, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · have hW := g.stackAdd_within_window (off := 8) (n := 4) (by slot_bound) (by slot_bound)
        exact ⟨g.window_userLimit hW, numDisjoint_within_right_cg hW (g.sDisjWin .k hKNe)⟩
      · have hW := g.stackAdd_within_window (off := 128) (n := 8) (by slot_bound) (by slot_bound)
        exact ⟨g.window_userLimit hW, numDisjoint_within_right_cg hW (g.sDisjWin .k hKNe)⟩
      · exact ⟨g.window_userLimit hSub8Win, numDisjoint_within_right_cg hSub8Win (g.sDisjWin .k hKNe)⟩
    · -- valueScratch
      intro w hw
      rw [hSrcVEq]; simp only [Cache.firstWrites, hSpC, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have hW := g.stackAdd_within_window (off := 8) (n := 4) (by slot_bound) (by slot_bound)
        exact ⟨g.window_userLimit hW, numDisjoint_within_right_cg hW (g.sDisjWin .v hVNe)⟩
      · have hW := g.stackAdd_within_window (off := 128) (n := 8) (by slot_bound) (by slot_bound)
        exact ⟨g.window_userLimit hW, numDisjoint_within_right_cg hW (g.sDisjWin .v hVNe)⟩
      · exact ⟨g.window_userLimit hSub8Win, numDisjoint_within_right_cg hSub8Win (g.sDisjWin .v hVNe)⟩
      · exact ⟨hKcLim, numDisjoint_within_right_cg hKcWithin (g.sDisjS .v .keyCache (by slot_bound) hVNe hKcNe)⟩
    · -- modelKey
      rw [hModC]
      exact outside_model_of_layer g hXq hXs (fun w hw => hCacheWrites w (by simp [Cache.installedWrites, Cache.beforeHeads, Cache.rowWrites, hw]))
    · -- keyAfter
      intro w hw
      simp only [Cache.lastWrites, hSpC, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨g.window_userLimit hSub8Win,
          numDisjoint_within_left_cg hKcWithin (numDisjoint_within_right_cg hSub8Win (g.sDisjWin .keyCache hKcNe))⟩
      · exact ⟨hVcLim,
          numDisjoint_within_left_cg hKcWithin (numDisjoint_within_right_cg hVcWithin (g.sDisjS .keyCache .valueCache (by slot_bound) hKcNe hVcNe))⟩
    · -- layerAfter
      rw [hSpC]; apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
      intro w hw
      simp only [Cache.lastWrites, hSpC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | (rfl | rfl)
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inr (isHeap_of_sub .keyCache (by slot_bound) hKcWithin)
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inr (isHeap_of_sub .valueCache (by slot_bound) hVcWithin)
  have hCacheSlotDisj (off len : Nat) (hoff : off ≤ 368) (hlen : off + len ≤ 368)
      (hC : ∀ a b, (a, b) ∈ [(8,4),(128,8),(72,4),(44,4),(276,4),(264,8)] → a + b ≤ off ∨ off + len ≤ a) :
      Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len) (Cache.installedWrites cv m layer pos) := by
    apply outside_stackSlot_of_split g hXq hXs (by omega) (by omega)
    intro w hw; rcases mem_cacheInstalledWrites g hl hSpC hModC hPosLt hw with (rfl|rfl|rfl|rfl|rfl|rfl|rfl) | hH
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hC 8 4 (by slot_bound)))
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hC 128 8 (by slot_bound)))
    · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hC 72 4 (by slot_bound)))
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hC 44 4 (by slot_bound)))
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hC 276 4 (by slot_bound)))
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hC 264 8 (by slot_bound)))
    · exact Or.inr hH
  have hCacheIn : QKV.CacheInput qv m layer pos file (sptr .xq) (sptr .xs) := by
    refine ⟨hCacheBufs,
      (show Cache.Settings cv m layer pos from ⟨hC12, hModC ▸ g.load_heads, by rw [hSpC, ← hSpEq]; exact hStart.memory.slots ⟨240,64,512⟩ (by simp [Run.permanent]),
       by rw [hModC]; exact outside_modelSub_of_layer g hXq hXs (off := 12) (len := 4) (by slot_bound)
            (fun w hw => hCacheWrites w (List.mem_append_left _ hw)),
       hSpC ▸ (fun w hw => hCacheSlotDisj 240 8 (by slot_bound) (by slot_bound) (by slot_bound) w
         (List.mem_append_left _ hw)),
       by rw [hSpC]; apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
          intro w hw
          simp only [Cache.rowWrites, Cache.firstWrites, Cache.lastWrites, hSpC,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with (rfl | rfl | rfl) | (rfl | rfl)
          · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
          · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
          · exact Or.inr (isHeap_of_sub .keyCache (by slot_bound) hKcWithin)
          · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
          · exact Or.inr (isHeap_of_sub .valueCache (by slot_bound) hVcWithin),
       fun w hw => by
         have hW : Within w (windowRange top 32712 56) := by
           simp only [Cache.headWrites, hSpC, List.mem_cons, List.not_mem_nil, or_false] at hw
           rcases hw with rfl | rfl | rfl | rfl <;> exact g.stackAdd_within_window (by slot_bound) (by slot_bound)
         exact ⟨g.window_userLimit hW,
           numDisjoint_within_left_cg hKcWithin (numDisjoint_within_right_cg hW (g.sDisjWin .keyCache hKcNe))⟩,
       fun w hw => by
         have hW : Within w (windowRange top 32712 56) := by
           simp only [Cache.headWrites, hSpC, List.mem_cons, List.not_mem_nil, or_false] at hw
           rcases hw with rfl | rfl | rfl | rfl <;> exact g.stackAdd_within_window (by slot_bound) (by slot_bound)
         exact ⟨g.window_userLimit hW,
           numDisjoint_within_left_cg hVcWithin (numDisjoint_within_right_cg hW (g.sDisjWin .valueCache hVcNe))⟩⟩),
      ⟨by rw [hSpC, ← hSpEq]; exact hStart.memory.slots ⟨76,32,BitVec.ofNat 32 pos⟩ (by simp [Run.permanent]),
       hSpC ▸ hCacheSlotDisj 76 4 (by slot_bound) (by slot_bound) (by slot_bound),
       hSpC ▸ hCacheSlotDisj 56 8 (by slot_bound) (by slot_bound) (by slot_bound),
       hModC ▸ outside_model_of_layer g hXq hXs hCacheWrites⟩,
      ⟨fun i bits hi => by
         rw [hSpC]
         simp only [Cache.inputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
         rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
           (apply outside_append_cg (hQkvSlotDisj _ _ (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound));
            apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound);
            intro w hw; rcases hRotExW w hw with (rfl|rfl|rfl|rfl|rfl|rfl) | hH;
            · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
            · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
            · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
            · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
            · exact Or.inl (stackSubRange_disj g (d := 104) (n := 104) (by slot_bound) (by slot_bound))
            · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
            · exact Or.inr hH),
       hModC ▸ outside_model_of_layer g hXq hXs hRotWrites⟩,
      hSpQ ▸ hCacheSlotDisj 112 8 (by slot_bound) (by slot_bound) (by slot_bound),
      hSpQ ▸ hCacheSlotDisj 208 8 (by slot_bound) (by slot_bound) (by slot_bound)⟩
  -- 3. QKV.Across
  have hBeforeSlotDisj (off len : Nat) (hoff : off ≤ 368) (hlen : off + len ≤ 368)
      (hN : ∀ a b, (a, b) ∈ [(32,4),(24,4),(16,8),(8,8),(64,4)] → a + b ≤ off ∨ off + len ≤ a)
      (hP : ∀ a b, (a, b) ∈ [(16,8),(144,8),(200,8),(184,8),(256,8),(160,8),(192,4),(196,4)] → a + b ≤ off ∨ off + len ≤ a) :
      Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len)
        (AttentionNorm.beforeWrites v m pos (sptr .xq) (sptr .xs)) := by
    apply outside_stackSlot_of_split g hXq hXs (by omega) (by omega)
    intro w hw
    simp only [AttentionNorm.beforeWrites, AttentionNorm.preparedWrites, AttentionNorm.setupWrites,
      hSpV, hQlayV, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hNorm | hPrep) | ((rfl | rfl) | hQL)
    · rcases mem_normWrites hSpV hOutEq hNorm with (rfl|rfl|rfl|rfl|rfl|rfl) | hH
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hN 32 4 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hN 24 4 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hN 16 8 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hN 8 8 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hN 64 4 (by slot_bound)))
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · rcases mem_prepSlots hSpV (by simpa only [hSpV] using hPrep) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hP 16 8 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hP 144 8 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hP 200 8 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hP 184 8 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hP 256 8 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hP 160 8 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hP 192 4 (by slot_bound)))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (hP 196 4 (by slot_bound)))
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by change 8 + 4 ≤ off ∨ off + len ≤ 8; have := hN 8 8 (by decide); omega))
    · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · rcases mem_quantLayoutWrites rfl hQL with rfl | hH
      · exact Or.inl (stackSubRange_disj g (d := 92) (n := 84) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
  have hAcross : QKV.Across qv m layer file (sptr .xq) (sptr .xs)
      (AttentionNorm.beforeWrites v m pos (sptr .xq) (sptr .xs)) := by
    refine ⟨⟨hSpQ ▸ hBeforeSlotDisj 56 8 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
      hSpQ ▸ hBeforeSlotDisj 136 4 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
      hSpQ ▸ hBeforeSlotDisj 176 8 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
      by rw [hModQ]; simpa using outside_modelSub_of_layer g hXq hXs (off := 0) (len := 232) (by slot_bound) hBeforeWrites,
      hQ5 ▸ outside_modelSub_of_layer g hXq hXs (off := 176) (len := 16) (by slot_bound) hBeforeWrites,
      fun st => by
        rw [hMatEq st]
        exact outside_weightDesc16_of_layer g hXq hXs st.kind (by cases st <;> exact hl) hBeforeWrites,
      by rw [matmulGS_eq_cg]; exact outside_gs_of_layer g hXq hXs hBeforeWrites⟩,
      hSpQ ▸ hBeforeSlotDisj 76 4 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
      outside_rom8192_of_layer g hXq hXs hBeforeWrites,
      ⟨fun i bits hi => by
         rw [hSpC]
         simp only [Cache.inputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
         rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
           exact hBeforeSlotDisj _ _ (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
       hModC ▸ outside_model_of_layer g hXq hXs hBeforeWrites⟩⟩
  exact ⟨hQkvBefore,hCacheIn,hAcross⟩

end ProvableZdr.Llama2c.Parts.Forward.LayerNorm
