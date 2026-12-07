import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry
namespace ProvableZdr.Llama2c.Parts.Forward.FfnProtect
open LayerNorm
open scoped LayerNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward
open Compute.Forward.Projection (Outside)

set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

open Llama2c.ChatLoop
open Llama2c.ChatLoop.HqFault
theorem layerWrites {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr)
    {c : Call} {v : Regs} {pos layer : Nat} {W : List Range} (hl : layer < 32)
    (hStart : Run.Shape c pos layer v m W)
    (hSpEq : Entry.sp c = ChatZoneGeom.sp top)
    (hModEq : Entry.model c = ChatZoneGeom.tr top)
    (hOutEq : word v 3 = sptr .xb)
    (hPosLt : pos < 512) :
    ∀ w ∈ FFN.Incoming.slotWrites v layer ++ AttentionNorm.toHeadWrites v m layer pos file (sptr .xq) (sptr .xs),
      LayerWrite top sptr w := by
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

  intro w hw
  simp only [AttentionNorm.toHeadWrites, QKV.toHeadsWrites, List.mem_append] at hw
  rcases hw with hSlots | hBefore | hRotated | hInstalled
  · simp only [FFN.Incoming.slotWrites, FFN.Incoming.slots, List.mem_map] at hSlots
    obtain ⟨slot, hs, rfl⟩ := hSlots
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Slot.range, hSpV] <;> exact Or.inl (stackBand_of_add g (by slot_bound) (by slot_bound))
  · exact hBeforeWrites w hBefore
  · exact hRotWrites w hRotated
  · exact hCacheWrites w hInstalled

end ProvableZdr.Llama2c.Parts.Forward.FfnProtect
