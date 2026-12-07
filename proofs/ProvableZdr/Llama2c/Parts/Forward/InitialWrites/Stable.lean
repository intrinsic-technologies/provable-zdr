import ProvableZdr.Llama2c.Parts.Forward.LayerNorm.Geometry
namespace ProvableZdr.Llama2c.Parts.Forward.InitialWrites
open ProvableZdr.Llama2c.Parts.Forward.LayerNorm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls
open Compute Compute.Forward
open Compute.Forward.Projection (Outside)

set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

open Llama2c.ChatLoop
open Llama2c.ChatLoop.HqFault

private theorem stableGap {a n j bits : Nat}
    (sep : FFN.Incoming.stable.all (fun p => decide (a+n ≤ p.1 ∨ p.1+p.2/8 ≤ a)) = true)
    (mem : (j,bits) ∈ FFN.Incoming.stable) : a+n ≤ j ∨ j+bits/8 ≤ a :=
  of_decide_eq_true (List.all_eq_true.mp sep _ mem)

theorem stableOutside {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {c : Call} {v : Regs} {pos layer : Nat} {W : List Range} (hl : layer < 32)
    (hStart : Run.Shape c pos layer v m W)
    (hSpEq : Entry.sp c = ChatZoneGeom.sp top)
    (hModEq : Entry.model c = ChatZoneGeom.tr top)
    (hOutEq : word v 3 = sptr .xb) (hPosLt : pos < 512)
    (j bits : Nat) (mem : (j,bits) ∈ FFN.Incoming.stable) :
    Outside (word v 4 + BitVec.ofNat 64 j,bits/8)
      (AttentionNorm.toHeadWrites v m layer pos file (sptr .xq) (sptr .xs)) := by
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
  have hQlayV : AttentionNorm.quantLayout v m (sptr .xq) (sptr .xs) =
      ⟨ChatZoneGeom.sp top, sptr .xb, ChatZoneGeom.tr top + 176, sptr .xq, sptr .xs, 4096⟩ := by
    unfold AttentionNorm.quantLayout; rw [hSpV, hOutEq, hPtr112]

  have fit : j ≤ 3720 ∧ j + bits/8 ≤ 3720 + 56 := by
    simp only [FFN.Incoming.stable,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    omega
  rw [hSpV]
  apply outside_stackSlot_of_split g hXq hXs fit.1 fit.2
  let good (w : Range) :=
    ((w.1.toNat+w.2 ≤ (ChatZoneGeom.sp top).toNat+j ∨ (ChatZoneGeom.sp top).toNat+j+bits/8 ≤ w.1.toNat)
      ∧ w.1.toNat+w.2 ≤ Memory.userLimit) ∨ HeapWrite sptr w
  have plus (a n : Nat) (fit : a+n ≤ 368)
      (sep : FFN.Incoming.stable.all (fun p => decide (a+n ≤ p.1 ∨ p.1+p.2/8 ≤ a)) = true) :
      good (ChatZoneGeom.sp top + BitVec.ofNat 64 a,n) :=
    Or.inl (stackRange_disj g (by omega) fit (stableGap sep mem))
  have minus (a n : Nat) (fit : a ≤ 128) (below : n ≤ a) :
      good (ChatZoneGeom.sp top - BitVec.ofNat 64 a,n) :=
    Or.inl (stackSubRange_disj g fit below)
  intro w hw
  change good w
  change w ∈ AttentionNorm.beforeWrites v m pos (sptr .xq) (sptr .xs) ++
    (QKV.rotatedWrites qv m layer file (sptr .xq) (sptr .xs) ++ Cache.installedWrites cv m layer pos) at hw
  simp only [AttentionNorm.beforeWrites,AttentionNorm.preparedWrites,AttentionNorm.setupWrites,
    QKV.rotatedWrites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with ((hN|hP)|((hA|hB)|hQ)) | ((hM|hR)|hC)
  · rcases mem_normWrites hSpV hOutEq hN with (rfl|rfl|rfl|rfl|rfl|rfl)|heap
    · exact plus 32 4 (by decide) (by decide)
    · exact plus 24 4 (by decide) (by decide)
    · exact plus 16 8 (by decide) (by decide)
    · exact plus 8 8 (by decide) (by decide)
    · exact plus 64 4 (by decide) (by decide)
    · exact minus 8 8 (by decide) (by decide)
    · exact Or.inr heap
  · rcases mem_prepSlots hSpV hP with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact plus 16 8 (by decide) (by decide)
    · exact plus 144 8 (by decide) (by decide)
    · exact plus 200 8 (by decide) (by decide)
    · exact plus 184 8 (by decide) (by decide)
    · exact plus 256 8 (by decide) (by decide)
    · exact plus 160 8 (by decide) (by decide)
    · exact plus 192 4 (by decide) (by decide)
    · exact plus 196 4 (by decide) (by decide)
  · rw [hSpV] at hA; subst w
    exact plus 8 4 (by decide) (by decide)
  · rw [hSpV] at hB; subst w
    exact minus 8 8 (by decide) (by decide)
  · rw [hQlayV] at hQ; rcases mem_quantLayoutWrites rfl hQ with rfl|heap
    · exact minus 92 84 (by decide) (by decide)
    · exact Or.inr heap
  · rcases hQkvW w hM with (rfl|rfl|rfl|rfl)|heap
    · exact plus 112 8 (by decide) (by decide)
    · exact plus 208 8 (by decide) (by decide)
    · exact minus 8 8 (by decide) (by decide)
    · exact minus 128 120 (by decide) (by decide)
    · exact Or.inr heap
  · rcases hRotExW w hR with (rfl|rfl|rfl|rfl|rfl|rfl)|heap
    · exact plus 64 8 (by decide) (by decide)
    · exact plus 32 4 (by decide) (by decide)
    · exact plus 8 4 (by decide) (by decide)
    · exact plus 24 4 (by decide) (by decide)
    · exact minus 104 104 (by decide) (by decide)
    · exact plus 296 8 (by decide) (by decide)
    · exact Or.inr heap
  · rcases mem_cacheInstalledWrites g hl hSpC hModC hPosLt hC with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|heap
    · exact plus 8 4 (by decide) (by decide)
    · exact plus 128 8 (by decide) (by decide)
    · exact minus 8 8 (by decide) (by decide)
    · exact plus 72 4 (by decide) (by decide)
    · exact plus 44 4 (by decide) (by decide)
    · exact plus 276 4 (by decide) (by decide)
    · exact plus 264 8 (by decide) (by decide)
    · exact Or.inr heap

end ProvableZdr.Llama2c.Parts.Forward.InitialWrites
