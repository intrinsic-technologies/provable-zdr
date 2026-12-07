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
theorem norm {m top file wptr sptr}
    (g : HqFault.ChatZoneGeom m top file wptr sptr) (hXq : sptr .xq ≠ 0) (hXs : sptr .xs ≠ 0)
    {c : Call} {v : Regs} {pos layer : Nat} {W : List Range} (hl : layer < 32)
    (hStart : Run.Shape c pos layer v m W)
    (hSpEq : Entry.sp c = ChatZoneGeom.sp top)
    (hModEq : Entry.model c = ChatZoneGeom.tr top)
    (hXEq : Entry.x c = sptr .x)
    (hOutEq : word v 3 = sptr .xb)
    (hPosLt : pos < 512)
    (hWt : AttentionNorm.LayerWeights v m layer) :
    AttentionNorm.Input v m ∧ AttentionNorm.QuantInput v m pos (sptr .xq) (sptr .xs) := by
  have hSpV : word v 4 = ChatZoneGeom.sp top := hStart.regs.sp.trans hSpEq

  have hSpNat := g.sp_toNat; have hT := g.top_low
  have hXNe := g.checked_ne_zero .x rfl
  have hXbNe := g.checked_ne_zero .xb rfl
  have hXRW := g.sRW .x hXNe
  have hXbRW := g.sRW .xb hXbNe
  have hAttConsts := attNormConsts_of_rodata g.rodata
  have hXV : word v 14 = sptr .x := hStart.regs.residual.trans hXEq
  have hModelV : QKV.model v m = ChatZoneGeom.tr top := by
    unfold QKV.model; rw [hSpV, ← hSpEq]; exact (hStart.memory.slots ⟨56,64,Entry.model c⟩ (by simp [Run.permanent])).trans hModEq
  let off := 256 + layer * 16384
  have hRmsAttEq : word v 12 + word v 10 = file + BitVec.ofNat 64 off := by
    rw [hWt.row, hModelV, g.load_rmsAtt]
    simp [off, BitVec.ofNat_add, BitVec.add_assoc]
  have hRmsAttWithin : Within (file + BitVec.ofNat 64 off, 16384) (file, Spec.Llama2c.ckptLen) := by
    have fit : off + 16384 ≤ Spec.Llama2c.ckptLen := by
      have : 1048832 ≤ Spec.Llama2c.ckptLen := by decide
      dsimp [off]; omega
    have eq := toNat_add_ofNat g.fileRead.1 (by omega : off < Spec.Llama2c.ckptLen)
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hNormIn : AttentionNorm.Input v m := by
    refine ⟨⟨hSpV ▸ g.stack_region (n := 68) (by slot_bound), by rw [hSpV]; omega,
      hSpV ▸ g.stackSub_read (d := 8) (n := 8) (by slot_bound) (by slot_bound),
      hSpV ▸ g.stackSub_write (d := 8) (n := 8) (by slot_bound) (by slot_bound), g.injective⟩,
      hAttConsts.1, hAttConsts.2,
      hSpV ▸ (g.stack_region (n := 96) (by slot_bound)).read,
      by rw [hSpV, ← hSpEq]; exact hStart.memory.slots ⟨92,32,4096⟩ (by simp [Run.permanent]),
      by rw [hStart.regs.bound]; rfl,
      hXV ▸ hXRW.1,
      hRmsAttEq ▸ g.fileRead.sub hRmsAttWithin.1 hRmsAttWithin.2,
      hOutEq ▸ hXbRW.2.1,
      by rw [hRmsAttEq, hOutEq]; exact (numDisjoint_within_right_cg hRmsAttWithin (g.sDisjFile .xb hXbNe)).symm,
      by rw [hXV, hOutEq]; exact g.sDisjS .x .xb (by slot_bound) hXNe hXbNe,
      by rw [hSpV, hOutEq]
         exact (numDisjoint_within_right_cg (g.stackAdd_within_window (off := 92) (n := 4) (by slot_bound) (by slot_bound))
           (g.sDisjWin .xb hXbNe)).symm⟩
  -- QuantInput
  have hPtr112 : memLoad m (word v 4 + 112) 64 = ChatZoneGeom.tr top + 176 := by
    rw [hSpV, ← hSpEq]; exact hStart.memory.ptr.trans (congrArg (· + 176) hModEq)
  have hQlay : AttentionNorm.quantLayout v m (sptr .xq) (sptr .xs) =
      ⟨ChatZoneGeom.sp top, sptr .xb, ChatZoneGeom.tr top + 176, sptr .xq, sptr .xs, 4096⟩ := by
    unfold AttentionNorm.quantLayout; rw [hPtr112, hSpV, hOutEq]
  have hPrepWrites : ∀ w ∈ AttentionNorm.preparedWrites v pos ++ AttentionNorm.setupWrites (word v 4),
      LayerWrite top sptr w := by
    intro w hw
    simp only [AttentionNorm.preparedWrites, AttentionNorm.setupWrites, hSpV, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hN | hP) | (rfl | rfl)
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
  have hSlotDisj (off len : Nat) (hoff : off ≤ 368) (hlen : off + len ≤ 368)
      (hN : ∀ a b, (a, b) ∈ [(32,4),(24,4),(16,8),(8,8),(64,4)] → a + b ≤ off ∨ off + len ≤ a)
      (hP : ∀ a b, (a, b) ∈ [(16,8),(144,8),(200,8),(184,8),(256,8),(160,8),(192,4),(196,4)] → a + b ≤ off ∨ off + len ≤ a)
      (hS8 : 8 + 4 ≤ off ∨ off + len ≤ 8) :
      Outside (ChatZoneGeom.sp top + BitVec.ofNat 64 off, len)
        (AttentionNorm.preparedWrites v pos ++ (AttentionNorm.setupWrites (word v 4) ++
          (AttentionNorm.quantLayout v m (sptr .xq) (sptr .xs)).writes)) := by
    apply outside_stackSlot_of_split g hXq hXs (by omega) (by omega)
    intro w hw
    rw [hQlay] at hw
    simp only [AttentionNorm.preparedWrites, AttentionNorm.setupWrites, hSpV, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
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
    · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) hS8)
    · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
    · rcases mem_quantLayoutWrites rfl hQL with rfl | hH
      · exact Or.inl (stackSubRange_disj g (d := 92) (n := 84) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
  have hQuantIn : AttentionNorm.QuantInput v m pos (sptr .xq) (sptr .xs) := by
    refine ⟨hSpV ▸ g.stack_region (n := 276) (by slot_bound), hPosLt, hStart.regs.position,
      by rw [hSpV, ← hSpEq]; exact hStart.memory.slots ⟨76,32,BitVec.ofNat 32 pos⟩ (by simp [Run.permanent]),
      hSpV ▸ hSlotDisj 76 4 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound),
      by rw [hSpV, ← hSpEq]; exact hStart.memory.slots ⟨88,32,BitVec.ofNat 32 (pos+1)⟩ (by simp [Run.permanent]),
      ?_, ?_, ?_, hQlay ▸ g.quantizeSpaceXq hXq hXs,
      by rw [hQlay]; exact outside_modelSub_of_layer g hXq hXs (off := 176) (len := 16) (by slot_bound) hPrepWrites,
      by rw [quantizeGS_eq_cg]; exact outside_gs_of_layer g hXq hXs hPrepWrites,
      ?_, by rw [hStart.regs.width]; rfl, ?_⟩
    · -- countApart: (88, 4) vs normWrites
      rw [hSpV]; apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
      intro w hw; rcases mem_normWrites hSpV hOutEq hw with (rfl|rfl|rfl|rfl|rfl|rfl) | hH
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · -- dimApart: (92, 4) vs normWrites
      rw [hSpV]; apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
      intro w hw; rcases mem_normWrites hSpV hOutEq hw with (rfl|rfl|rfl|rfl|rfl|rfl) | hH
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · exact Or.inr hH
    · -- ptrApart: (112, 8) vs preparedWrites
      intro w hw
      exact hSpV ▸ hSlotDisj 112 8 (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound) (by slot_bound)
        w (List.mem_append_left _ hw)
    · -- keepFields: fieldOffsets vs setupWrites ++ quantLayout.writes
      intro i bits hi
      have hSub : Outside (word v 4 + BitVec.ofNat 64 i, bits / 8)
          (AttentionNorm.setupWrites (word v 4) ++ (AttentionNorm.quantLayout v m (sptr .xq) (sptr .xs)).writes) := by
        rw [hSpV, hQlay]
        simp only [AttentionNorm.fieldOffsets, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hi
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound);
           intro w hw; simp only [AttentionNorm.setupWrites, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw;
           rcases hw with (rfl | rfl) | hQL;
           · exact Or.inl (stackRange_disj g (by slot_bound) (by slot_bound) (by slot_bound))
           · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
           · rcases mem_quantLayoutWrites rfl hQL with rfl | hH
             · exact Or.inl (stackSubRange_disj g (d := 92) (n := 84) (by slot_bound) (by slot_bound))
             · exact Or.inr hH)
      exact hSub
    · -- keepWidth: (8, 4) vs (sp-8,8) :: quantLayout.writes
      rw [hSpV, hQlay]
      apply outside_stackSlot_of_split g hXq hXs (by slot_bound) (by slot_bound)
      intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | hQL
      · exact Or.inl (stackSubRange_disj g (d := 8) (n := 8) (by slot_bound) (by slot_bound))
      · rcases mem_quantLayoutWrites rfl hQL with rfl | hH
        · exact Or.inl (stackSubRange_disj g (d := 92) (n := 84) (by slot_bound) (by slot_bound))
        · exact Or.inr hH

  exact ⟨hNormIn, hQuantIn⟩
end ProvableZdr.Llama2c.Parts.Forward.LayerNorm
