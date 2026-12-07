import ProvableZdr.Mallocng.Calloc.Fill

namespace ProvableZdr.Mallocng.Calloc.Fill
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs StepsLe ExecWithin image_code CalleeSavedKept)
open ProvableZdr.Llama2c.Musl.Stdio.FileClear (block lookup)

set_option maxRecDepth 8192

theorem dispatch {c} (e : Entry c) :
    ∃ v, (block 0 Fn.memset.b0 c.args c.mem).blockStep image = .next
      (if len c ≤ 126 then block 1 Fn.memset.b1 v c.mem else block 9 Fn.memset.b9 v c.mem) ∧ Live c v := by
  have byte := e.byte; unfold word at byte
  rw [Thread.blockStep_enter lookup,Fn.memset.b0_eval,byte,cmp_le]
  change ∃ v, Thread.transfer image _ _ _ (if (!decide (len c ≤ 126)) = true then _ else _) = _ ∧ _
  by_cases small : len c ≤ 126
  · simp only [small,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?go,?_⟩
    case go => fill_jump
    exact ⟨rfl,rfl,rfl,e.byte,rfl,rfl,CalleeSavedKept.refl _⟩
  · simp only [small,decide_false,Bool.not_false,↓reduceIte]
    refine ⟨?_,?go,?_⟩
    case go => fill_jump
    exact ⟨rfl,rfl,rfl,e.byte,rfl,rfl,CalleeSavedKept.refl _⟩

theorem empty_step {c v m} (e : Entry c) (live : Live c v) :
    ∃ w, (block 1 Fn.memset.b1 v m).blockStep image = .next
      (if len c = 0 then block 8 Fn.memset.b8 w m else block 2 Fn.memset.b2 w m) ∧ Live c w := by
  have sz := live.len; unfold word at sz
  rw [Thread.blockStep_enter lookup,Fn.memset.b1_eval,sz,Refine.testFlags_ZF,BitVec.and_self]
  have zero : ((size c).setWidth 32 == 0) = decide (len c = 0) := by
    by_cases z : len c = 0
    · have eq := BitVec.eq_of_toNat_eq ((size32 e).trans z : ((size c).setWidth 32).toNat = (0 : BitVec 32).toNat)
      simp [z,eq]
    · have ne : (size c).setWidth 32 ≠ 0 := fun h => z ((size32 e).symm.trans (congrArg BitVec.toNat h))
      rw [beq_eq_false_iff_ne.mpr ne,decide_eq_false z]
  rw [zero]
  by_cases z : len c = 0
  · simp only [z,decide_true,↓reduceIte]
    refine ⟨?_,?go,?_⟩
    case go => fill_jump
    exact ⟨live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩
  · simp only [z,decide_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?go,?_⟩
    case go => fill_jump
    exact ⟨live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩

theorem stage2 {c m v} (e : Entry c) (h : Frame c m) (live : Live c v) (enough : 0 < len c) :
    ∃ w z, (block 2 Fn.memset.b2 v m).blockStep image = .next (if len c ≤ 2 then block 8 Fn.memset.b8 w z else block 3 Fn.memset.b3 w z) ∧ Frame c z ∧ Live c w := by
  have p := live.dst; have n := live.len; have a := live.ax; have byte := live.byte
  unfold word at p n a byte
  have cut0 : Fits c (dst c) 1 := by simpa using (e.head (a := 0) (k := 1) (by omega))
  have wr0 := placed e h cut0
  have h1 := stored e h (0 : BitVec 8) cut0
  have cut1 : Fits c (dst c + size c - 1) 1 := e.tail (a := 1) (by decide) (by omega)
  have wr1 := placed e h1 cut1
  have h2 := stored e h1 (0 : BitVec 8) cut1
  rw [Thread.blockStep_enter lookup,Fn.memset.b2_eval]
  dsimp only
  simp only [p,n,a,byte,BitVec.setWidth_zero,wr0,wr1,↓reduceIte,cmp_le,size32 e]
  by_cases small : len c ≤ 2
  · have br : decide (len c ≤ (2 : BitVec 32).toNat) = true := decide_eq_true small
    simp only [br,small,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h2,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩
  · have br : decide (len c ≤ (2 : BitVec 32).toNat) = false := decide_eq_false small
    simp only [br,small,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h2,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩

theorem stage3 {c m v} (e : Entry c) (h : Frame c m) (live : Live c v) (enough : 2 < len c) :
    ∃ w z, (block 3 Fn.memset.b3 v m).blockStep image = .next (if len c ≤ 6 then block 8 Fn.memset.b8 w z else block 4 Fn.memset.b4 w z) ∧ Frame c z ∧ Live c w := by
  have p := live.dst; have n := live.len; have a := live.ax; have byte := live.byte
  unfold word at p n a byte
  have cut0 : Fits c (dst c + 1) 2 := e.head (a := 1) (by omega)
  have wr0 := placed e h cut0
  have h1 := stored e h (0 : BitVec 16) cut0
  have cut1 : Fits c (dst c + size c - 3) 2 := e.tail (a := 3) (by decide) (by omega)
  have wr1 := placed e h1 cut1
  have h2 := stored e h1 (0 : BitVec 16) cut1
  rw [Thread.blockStep_enter lookup,Fn.memset.b3_eval]
  dsimp only
  simp only [p,n,a,byte,BitVec.setWidth_zero,wr0,wr1,↓reduceIte,cmp_le,size32 e]
  simp only [show (0 : BitVec 64).setWidth 16 = (0 : BitVec 16) from rfl,wr1,↓reduceIte]
  by_cases small : len c ≤ 6
  · have br : decide (len c ≤ (6 : BitVec 32).toNat) = true := decide_eq_true small
    simp only [br,small,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h2,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩
  · have br : decide (len c ≤ (6 : BitVec 32).toNat) = false := decide_eq_false small
    simp only [br,small,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h2,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩

theorem stage4 {c m v} (e : Entry c) (h : Frame c m) (live : Live c v) (enough : 6 < len c) :
    ∃ w z, (block 4 Fn.memset.b4 v m).blockStep image = .next (if len c ≤ 14 then block 8 Fn.memset.b8 w z else block 5 Fn.memset.b5 w z) ∧ Frame c z ∧ Live c w := by
  have p := live.dst; have n := live.len; have a := live.ax; have byte := live.byte
  unfold word at p n a byte
  have cut0 : Fits c (dst c + 3) 4 := e.head (a := 3) (by omega)
  have wr0 := placed e h cut0
  have h1 := stored e h (0 : BitVec 32) cut0
  have cut1 : Fits c (dst c + size c - 7) 4 := e.tail (a := 7) (by decide) (by omega)
  have wr1 := placed e h1 cut1
  have h2 := stored e h1 (0 : BitVec 32) cut1
  rw [Thread.blockStep_enter lookup,Fn.memset.b4_eval]
  dsimp only
  simp only [p,n,a,byte,BitVec.setWidth_zero,wr0,wr1,↓reduceIte,cmp_le,size32 e]
  simp only [show (0 : BitVec 64).setWidth 32 = (0 : BitVec 32) from rfl,wr1,↓reduceIte]
  by_cases small : len c ≤ 14
  · have br : decide (len c ≤ (14 : BitVec 32).toNat) = true := decide_eq_true small
    simp only [br,small,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h2,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩
  · have br : decide (len c ≤ (14 : BitVec 32).toNat) = false := decide_eq_false small
    simp only [br,small,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h2,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩

theorem stage5 {c m v} (e : Entry c) (h : Frame c m) (live : Live c v) (enough : 14 < len c) :
    ∃ w z, (block 5 Fn.memset.b5 v m).blockStep image = .next (if len c ≤ 30 then block 8 Fn.memset.b8 w z else block 6 Fn.memset.b6 w z) ∧ Frame c z ∧ Live c w := by
  have p := live.dst; have n := live.len; have a := live.ax; have byte := live.byte
  unfold word at p n a byte
  have cut0 : Fits c (dst c + 7) 8 := e.head (a := 7) (by omega)
  have wr0 := placed e h cut0
  have h1 := stored e h (0 : BitVec 64) cut0
  have cut1 : Fits c (dst c + size c - 15) 8 := e.tail (a := 15) (by decide) (by omega)
  have wr1 := placed e h1 cut1
  have h2 := stored e h1 (0 : BitVec 64) cut1
  rw [Thread.blockStep_enter lookup,Fn.memset.b5_eval]
  dsimp only
  simp only [p,n,a,byte,BitVec.setWidth_zero,wr0,wr1,↓reduceIte,cmp_le,size32 e]
  by_cases small : len c ≤ 30
  · have br : decide (len c ≤ (30 : BitVec 32).toNat) = true := decide_eq_true small
    simp only [br,small,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h2,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩
  · have br : decide (len c ≤ (30 : BitVec 32).toNat) = false := decide_eq_false small
    simp only [br,small,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h2,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩

theorem stage6 {c m v} (e : Entry c) (h : Frame c m) (live : Live c v) (enough : 30 < len c) :
    ∃ w z, (block 6 Fn.memset.b6 v m).blockStep image = .next (if len c ≤ 62 then block 8 Fn.memset.b8 w z else block 7 Fn.memset.b7 w z) ∧ Frame c z ∧ Live c w := by
  have p := live.dst; have n := live.len; have a := live.ax; have byte := live.byte
  unfold word at p n a byte
  have cut0 : Fits c (dst c + 15) 8 := e.head (a := 15) (by omega)
  have wr0 := placed e h cut0
  have h1 := stored e h (0 : BitVec 64) cut0
  have cut1 : Fits c (dst c + 23) 8 := e.head (a := 23) (by omega)
  have wr1 := placed e h1 cut1
  have h2 := stored e h1 (0 : BitVec 64) cut1
  have cut2 : Fits c (dst c + size c - 31) 8 := e.tail (a := 31) (by decide) (by omega)
  have wr2 := placed e h2 cut2
  have h3 := stored e h2 (0 : BitVec 64) cut2
  have cut3 : Fits c (dst c + size c - 23) 8 := e.tail (a := 23) (by decide) (by omega)
  have wr3 := placed e h3 cut3
  have h4 := stored e h3 (0 : BitVec 64) cut3
  rw [Thread.blockStep_enter lookup,Fn.memset.b6_eval]
  dsimp only
  simp only [p,n,a,byte,BitVec.setWidth_zero,wr0,wr1,wr2,wr3,↓reduceIte,cmp_le,size32 e]
  by_cases small : len c ≤ 62
  · have br : decide (len c ≤ (62 : BitVec 32).toNat) = true := decide_eq_true small
    simp only [br,small,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h4,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩
  · have br : decide (len c ≤ (62 : BitVec 32).toNat) = false := decide_eq_false small
    simp only [br,small,Bool.false_eq_true,↓reduceIte]
    refine ⟨?_,?_,?go,?_⟩
    case go => fill_jump
    exact ⟨h4,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩

theorem stage7 {c m v} (e : Entry c) (h : Frame c m) (live : Live c v) (enough : 62 < len c) :
    ∃ w z, (block 7 Fn.memset.b7 v m).blockStep image = .next (block 8 Fn.memset.b8 w z) ∧ Frame c z ∧ Live c w := by
  have p := live.dst; have n := live.len; have a := live.ax; have byte := live.byte
  unfold word at p n a byte
  have cut0 : Fits c (dst c + 31) 8 := e.head (a := 31) (by omega)
  have wr0 := placed e h cut0
  have h1 := stored e h (0 : BitVec 64) cut0
  have cut1 : Fits c (dst c + 39) 8 := e.head (a := 39) (by omega)
  have wr1 := placed e h1 cut1
  have h2 := stored e h1 (0 : BitVec 64) cut1
  have cut2 : Fits c (dst c + 47) 8 := e.head (a := 47) (by omega)
  have wr2 := placed e h2 cut2
  have h3 := stored e h2 (0 : BitVec 64) cut2
  have cut3 : Fits c (dst c + 55) 8 := e.head (a := 55) (by omega)
  have wr3 := placed e h3 cut3
  have h4 := stored e h3 (0 : BitVec 64) cut3
  have cut4 : Fits c (dst c + size c - 63) 8 := e.tail (a := 63) (by decide) (by omega)
  have wr4 := placed e h4 cut4
  have h5 := stored e h4 (0 : BitVec 64) cut4
  have cut5 : Fits c (dst c + size c - 55) 8 := e.tail (a := 55) (by decide) (by omega)
  have wr5 := placed e h5 cut5
  have h6 := stored e h5 (0 : BitVec 64) cut5
  have cut6 : Fits c (dst c + size c - 47) 8 := e.tail (a := 47) (by decide) (by omega)
  have wr6 := placed e h6 cut6
  have h7 := stored e h6 (0 : BitVec 64) cut6
  have cut7 : Fits c (dst c + size c - 39) 8 := e.tail (a := 39) (by decide) (by omega)
  have wr7 := placed e h7 cut7
  have h8 := stored e h7 (0 : BitVec 64) cut7
  rw [Thread.blockStep_enter lookup,Fn.memset.b7_eval]
  dsimp only
  simp only [p,n,a,byte,BitVec.setWidth_zero,wr0,wr1,wr2,wr3,wr4,wr5,wr6,wr7,↓reduceIte]
  refine ⟨?_,?_,?go,?_⟩
  case go => fill_jump
  exact ⟨h8,live.dst,live.len,live.ax,live.byte,live.sp,live.df,live.saved⟩

end ProvableZdr.Mallocng.Calloc.Fill
