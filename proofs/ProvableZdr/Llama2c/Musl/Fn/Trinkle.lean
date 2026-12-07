import ProvableZdr.Llama2c.Musl.Fn.SortForest
import ProvableZdr.Llama2c.Img.Evals472
import ProvableZdr.Llama2c.Img.Evals474

namespace ProvableZdr.Llama2c.Trinkle
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

set_option maxRecDepth 8192 in
theorem lookup : image.func "trinkle" = some (Fn.trinkle.ir place_trinkle) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.trinkle.fn,place_trinkle⟩)
    (i := entries.findIdx (fun e => e.fn.name == "trinkle")) rfl

noncomputable abbrev block (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"trinkle",b,0,⟨v,body place_trinkle,m⟩,s⟩

local macro "local_step" : tactic => `(tactic|
  simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup, Fn.trinkle.ir,
    Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some])

def nextSlot (v : Regs) := word v 4+80+(word v 5 <<< 3)
def savedPath (v : Regs) (m : KernelData) := memStore m (nextSlot v) (word v 3)

private structure Kept (v w : Regs) : Prop where
  sp : w[4] = v[4]
  stepson : w[3] = v[3]
  count : w[5] = v[5]
  lowWord : w[15] = v[15]
  df : w[22] = v[22]
  ctrl : savedControls w = savedControls v

/-- Write the stepson to the path, execute BSF on the low word and take the
nonzero branch. A multi-tree release forest always has a next bit in this word. -/
private theorem scan (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    {gap : Nat} (g : 0 < gap) (hi : gap ≤ 21)
    (nz : word v 15-1 ≠ 0) (trailing : lowestSetBit (word v 15-1) = gap)
    (write : Writable code m (nextSlot v) 8) :
    ∃ w, (block 13 Fn.trinkle.b13 v m s).blockStep image =
      .next (block 15 Fn.trinkle.b15 w (savedPath v m) s) ∧ Kept v w ∧ w[12] = v[12] ∧
      word w 0 = BitVec.ofNat 64 gap ∧ (word w 2).setWidth 32 = BitVec.ofNat 32 gap := by
  have u32 : BitVec.ofNat 32 gap ≠ 0 := by
    intro eq; have h := congrArg BitVec.toNat eq
    change HMod.hMod gap (2^32 : Nat) = 0 at h; rw [Nat.mod_eq_of_lt (by omega : gap < 2^32)] at h; omega
  unfold word at nz trailing
  unfold nextSlot word at write
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b13_eval]
  dsimp only
  erw [ite_eq_left write]
  simp only [nz,trailing,↓reduceIte,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),
    BitVec.and_self,Refine.testFlags_ZF,beq_eq_false_iff_ne.mpr u32,Bool.not_false]
  local_step
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,by change ((BitVec.setWidth 64 (BitVec.ofNat 32 gap)).setWidth 32) = _; rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]⟩

private theorem rankStep (v : Regs) (m : KernelData) (s : List (Frame KernelData)) {gap : Nat}
    (hi : gap ≤ 21) (eax : word v 0 = BitVec.ofNat 64 gap)
    (edx : (word v 2).setWidth 32 = BitVec.ofNat 32 gap) :
    ∃ w, (block 15 Fn.trinkle.b15 v m s).blockStep image = .next (block 2 Fn.trinkle.b2 w m s) ∧
      Kept v w ∧ w[0] = v[0] ∧ w[2] = v[2] ∧
      (word w 12).setWidth 32 = (word v 12).setWidth 32+BitVec.ofNat 32 gap := by
  have lt : (BitVec.ofNat 32 gap).toNat < (63 : BitVec 32).toNat := by
    change HMod.hMod gap (2^32 : Nat) < 63; rw [Nat.mod_eq_of_lt (by omega : gap < 2^32)]; omega
  unfold word at eax edx
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b15_eval]
  simp only [eax,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64),Refine.cmpSpec_CF,lt,decide_true,Bool.true_or,↓reduceIte]
  local_step
  refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  change ((BitVec.setWidth 64 ((v[12].get 64).setWidth 32 + (v[2].get 64).setWidth 32)).setWidth 32) = _
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq,edx]; rfl

private theorem shiftMask (v : Regs) (m : KernelData) (s : List (Frame KernelData)) {gap : Nat}
    (hi : gap ≤ 21) (edx : (word v 2).setWidth 32 = BitVec.ofNat 32 gap)
    (read : Readable m (word v 4+8) 8) (write : Writable code m (word v 4+8) 8)
    (zero : memLoad m (word v 4+8) 64 = 0) :
    ∃ w, (block 2 Fn.trinkle.b2 v m s).blockStep image =
      .next (block 3 Fn.trinkle.b3 w (memStore m (word v 4+8) (0 : BitVec 64)) s) ∧
      w[4]=v[4] ∧ w[3]=v[3] ∧ w[5]=v[5] ∧ w[12]=v[12] ∧
      word w 15 = word v 15 >>> gap ∧ w[22]=v[22] ∧ savedControls w = savedControls v := by
  have count : shiftCount 64 (BitVec.ofNat 8 gap) = gap := by
    change HMod.hMod (HMod.hMod gap (2^8 : Nat)) (64 : Nat) = gap
    rw [Nat.mod_eq_of_lt (by omega : gap < 2^8),Nat.mod_eq_of_lt (by omega : gap < 64)]
  unfold word at edx read write zero
  rw [Thread.blockStep_enter lookup,Fn.trinkle.b2_eval]
  dsimp only
  erw [ite_eq_left read,ite_eq_left write]
  have zr (n : Nat) : (0 : BitVec 64) >>> n = 0 := BitVec.zero_ushiftRight
  have zl (n : Nat) : (0 : BitVec 64) <<< n = 0 := BitVec.zero_shiftLeft n
  have zo (x : BitVec 64) : 0 ||| x = x := BitVec.zero_or
  simp only [zero,edx,BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 32),count,zr,zl,zo]
  local_step
  refine ⟨?_,?step,?_⟩
  case step => rfl
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Advanced (v w : Regs) (rank mask : Nat) : Prop where
  sp : w[4]=v[4]
  head : word w 13=word v 3
  count : word w 5=word v 5+1
  rankReg : (word w 12).setWidth 32=BitVec.ofNat 32 rank
  lowWord : word w 15=BitVec.ofNat 64 mask
  trusty : word w 14=0
  df : w[22]=v[22]
  ctrl : savedControls w=savedControls v

/-- A successful stepson comparison advances exactly one tree in the release
forest, writes its pointer, clears trusty and returns to the loop guard. -/
theorem advance {t prev : Tree} {earlier mask} (forest : Forest 21 prev earlier mask) (lt : t.rank < prev.rank)
    (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (lowWord : word v 15=BitVec.ofNat 64 (2^(prev.rank-t.rank)*mask+1))
    (rank : (word v 12).setWidth 32=BitVec.ofNat 32 t.rank)
    (pathWrite : Writable code m (nextSlot v) 8) (hiRead : Readable m (word v 4+8) 8)
    (hiWrite : Writable code m (word v 4+8) 8) (zero : memLoad m (word v 4+8) 64=0)
    (apart : Apart m (word v 4+8) 8 (nextSlot v) 8) :
    let out := memStore (savedPath v m) (word v 4+8) (0 : BitVec 64)
    ∃ w, StepsLe image 25 (block 13 Fn.trinkle.b13 v m s) (block 4 Fn.trinkle.b4 w out s) ∧
      Advanced v w prev.rank mask := by
  obtain ⟨_,nz,g,hi,bits,rest⟩ := uncons_bits forest lt
  obtain ⟨a,first,ak,ar,ax,dx⟩ := scan v m s g hi (lowWord ▸ nz) (lowWord ▸ bits) pathWrite
  obtain ⟨b,second,bk,_,bd,br⟩ := rankStep a (savedPath v m) s hi ax dx
  have sp : word b 4 = word v 4 := congrArg (Value.get 64) (bk.sp.trans ak.sp)
  have ed : (word b 2).setWidth 32 = BitVec.ofNat 32 (prev.rank-t.rank) := by unfold word; rw [bd]; exact dx
  have zero' := (memLoad_memStore_apart_kernel m (word v 3) hiRead.1 apart).trans zero
  obtain ⟨u,third,usp,us,uc,ur,um,ud,uctrl⟩ := shiftMask b (savedPath v m) s hi ed
    (sp ▸ (readable_memStore_iff ..).mpr hiRead) (sp ▸ (writable_memStore_iff ..).mpr hiWrite) (sp ▸ zero')
  rw [sp] at third
  have fourth : ∃ w, (block 3 Fn.trinkle.b3 u (memStore (savedPath v m) (word v 4+8) (0 : BitVec 64)) s).blockStep image =
      .next (block 4 Fn.trinkle.b4 w (memStore (savedPath v m) (word v 4+8) (0 : BitVec 64)) s) ∧ Advanced v w prev.rank mask := by
    rw [Thread.blockStep_enter lookup,Fn.trinkle.b3_eval]
    local_step
    refine ⟨_,rfl,⟨usp.trans (bk.sp.trans ak.sp), ?_,?_,?_,?_,rfl,
      ud.trans (bk.df.trans ak.df),uctrl.trans (bk.ctrl.trans ak.ctrl)⟩⟩
    · change u[3].get 64 = v[3].get 64; rw [us,bk.stepson,ak.stepson]
    · change u[5].get 64 + 1 = _; rw [uc,bk.count,ak.count]; rfl
    · change (word u 12).setWidth 32 = _; unfold word at br rank ⊢; rw [ur,br,ar,rank]
      rw [←BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_lt lt)]
    · change word u 15 = _; rw [um]; unfold word at lowWord ⊢; rw [bk.lowWord,ak.lowWord,lowWord]; exact rest
  obtain ⟨w,step,post⟩ := fourth
  exact ⟨w,(((StepsLe.blockAt lookup first (by decide : max 1 (Fn.trinkle.counts 13).length ≤ 7)).trans
    (StepsLe.blockAt lookup second (by decide : max 1 (Fn.trinkle.counts 15).length ≤ 3))).trans
    (StepsLe.blockAt lookup third (by decide : max 1 (Fn.trinkle.counts 2).length ≤ 12))).trans
    (StepsLe.blockAt lookup step (by decide : max 1 (Fn.trinkle.counts 3).length ≤ 3)),post⟩

end ProvableZdr.Llama2c.Trinkle

