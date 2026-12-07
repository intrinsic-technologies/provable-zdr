import ProvableZdr.Mallocng.Free.SlowCall
import ProvableZdr.Llama2c.Musl.Stdio.ListLock

/-! Unlock the malloc lock after the release helper and test the mapping length. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe SatisfiesWithin KeptBytes)
open ProvableZdr.Llama2c.Musl.Stdio.ListLock

noncomputable abbrev unlockPC := place___libc_free.pc Fn.__libc_free.code 109
noncomputable abbrev unlockedMem (c : Call) (m : KernelData) := memStore m (childSP c) unlockPC

noncomputable def unlockDF : FnSpec KernelData :=
  {unlockSpec with post := fun c o => unlockSpec.post c o ∧ o.values[22] = c.args[22]}

theorem unlockDF_within : SatisfiesWithin image "__unlock" unlockDF (fun _ => 4) := by
  intro c v m hp
  obtain ⟨t,o,entry,run,post⟩ := unlock_within c v m hp
  have eq : v = c.args := hp.1.1
  exact ⟨t,o,entry,run,post,(Direction.helper_df (by simp) entry run).trans (congrArg (fun r : Regs => r[22]) eq)⟩

theorem unlock_run {c : HeapCall} {H W} (v : Regs) (m : KernelData)
    (pre : HeapPre c c.call.args c.call.mem freeScratch none) (code : c.E.code = image.code)
    (kb : KeptBytes c.call.mem m W) (inv : HeapInv c.E m H) (regions : H.regions = c.H.regions)
    (sp : word v 4 = c.call.rsp-40) (lock : word v 12 = mallocLockAddr) :
    let m' := unlockedMem c.call m
    ∃ w, StepsLe image 20 (blk 31 Fn.__libc_free.b31 v m [])
        (if word v 2 = 0 then blk 21 Fn.__libc_free.b21 w m' [] else blk 33 Fn.__libc_free.b33 w m' []) ∧
      HeapInv c.E m' H ∧ word w 3 = word v 2 ∧ word w 5 = word v 0 ∧
      word w 4 = c.call.rsp-40 ∧ ReturnRegs w = ReturnRegs v := by
  dsimp only
  have pushAt : word v 4 - 8 = childSP c.call := by rw [sp,childSP]; bv_omega
  have sub := stack_within pre (k := 48) (n := 8) (by decide) (by decide)
  have wr : Writable image.code m (word v 4 - 8) 8 := by
    rw [pushAt,← code]; exact kb.writable (pre.stack.2.2.sub sub.1 sub.2)
  obtain ⟨a, call, a7, a3, a5, asp, frame⟩ := b31_call v m [] wr
  rw [pushAt] at asp call
  let d : Call := ⟨a,unlockedMem c.call m⟩
  have ret : d.ret = unlockPC := by
    change memLoad _ (word a 4) 64 = _; rw [asp]; exact child_push_return pre kb unlockPC
  have after := child_push_inv pre inv (pre.inj.of_space kb.space) regions unlockPC
  have locks := after.2.1.fields (⟨mallocLockAddr,4,0⟩ : Field) (Ntf.static_mem_fields
    (List.mem_append_right _ (by simp [globalFields])))
  have ready : unlockDF.pre d a d.mem := by
    refine ⟨⟨rfl,rfl⟩, ⟨?_, by rw [ret]; decide +kernel⟩, ?_⟩
    · change Readable d.mem (word a 4) 8; rw [asp]
      exact (kb.trans (KeptBytes.store m (childSP c.call) unlockPC)).readable (pre.stack.2.1.sub sub.1 sub.2)
    · change Readable _ (word a 7) 4 ∧ memLoad _ (word a 7) 32 = 0; rw [a7,lock]; exact locks
  obtain ⟨o,⟨⟨back,store⟩,df⟩,resume⟩ := StepsLe.call unlockDF_within func_free call ready
  have accept : Frame.accepts (some ⟨64,unlockPC⟩) o.tag = true := by rw [back.1,ret]; rfl
  have path := resume _ accept (by rw [Thread.enter_of_func func_free]; rfl)
  have mem : o.store = unlockedMem c.call m := store
  rw [mem] at path
  have three := back.2.2.1.trans a3
  have five := back.2.2.2.1.trans a5
  have osp : word o.values 4 = c.call.rsp - 40 := by
    rw [back.2.1]; change word a 4 + 8 = _; rw [asp,childSP]; bv_omega
  obtain ⟨w,test,w3,w4,w5,fw⟩ := b32_step o.values d.mem []
  rw [three] at test
  have result := And.intro after (And.intro ((congrArg (Value.get 64) w3).trans three)
    (And.intro ((congrArg (Value.get 64) w5).trans five) (And.intro ((congrArg (Value.get 64) w4).trans osp)
    (fw.trans ((returnRegs_of_saved back.2.2 df).trans frame)))))
  refine ⟨w, ?_, result⟩
  by_cases z : word v 2 = 0
  all_goals simp only [z, ↓reduceIte] at test ⊢
  all_goals apply (path.trans (StepsLe.blockAt func_free test (n := 2) (by decide))).mono
  all_goals change (max 1 ((Fn.__libc_free.ir place___libc_free).counts 31).length + (4+1))+2 ≤ 20; decide

end ProvableZdr.Mallocng.Free
