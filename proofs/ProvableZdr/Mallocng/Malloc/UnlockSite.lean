import ProvableZdr.Mallocng.Malloc.Stride
import ProvableZdr.Mallocng.Free.Unlock

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call CalleeSavedKept NumDisjoint AllInjective KeptBytes StepsLe)

noncomputable abbrev unlockPC := place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 191

theorem b48_unlock (v : Regs) (m : KernelData) (st : List (Frame KernelData))
    (push : Writable image.code m (word v 4-8) 8) :
    ∃ w, (blk 48 Fn.__libc_malloc_impl.b48 v m st).blockStep image =
      .ofOption (Thread.enterFn image "__unlock" w (memStore m (word v 4-8) unlockPC)
        (.call "__libc_malloc_impl" 49 (some ⟨64,unlockPC⟩) :: st)) ∧
      word w 7 = word v 14 ∧ word w 4 = word v 4-8 ∧ CalleeSavedKept v w ∧ w[22] = v[22] := by
  simp only [word] at push
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b48_eval]
  simp only [push,↓reduceIte]
  exact ⟨_,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

/-- The success edge releases the allocator lock and preserves the selected
index, request and group. The call pushes its return PC below the current frame. -/
theorem unlock_run {E H m} (v : Regs) (inv : HeapInv E m H) (inj : AllInjective m)
    (lock : word v 14 = mallocLockAddr) (read : Readable m (word v 4-8) 8)
    (wr : Writable image.code m (word v 4-8) 8)
    (apart : ∀ f ∈ H.fields, NumDisjoint f.range (word v 4-8,8)) :
    let z := memStore m (word v 4-8) unlockPC
    ∃ w, StepsLe image 12 (blk 48 Fn.__libc_malloc_impl.b48 v m []) (blk 49 Fn.__libc_malloc_impl.b49 w z []) ∧
      HeapInv E z H ∧ CalleeSavedKept v w ∧ word w 4 = word v 4 ∧ w[22] = v[22] := by
  dsimp only
  let z := memStore m (word v 4-8) unlockPC
  have kb := KeptBytes.store m (word v 4-8) unlockPC
  have after : HeapInv E z H := ⟨inv.1,inv.2.1.frame inj kb (by
    intro x hx; obtain rfl := List.mem_singleton.mp hx; exact ⟨wr.1,apart⟩),inv.2.2.of_kept kb⟩
  obtain ⟨a,call,a7,asp,callee,df⟩ := b48_unlock v m [] wr
  let d : Call := ⟨a,z⟩
  have ret : d.ret = unlockPC := by
    change memLoad z (word a 4) 64 = _; rw [asp]
    exact memLoad_memStore_kernel image.code m _ (by decide) (by decide) _ wr
  have ready : Free.unlockDF.pre d a z := by
    refine ⟨⟨rfl,rfl⟩,⟨?_,by rw [ret]; decide +kernel⟩,?_⟩
    · change Readable z (word a 4) 8; rw [asp]; exact kb.readable read
    · change Readable z (word a 7) 4 ∧ memLoad z (word a 7) 32=0
      rw [a7,lock]
      exact after.2.1.fields (⟨mallocLockAddr,4,0⟩ : Field) (Ntf.static_mem_fields
        (List.mem_append_right _ (by simp [globalFields])))
  obtain ⟨o,⟨⟨back,store⟩,dir⟩,resume⟩ := StepsLe.call Free.unlockDF_within func_malloc call ready
  have accept : Frame.accepts (some ⟨64,unlockPC⟩) o.tag = true := by rw [back.1,ret]; rfl
  have path := resume _ accept (by rw [Thread.enter_of_func func_malloc]; rfl)
  change o.store=z at store; rw [store] at path
  refine ⟨_,path.mono (by change (max 1 ((Fn.__libc_malloc_impl.ir place___libc_malloc_impl).counts 48).length + (4+1)) ≤ 12; decide),
    after,callee.trans back.2.2,?_,dir.trans df⟩
  rw [back.2.1]; change word a 4+8 = _; rw [asp]; bv_omega

end ProvableZdr.Mallocng.Malloc
