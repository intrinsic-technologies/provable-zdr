import ProvableZdr.Mallocng.Malloc.Entry
import ProvableZdr.Llama2c.Musl.Mman.Errno
import ProvableZdr.Llama2c.Img.Evals197

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call savedControls StepsLe ExecWithin KeptBytes NumDisjoint)
open ProvableZdr.Llama2c.StackWords
open AllocSlot (saved spills SavedWords)

noncomputable abbrev errnoPC := place___libc_malloc_impl.pc Fn.__libc_malloc_impl.code 97

noncomputable def errnoPush (c : Call) := memStore (saved c) (c.rsp-80) errnoPC

theorem b21_errno (v : Regs) (m : KernelData) (wr : Writable image.code m (word v 4-8) 8) :
    ∃ u, (blk 21 Fn.__libc_malloc_impl.b21 v m []).blockStep image=.ofOption (Thread.enterFn image "__errno_location" u
      (memStore m (word v 4-8) errnoPC) [.call "__libc_malloc_impl" 22 (some ⟨64,errnoPC⟩)]) ∧
      word u 4=word v 4-8 ∧ savedControls u=savedControls v ∧ u[22]=v[22] := by
  unfold word at wr
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b21_eval,ite_eq_left wr]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem b22_enomem (v : Regs) (m : KernelData) (wr : Writable image.code m (word v 0) 4) :
    ∃ w, (blk 22 Fn.__libc_malloc_impl.b22 v m []).blockStep image =
      .next (blk 23 Fn.__libc_malloc_impl.b23 w (memStore m (word v 0) (12:BitVec 32)) []) ∧
      word w 4=word v 4 ∧ savedControls w=savedControls v ∧ w[22]=v[22] := by
  unfold word at wr
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b22_eval,ite_eq_left wr]
  refine ⟨?_,?jump,?_,?_,?_⟩
  case jump => malloc_jump
  all_goals rfl

theorem b23_null (v : Regs) (m : KernelData) : ∃ w,
    (blk 23 Fn.__libc_malloc_impl.b23 v m []).blockStep image=.next (blk 70 Fn.__libc_malloc_impl.b70 w m []) ∧
    word w 0=0 ∧ word w 4=word v 4 ∧ savedControls w=savedControls v ∧ w[22]=v[22] := by
  rw [Thread.blockStep_enter func_malloc,Fn.__libc_malloc_impl.b23_eval]
  refine ⟨?_,?jump,?_,?_,?_,?_⟩
  case jump => malloc_jump
  all_goals rfl

/-- The return-PC push and the six saved words are all below the caller's stack. -/
theorem errnoPush_frame {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) :
    ∃ W, KeptBytes c.call.mem (errnoPush c.call) W ∧
      ∀ w∈W, Within w (scratchBase c,stackScratch) := by
  have k := (save_kept c.call (spills c.call) c.call.mem).trans (KeptBytes.store (saved c.call) (c.call.rsp-80) errnoPC)
  refine ⟨_,k,?_⟩
  intro w hw
  rcases List.mem_append.mp hw with spill | push
  · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp spill
    have nz : p.1.val≠0 := fun eq => AllocSlot.spill_positive hp' (Fin.ext eq)
    have bound := p.1.isLt
    exact stack_within hp (by omega) (by unfold stackScratch; omega)
  · obtain rfl := List.mem_singleton.mp push
    exact stack_within (i:=80) hp (by decide) (by decide)

/-- The overflow path calls errno_location and returns to the ENOMEM store.
The loader-provided thread pointer is still present after the seven pushes. -/
theorem get_errno {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem) (v : Regs)
    (sp : word v 4=c.call.rsp-72) (ctl : savedControls v=savedControls c.call.args) (df : v[22]=c.call.args[22]) :
    ∃ w, StepsLe image 8 (blk 21 Fn.__libc_malloc_impl.b21 v (saved c.call) [])
      (blk 22 Fn.__libc_malloc_impl.b22 w (errnoPush c.call) []) ∧
      word w 0=errnoAddr c.tp ∧ word w 4=c.call.rsp-72 ∧ savedControls w=savedControls c.call.args ∧ w[22]=c.call.args[22] := by
  have sub := stack_within (i:=80) (n:=8) hp (by decide) (by decide)
  have write : Writable image.code c.call.mem (c.call.rsp-80) 8 := hp.code ▸ hp.stack.2.2.sub sub.1 sub.2
  have read : Readable c.call.mem (c.call.rsp-80) 8 := hp.stack.2.1.sub sub.1 sub.2
  have stackWr := (save_kept c.call (spills c.call) c.call.mem).writable write
  have next : word v 4-8=c.call.rsp-80 := by rw [sp]; bv_omega
  obtain ⟨u,call,usp,uctl,udf⟩ := b21_errno v (saved c.call) (next ▸ stackWr)
  rw [next] at call usp
  let m := errnoPush c.call
  have ret : memLoad m (c.call.rsp-80) 64=errnoPC := memLoad_memStore_kernel image.code _ _ (by decide) (by decide) _ stackWr
  obtain ⟨W,kb,foot⟩ := errnoPush_frame hp
  have err := hp.errno.of_kept kb hp.inj (fun w hw => by
    have sub := foot w hw
    exact ⟨Nat.le_trans sub.2 hp.stack.2.1.1,NumDisjoint.within (s:=(scratchBase c,stackScratch+8)) ⟨Nat.le_refl _,Nat.le_refl _⟩
      ⟨sub.1,by have := sub.2; dsimp only at *; omega⟩ hp.tlsApart.1⟩)
  have fs : word u 53=c.tp := (congrArg Prod.fst (uctl.trans ctl)).trans hp.fs
  have prep : Musl.errnoLocationSpec.pre (u,m) u m := by
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · change Readable m (word u 53) 8; rw [fs]; exact err.1
    · change Readable m (word u 4) 8; rw [usp]; exact kb.readable read
    · change (memLoad m (word u 4) 64).toNat < _; rw [usp,ret]; decide +kernel
  obtain ⟨o,⟨ax,top,pass,tag,store⟩,resume⟩ := StepsLe.call ProvableZdr.Llama2c.Musl.Mman.errno_within func_malloc call prep
  have accept : Frame.accepts (some ⟨64,errnoPC⟩) o.tag=true := by
    rw [tag]; change Frame.accepts _ (some ⟨64,memLoad m (word u 4) 64⟩)=true; rw [usp,ret]; rfl
  have path := resume _ accept (by rw [Thread.enter_of_func func_malloc]; rfl)
  change o.store=m at store; rw [store] at path
  have kept (i : Nat) (hi:i<Reg.count) (h0 : i≠0) (h4 : i≠4) := pass.get i hi (by simp [h0,h4])
  refine ⟨_,path.mono (by change 1+(3+1)≤8; decide),?_,?_,?_,?_⟩
  · change o.values[0].get 64=_; rw [ax]; change memLoad m (word u 53) 64+0x34=_; rw [fs,err.2.1]; rfl
  · change o.values[4].get 64=_; rw [top]; change word u 4+8=_; rw [usp]; bv_omega
  · apply Eq.trans _ (uctl.trans ctl)
    simp only [savedControls,kept 53 (by decide) (by decide) (by decide),kept 39 (by decide) (by decide) (by decide)]
  · exact (kept 22 (by decide) (by decide) (by decide)).trans (udf.trans df)

end ProvableZdr.Mallocng.Malloc
