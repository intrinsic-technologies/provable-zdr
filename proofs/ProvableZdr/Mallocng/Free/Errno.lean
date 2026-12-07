import ProvableZdr.Mallocng.Free.Routes

/-! Before unmapping, obtain and save the caller's errno. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe KeptBytes)

noncomputable abbrev errnoPC := place___libc_free.pc Fn.__libc_free.code 112
noncomputable abbrev unmapPC := place___libc_free.pc Fn.__libc_free.code 117

theorem released_push {c : HeapCall} {g s mi H v m} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (ready : Released c g s mi H v m) (pc : BitVec 64) :
    Released c g s mi H v (memStore m (childSP c.call) pc) := by
  obtain ⟨W,kb,pure⟩ := ready.frame
  have push := KeptBytes.store m (childSP c.call) pc
  have deep := push_deep pre g
  refine {ready with inv := child_push_inv pre ready.inv (pre.inj.of_space kb.space) ready.rel.keeps.regions pc,
                     frame := ⟨_,kb.trans push,?_⟩,
                     saved := ready.saved.of_kept push (pre.inj.of_space kb.space) ?_,
                     mappedFrame := ?_}
  · intro a ha; rcases List.mem_append.mp ha with w | w
    · exact pure a w
    · obtain rfl := List.mem_singleton.mp w; exact deep_pure pre deep
  · intro k hk a ha; obtain rfl := List.mem_singleton.mp ha; exact deep_saved pre (boundaryApart pre) hk deep
  · intro mapped
    obtain ⟨W,before,small⟩ := ready.mappedFrame mapped
    refine ⟨_,before.trans push,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with prev | last
    · exact small a prev
    · obtain rfl := List.mem_singleton.mp last
      exact mapped_deep_write pre mapped deep

theorem released_errno {c : HeapCall} {g s mi H v m} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (ready : Released c g s mi H v m) : ErrnoOk c.E m c.tp := by
  obtain ⟨W,kb,pure⟩ := ready.frame
  exact pre.errno.of_kept kb pre.inj (fun w hw => ⟨(pure_writable pre (pure w hw)).1,
    pure_tls pre (boundaryApart pre) (pure w hw)⟩)

theorem release_push_room {c : HeapCall} {m W} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (kb : KeptBytes c.call.mem m W) :
    Readable m (childSP c.call) 8 ∧ Writable image.code m (childSP c.call) 8 := by
  have sub := stack_within pre (k := 48) (n := 8) (by decide) (by decide)
  rw [← pre.code]
  exact ⟨kb.readable (pre.stack.2.1.sub sub.1 sub.2), kb.writable (pre.stack.2.2.sub sub.1 sub.2)⟩

theorem errno_call {c : HeapCall} {g s mi H v m} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    (ready : Released c g s mi H v m) :
    let z := memStore m (childSP c.call) errnoPC
    ∃ w, StepsLe image 10 (blk 33 Fn.__libc_free.b33 v m []) (blk 34 Fn.__libc_free.b34 w z []) ∧
      Released c g s mi H w z ∧ word w 0 = errnoAddr c.tp := by
  dsimp only
  obtain ⟨W,kb,pure⟩ := ready.frame
  have atPush : word v 4 - 8 = childSP c.call := by rw [ready.sp,childSP]; bv_omega
  obtain ⟨a,call,a3,a5,asp,fr⟩ := b33_call v m [] (atPush ▸ (release_push_room pre kb).2)
  rw [atPush] at call asp
  let z := memStore m (childSP c.call) errnoPC
  have updated := released_push pre ready errnoPC
  have err := released_errno pre updated
  have af := fr.trans ready.regs
  have fs : word a 53 = c.tp := (congrArg (fun q => q.2.2.1.1) af).trans pre.fs
  have ret := child_push_return pre kb errnoPC
  have prep : Musl.errnoLocationSpec.pre (a,z) a z := by
    refine ⟨rfl,rfl,?_,?_,?_⟩
    · change Readable z (word a 53) 8; rw [fs]; exact err.1
    · change Readable z (word a 4) 8; rw [asp]; exact (KeptBytes.store m _ errnoPC).readable (release_push_room pre kb).1
    · change (memLoad z (word a 4) 64).toNat < _; rw [asp,ret]; decide +kernel
  obtain ⟨o,⟨ax,sp,pass,tag,mem⟩,resume⟩ := StepsLe.call ProvableZdr.Llama2c.Musl.Mman.errno_within func_free call prep
  have accept : Frame.accepts (some ⟨64,errnoPC⟩) o.tag = true := by
    rw [tag]; change Frame.accepts _ (some ⟨64,memLoad z (word a 4) 64⟩) = true; rw [asp,ret]; rfl
  have path := resume _ accept (by rw [Thread.enter_of_func func_free]; rfl)
  have store : o.store = z := mem
  rw [store] at path
  have kept (i : Nat) (hi : i < Reg.count) (nz : i ≠ 0) (n4 : i ≠ 4) : o.values[i] = a[i] :=
    pass.get i hi (by simp [nz,n4])
  refine ⟨o.values,path.mono (by change max 1 ((Fn.__libc_free.ir place___libc_free).counts 33).length + (3+1) ≤ 10; decide),
    {updated with ptr := (congrArg (Value.get 64) ((kept 5 (by decide) (by decide) (by decide)).trans a5)).trans ready.ptr,
                  len := (congrArg (Value.get 64) ((kept 3 (by decide) (by decide) (by decide)).trans a3)).trans ready.len,
                  sp := ?_, regs := ?_},?_⟩
  · change o.values[4].get 64 = _; rw [sp]; change word a 4 + 8 = _; rw [asp,childSP]; bv_omega
  · apply Eq.trans _ af; simp only [ReturnRegs,ProvableZdr.Llama2c.savedControls,word,kept 14 (by decide) (by decide) (by decide),
      kept 15 (by decide) (by decide) (by decide),kept 22 (by decide) (by decide) (by decide),
      kept 53 (by decide) (by decide) (by decide),kept 39 (by decide) (by decide) (by decide)]
  · change o.values[0].get 64 = _; rw [ax]
    change memLoad z (word a 53) 64 + 0x34 = _; rw [fs,err.2.1]; rfl

end ProvableZdr.Mallocng.Free
