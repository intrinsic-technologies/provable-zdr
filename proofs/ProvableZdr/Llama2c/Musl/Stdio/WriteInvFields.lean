import ProvableZdr.Llama2c.Musl.Stdio.WriteReset
import ProvableZdr.Llama2c.Musl.Stdio.InvMemory

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The error normalizer writes only in its stack or TLS ranges. Immediately
before musl resets the FILE, every original FILE field is still readable. -/
theorem Post.beforeReset {a o rs} (post : Post a o rs) (ready : Ready a)
    (apart : ∀ w∈errnoRanges a.caller, Apart a.caller.mem (file a.caller) fileBytes w.1 w.2) :
    ∃ m, Memory.space m=Memory.space a.caller.mem ∧
      (∀ off bits, 0<bits/8 → off+bits/8≤fileBytes → field m (file a.caller) off bits=field a.caller.mem (file a.caller) off bits) ∧
      (o.store=failed a.caller m ∨ o.store=completed a.caller m) := by
  obtain ⟨before,_,id,raw,k,resumed,v,_,cur,phase,_,effect,restore,_,live,back⟩ := post
  obtain ⟨m,fr,_,_,store⟩ := back.store
  let c := a.caller
  have kf := effect.frame
  have prior := phase.memory (phase.current.symm.trans cur)
  have next := restore.memory (kf.1.trans cur)
  have sel : k.currentSpace?=before.external.currentSpace? := by
    simp only [KernelData.currentSpace?,kf.2.2.2.2.2.2,KernelData.space?,kf.2.2.1]
  have hs := next.1.trans (sel.trans prior.1)
  have hb := next.2.trans (kf.2.2.2.2.1.trans prior.2)
  have view := (congrArg (·.getD {}) hs).trans (frame c).space
  have errs := ready.scratch.replyRanges live.sp (congrArg Prod.fst live.controls) hs hb
  refine ⟨m,fr.space.trans view,?_,?_⟩
  · intro off bits nz hi
    have rd := ready.input.access.readAt off (bits/8) hi nz
    apply (fr.load rd.1 ?_).trans ((Musl.memLoad_of_memory hs hb _ _).trans ((frame c).load rd.1 ?_))
    · intro w hw
      exact Apart.of_space' view (ready.input.access.apartFrame (apart w (errs w hw)).symm off (bits/8) hi nz).symm
    · intro w hw; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
      exact (ready.input.access.apartFrame (ready.input.apart q.1) off (bits/8) hi nz).symm
  · rw [store]; split <;> simp

/-- The flags and cursor reset do not touch the descriptor, callbacks, read
window or buffer metadata of the target stream. -/
theorem resetOther {c m k} (f : FileAccess m (file c)) (changed : k=failed c m ∨ k=completed c m)
    (off bits : Nat) (nz : 0<bits/8) (hi : off+bits/8≤fileBytes)
    (flags : 4≤off) (pair : off+bits/8≤32 ∨ 48≤off) (base : off+bits/8≤56 ∨ 64≤off) :
    field k (file c) off bits=field m (file c) off bits := by
  have fr : KeptBytes m k (fileWrites c) := by
    rcases changed with rfl|rfl
    · exact ((KeptBytes.store m (file c) (memLoad m (file c) 32 ||| 32)).trans
        (KeptBytes.store _ (file c+56) (0 : Ptr))).trans (KeptBytes.store _ (file c+32) (0 : BitVec 128))
    · exact ((KeptBytes.refl m [(file c,4)]).trans
        (KeptBytes.store _ (file c+56) (field m (file c) 88 64))).trans (KeptBytes.store _ (file c+32)
        (Towrite.writePair (field m (file c) 96 64+field m (file c) 88 64) (field m (file c) 88 64)))
  apply fr.load (f.readAt off (bits/8) hi nz).1
  intro w hw; simp only [fileWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · simpa using f.apartAt off (bits/8) 0 4 hi (by decide) nz (by decide) (.inr flags)
  · exact f.apartAt off (bits/8) 56 8 hi (by decide) nz (by decide) base
  · exact f.apartAt off (bits/8) 32 16 hi (by decide) nz (by decide) pair

theorem resetFlags {c m k} (f : FileAccess m (file c)) (changed : k=failed c m ∨ k=completed c m) :
    field k (file c) 0 32 &&& ~~~48=field m (file c) 0 32 &&& ~~~48 := by
  let p := file c
  have preserve (src : KernelData) (view : Memory.space src=Memory.space m) (wb : Ptr) (packed : BitVec 128) :
      memLoad (memStore (memStore src (p+56) wb) (p+32) packed) p 32=memLoad src p 32 := by
    apply ((KeptBytes.store src (p+56) wb).trans (KeptBytes.store _ (p+32) packed)).load
      (f.read.sub (Nat.le_refl _) (by dsimp [p]; omega) : Readable m p 4).1
    intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · apply Apart.of_space' view; simpa using f.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · apply Apart.of_space' view; simpa using f.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  unfold field; rw [show file c+BitVec.ofNat 64 0=p by dsimp [p]; bv_omega]
  rcases changed with rfl|rfl
  · unfold failed
    let v := memLoad m p 32 ||| 32
    have flags : Writable code m p 4 := f.write.sub (Nat.le_refl _) (by dsimp [p]; omega)
    have mark := memLoad_memStore_kernel code m p (by decide) (by decide) v flags
    rw [preserve _ (space_memStore ..) 0 0,mark]; unfold v
    rw [BitVec.and_or_distrib_right,show (32 : BitVec 32) &&& ~~~48=0 by decide]; exact BitVec.or_zero
  · rw [completed,preserve _ rfl _ _]

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
