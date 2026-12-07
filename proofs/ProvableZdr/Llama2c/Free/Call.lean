import ProvableZdr.Llama2c.Free.Sites
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Mallocng.Free.Public
import ProvableZdr.Llama2c.Basic.Contracts

namespace ProvableZdr.Llama2c.Free
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

abbrev callee := ReadCheckpoint.relax (freeSpec replyRule)

theorem Owner.present (k : Owner) (i : Nat) (hi : i<16) : k.func.blocks i=some (k.body i) := by
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  cases k <;> rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem short (k : Owner) (i : Nat) (valid : i<k.calls) : max 1 ((k.func.counts i).length-0)≤4 := by
  have hi : i<15 := by cases k <;> simp only [Owner.calls] at valid <;> omega
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  cases k <;> rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | contradiction

theorem pushedFrame (k : Owner) (i : Nat) (v : Regs) (m : KernelData) :
    KeptBytes m (k.pushed i v m) ((if i=0 then [(word v 4-8,8)] else [])++[(pushSP i v,8)]) := by
  by_cases first : i=0
  · subst i; exact (KeptBytes.store ..).trans (KeptBytes.store ..)
  · simp only [Owner.pushed,saved,ite_eq_right first,List.nil_append]; exact KeptBytes.store ..

private theorem retPC {k i v w m} (room : Room k i v m) (args : Args k i v m w) :
    (⟨w,k.pushed i v m⟩ : Call).ret=k.pc i := by
  have wr : Writable Img.image.code (saved i v m) (pushSP i v) 8 := by
    by_cases first : i=0
    · subst i; exact (KeptBytes.store ..).writable room.push
    · simpa only [saved,ite_eq_right first] using room.push
  change memLoad (memStore _ (pushSP i v) (k.pc i)) (word w 4) 64=_
  rw [args.sp]; exact memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ wr

/-- Apply A's proved free row at either cleanup routine's actual call.
    The continuation receives the exact filtered allocation list and all
    surviving allocation bytes on every accepted allocator reply. -/
theorem game {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (Q : List α → Thread KernelData → Prop)
    (k : Owner) (i : Nat) (valid : i<k.calls) (v : Regs) (m : KernelData) (s : Frames) (n : Nat)
    (room : Room k i v m) (active : CallsTaskEntry m tid)
    (admits : ∀ w, Args k i v m w → ∃ c : HeapCall, c.call=⟨w,k.pushed i v m⟩ ∧
      callee.pre c w (k.pushed i v m) ∧ ∀ o rs H', HeapTrace c.call.mem.current replyRule rs →
      HeapPost c o H' freeScratch none → H'.allocs=c.H.allocs.filter (·.1 != memLoad (saved i v m) (k.addr i v) 64) →
      BytesKept c.call.mem o.store H'.allocs → CallsTaskEntry o.store tid →
      CallsSegment L tid obs Q n (acc++callsObserved obs rs) (k.block (i+1) o.values o.store s)) :
    CallsSegment L tid obs Q (4+(callsBudget Img.image "free" callee 0+(n+1))) acc (k.block i v m s) := by
  obtain ⟨w,step,args⟩ := enter k i valid v m s room
  obtain ⟨c,hc,pre,next⟩ := admits w args
  have sat := ReadCheckpoint.relax_satisfies (public_free_satisfies replyRule)
  obtain ⟨u,found,run⟩ := Calls.budget sat 0 c w _ (Nat.le_refl _) pre (k.frames i s)
  rw [found] at step
  have path := StepsN.of_blockStep (F:=k.func) k.lookup step
  have entStore := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr found)
  have task : CallsTaskEntry (k.pushed i v m) tid := by
    obtain ⟨_,eq⟩ := (pushedFrame k i v m).eq
    rw [eq]; exact active.of_tasks rfl rfl
  have pc : c.call.ret=k.pc i := hc ▸ retPC room args
  have value : word c.call.args 7=memLoad (saved i v m) (k.addr i v) 64 := hc ▸ args.ptr
  have length : k.calls≤15 := by cases k <;> decide
  have nested : CallsSegment L tid obs Q (callsBudget Img.image "free" callee 0+(n+1)) acc u := by
    apply Calls.resumeOrStop (run K L tid task.current task.alone α obs acc) (entStore ▸ task)
    · rintro o rs ⟨trace,H',post,removed,kept⟩ now
      have tag := post.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) pc)
      have ret : Thread.ret Img.image (k.frames i s) o=.next (k.block (i+1) o.values o.store s) := by
        rw [Owner.frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func k.lookup,k.present _ (by omega)]
        rfl
      rw [value] at removed
      exact ⟨_,ret,next o rs H' trace post removed kept now⟩
    · intro _ _ _ h; exact h.elim
    · intro _ _ _ h; exact h.elim
  have loc (l : ExpiryLocalImage Img.image) := l k.symbol _ i (k.body i) k.lookup (k.present i (by omega))
  exact (CallsInvariant.steps loc path nested).mono (Nat.add_le_add_right (short k i valid) _)

end ProvableZdr.Llama2c.Free
