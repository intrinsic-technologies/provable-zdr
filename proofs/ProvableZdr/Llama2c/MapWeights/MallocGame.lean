import ProvableZdr.Llama2c.MapWeights.MallocFrame
import ProvableZdr.Llama2c.MapWeights.Callee
import ProvableZdr.Mallocng.ScratchDepth.MallocContract

namespace ProvableZdr.Llama2c.MapWeights.Allocation
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.memory_map_weights Mallocng
set_option maxRecDepth 16000

/-- The register request at a release site is the exact byte count charged to the heap. -/
theorem requestNat {a v} (size : ReleaseSize a v) : (a.request v).toNat = a.bytes := by
  rw [requestBytes size]
  cases a with
  | embedding => decide
  | descriptor f => cases f <;> decide

/-- Execute any of the ten linked malloc calls. The continuation receives
    the allocation-list equation and actual heap state on both outcomes. -/
theorem mallocGame
    {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (Q : List α → Thread KernelData → Prop)
    (a : Allocation) (v : Regs) (m : KernelData) (s : Frames) (n : Nat)
    (room : Room a v m) (size : ReleaseSize a v) (active : CallsTaskEntry m tid)
    (admits : ∀ w, Args a v w → CalleeAt a v m w → ∃ c : HeapCall, c.call = child a v w m ∧ allocSpec.pre c w (a.pushed v m) ∧
      ∀ o rs H', HeapTrace c.call.mem.current replyRule rs → HeapPost c o H' 720 (some a.bytes) →
        BytesKept c.call.mem o.store c.H.allocs →
        H'.allocs = (if word o.values 0=0 then c.H.allocs else (word o.values 0,a.bytes)::c.H.allocs) →
        (word o.values 0≠0 → Readable o.store (word o.values 0) a.bytes ∧ Writable c.E.code o.store (word o.values 0) a.bytes) →
        CallsTaskEntry o.store tid →
        CallsSegment L tid obs Q n (acc++callsObserved obs rs) (block (a.callLabel+1) a.resumeBody o.values o.store s)) :
    CallsSegment L tid obs Q (16+(callsBudget Img.image "malloc" allocSpec 0+(n+1))) acc
      (block a.callLabel a.callBody v m s) := by
  obtain ⟨w,step,args,callee⟩ := mallocEntryAt room s
  obtain ⟨c,hc,pre,next⟩ := admits w args callee
  have sat := ReadCheckpoint.relax_satisfies (ScratchDepth.malloc_scratch_le replyRule)
  obtain ⟨u,found,game⟩ := Calls.budget sat 0 c w _ (Nat.le_refl _) pre (a.frames s)
  rw [found] at step
  have path := StepsN.of_blockStep (F:=ir π) lookup step
  have entStore := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr found)
  have task : CallsTaskEntry (a.pushed v m) tid := by
    obtain ⟨_,eq⟩ := (pushFrame a v m).eq
    rw [eq]; exact active.of_tasks rfl rfl
  have saved : c.call.ret=a.retPC := hc ▸ savedPC room args
  have bytes : (word c.call.args 7).toNat=a.bytes := by
    rw [hc]
    exact (congrArg BitVec.toNat args.bytes).trans (requestNat size)
  have resumed : CallsSegment L tid obs Q (callsBudget Img.image "malloc" allocSpec 0+(n+1)) acc u := by
    apply Calls.resumeOrStop (game K L tid task.current task.alone α obs acc) (entStore ▸ task)
    · intro o rs post now
      obtain ⟨trace,H',heap,kept,outcome⟩ := post
      change (_ ∧ _) ∨ NewAlloc _ _ _ _ _ _ at outcome
      change HeapPost c o H' 720 (some (word c.call.args 7).toNat) at heap
      rw [bytes] at outcome heap
      have actual : H'.allocs=(if word o.values 0=0 then c.H.allocs else (word o.values 0,a.bytes)::c.H.allocs) ∧
          (word o.values 0≠0 → Readable o.store (word o.values 0) a.bytes ∧ Writable c.E.code o.store (word o.values 0) a.bytes) := by
        rcases outcome with ⟨null,old⟩ | ⟨nz,new_,rd,wr⟩
        · exact ⟨by simpa only [ite_eq_left null] using old,fun h => (h null).elim⟩
        · exact ⟨by simpa only [ite_eq_right nz] using new_,fun _ => ⟨rd,wr⟩⟩
      obtain ⟨live,access⟩ := actual
      have tag := heap.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) saved)
      have ret : Thread.ret Img.image (a.frames s) o = .next (block (a.callLabel+1) a.resumeBody o.values o.store s) := by
        rw [frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
        cases a with
        | embedding => rfl
        | descriptor f => cases f <;> rfl
      exact ⟨_,ret,next o rs H' trace heap kept live access now⟩
    · intro _ _ _ h; exact h.elim
    · intro _ _ _ h; exact h.elim
  have length : max 1 (((ir π).counts a.callLabel).length-0) ≤ 16 := by
    cases a with
    | embedding => decide
    | descriptor f => cases f <;> decide
  have loc (l : ExpiryLocalImage Img.image) := l "memory_map_weights" _ a.callLabel a.callBody lookup
    (show (ir π).blocks a.callLabel=some a.callBody by
      cases a with
      | embedding => rfl
      | descriptor f => cases f <;> rfl)
  exact (CallsInvariant.steps loc path resumed).mono (by
    change max 1 (((ir π).counts a.callLabel).length-0)+_≤_; omega)


end ProvableZdr.Llama2c.MapWeights.Allocation
