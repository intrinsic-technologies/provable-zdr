import ProvableZdr.Llama2c.RunState.LastSites
import ProvableZdr.Llama2c.RunState.HeapSite
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Mallocng.Calloc.Contract

namespace ProvableZdr.Llama2c.RunState.Field
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state Mallocng
set_option maxRecDepth 16000

abbrev allocSpec := ReadCheckpoint.relax (callocSpec replyRule)

/-- Execute any of the sixteen linked calls. The continuation receives
    the allocation-list equation and actual heap state on both outcomes. -/
theorem callocGame (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (acc : List α) (Q : List α → Thread KernelData → Prop)
    (f : Field) (v : Regs) (m : KernelData) (s : Frames) (n : Nat)
    (room : Room v m) (input : Input f v m) (active : CallsTaskEntry m tid)
    (admits : ∀ w, Args f v w → ∃ c : HeapCall, c.call = child f v w m ∧ allocSpec.pre c w (f.pushed v m) ∧
      ∀ o rs H', HeapTrace c.call.mem.current replyRule rs → HeapPost c o H' callocScratch (some ((word c.call.args 7).toNat * (word c.call.args 6).toNat)) →
        BytesKept c.call.mem o.store c.H.allocs →
        H'.allocs = (if word o.values 0=0 then c.H.allocs else (word o.values 0,f.bytes)::c.H.allocs) →
        (word o.values 0≠0 → Readable o.store (word o.values 0) f.bytes ∧ Writable c.E.code o.store (word o.values 0) f.bytes) →
        CallsTaskEntry o.store tid →
        CallsSegment L tid obs Q n (acc++callsObserved obs rs) (block (f.label+1) f.afterBody o.values o.store s)) :
    CallsSegment L tid obs Q (10+(callsBudget Img.image "calloc" allocSpec 0+(n+1))) acc
      (block f.label f.body v m s) := by
  obtain ⟨w,step,args⟩ := enter f v m s room input
  obtain ⟨c,hc,pre,next⟩ := admits w args
  have sat := ReadCheckpoint.relax_satisfies (Calloc.calloc_satisfies mallocA)
  obtain ⟨u,found,game⟩ := Calls.budget sat 0 c w _ (Nat.le_refl _) pre (f.frames s)
  rw [found] at step
  have path := StepsN.of_blockStep (F:=ir π) lookup step
  have entStore := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr found)
  have task : CallsTaskEntry (f.pushed v m) tid := by
    obtain ⟨_,eq⟩ := (pushFrame f v m).eq
    rw [eq]; exact active.of_tasks rfl rfl
  have saved : c.call.ret=f.pc := hc ▸ childRet args room
  have count : (word c.call.args 7).toNat = f.elements := by
    rw [hc]; change (word w 7).toNat=f.elements; rw [args.count]; cases f <;> decide
  have width : (word c.call.args 6).toNat = f.width := by
    rw [hc]; change (word w 6).toNat=f.width; rw [args.size]; cases f <;> decide
  have resumed : CallsSegment L tid obs Q (callsBudget Img.image "calloc" allocSpec 0+(n+1)) acc u := by
    apply Calls.resumeOrStop (game K L tid task.current task.alone α obs acc) (entStore ▸ task)
    · intro o rs post now
      obtain ⟨trace,H',heap,kept,live,access⟩ := callocResult post count width
      have tag := heap.returns.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) saved)
      have ret : Thread.ret Img.image (f.frames s) o = .next (block (f.label+1) f.afterBody o.values o.store s) := by
        rw [frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func lookup]
        cases f <;> rfl
      exact ⟨_,ret,next o rs H' trace heap kept live access now⟩
    · intro _ _ _ h; exact h.elim
    · intro _ _ _ h; exact h.elim
  have length : max 1 (((ir π).counts f.label).length-0) ≤ 10 := by cases f <;> decide
  have loc (l : ExpiryLocalImage Img.image) := l "malloc_run_state" _ f.label f.body lookup
    (show (ir π).blocks f.label=some f.body by cases f <;> rfl)
  exact (CallsInvariant.steps loc path resumed).mono (by
    change max 1 (((ir π).counts f.label).length-0)+_≤_; omega)

end ProvableZdr.Llama2c.RunState.Field
