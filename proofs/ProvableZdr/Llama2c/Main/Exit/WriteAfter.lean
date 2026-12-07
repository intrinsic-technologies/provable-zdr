import ProvableZdr.Llama2c.Main.Exit.AcceptedWrite
import ProvableZdr.Llama2c.Musl.Stdio.WriteScratch

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Musl.Stdio Musl.Stdio.WriteRequest Img

/-- The actual return register of an accepted pipe flush is the transferred
count or a musl error. The iovec spills are still in the selected address space. -/
theorem FlushReturned.registers {l s t e as c} (pending : PendingPipe l s e)
    (result : FlushReturned l s t e as (byteCount c)) :
    (Musl.ErrorResult (reg t .rax) ∨ reg t .rax = buffered c + count c) ∧
    t.external.currentSpace? = s.external.currentSpace? ∧ t.external.backing = s.external.backing := by
  obtain ⟨raw,k,task,found,value,store,rfl,_⟩ := result
  have ax : reg (returned s e raw (k.setTask l.tid {task with phase := .user})) .rax = raw := by
    change (Vector.set e.context.GPR (0 : Nat) raw (by decide))[0]'(by decide : 0 < 32) = raw
    simp
  rw [ax]
  constructor
  · rcases value with rfl | rfl | rfl | rfl
    · exact .inr (remainingWord c)
    all_goals exact .inl (Musl.errorResult_result _)
  · change (k.setTask l.tid {task with phase := .user}).currentSpace? = _ ∧ _ = _
    rcases store with rfl | ⟨q,rfl⟩ <;>
      exact ⟨currentSpace_setTask _ l.tid task _ pending.1 found rfl,rfl⟩

/-- After an accepted stdout writev, musl follows its actual result-dependent
normalizer and FILE stores, restores the caller ABI, and returns zero for a flush. -/
theorem flushCallbackReturnOfMemory {l s t e as c fd v} (pending : PendingPipe l s e)
    (result : FlushReturned l s t e as (byteCount c)) (spaceBefore : s.external.currentSpace? = (prepared c).currentSpace?)
    (backBefore : s.external.backing = (prepared c).backing)
    (input : Input c fd) (scratch : Scratch c) (retLow : c.ret.toNat < Memory.userLimit)
    (live : Loop c (iovAddr c) (iovCount c) (buffered c+count c) v) (ax : word v 0 = reg t .rax)
    (bounded : byteCount c ≤ 1024) (empty : count c = 0) :
    ∃ o, ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 v t.external []) o ∧
      Returned c v t.external o ∧ word o.values 0 = 0 := by
  obtain ⟨shape,space,backing⟩ := result.registers pending
  have hs := space.trans spaceBefore
  have hb := backing.trans backBefore
  obtain ⟨room,apart⟩ := scratch.resume input live.sp (congrArg Prod.fst live.controls) hs hb
  obtain ⟨o,walk,returned_⟩ := WriteRequest.after live (ax ▸ shape)
    (Nat.le_trans bounded (by decide)) room (ResumeFrame.ofPrepared input retLow hs hb) apart
  exact ⟨o,walk,returned_,by rw [returned_.result,empty]; simp⟩

theorem flushCallbackReturn {l s t e as c fd v} (pending : PendingPipe l s e)
    (result : FlushReturned l s t e as (byteCount c)) (phase : PhaseChanged (prepared c) s.external l.tid)
    (input : Input c fd) (scratch : Scratch c) (retLow : c.ret.toNat < Memory.userLimit)
    (live : Loop c (iovAddr c) (iovCount c) (buffered c+count c) v) (ax : word v 0 = reg t .rax)
    (bounded : byteCount c ≤ 1024) (empty : count c = 0) :
    ∃ o, ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 v t.external []) o ∧
      Returned c v t.external o ∧ word o.values 0 = 0 := by
  have before := phase.memory (phase.current.symm.trans pending.1)
  exact flushCallbackReturnOfMemory pending result before.1 before.2 input scratch retLow live ax bounded empty

end ProvableZdr.Llama2c.Main.Exit
