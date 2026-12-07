import ProvableZdr.Mallocng.Public.Contract
import ProvableZdr.Llama2c.RunState.Contract
import ProvableZdr.Llama2c.RunState.Machine.Finish

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs
open LinuxUserProofs.VM Mallocng Img.Fn.malloc_run_state

/-- The native wrapper executes all sixteen public calloc invocations before it
    tests their returned pointers. Its normal RET admits every actual expiry. -/
theorem nativeContract (messageCost : Nat)
    (malloc : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule)) :
    SatisfiesCalls Img.image "malloc_run_state" (spec messageCost) := by
  intro _
  refine ⟨10 + walkCostWith (finishCost messageCost) Field.all.length,?_⟩
  intro p v m _ pre stack
  obtain ⟨⟨rfl,rfl⟩,entry,room,message⟩ := pre
  refine ⟨_,RunState.enter p.call stack,?_⟩
  intro K L tid current alone α obs base
  obtain rfl := Option.some.inj (current.symm.trans entry.task)
  have config := entry.config 0 4096 (by decide)
  have zero : word p.call.args 6 + BitVec.ofNat 64 0 = word p.call.args 6 := by bv_omega
  rw [zero] at config
  obtain ⟨w,⟨k,bound,path⟩,started⟩ := prologue p.call stack entry.saves config
  have task : CallsTaskEntry (saved p.call) p.tid := by
    obtain ⟨_,eq⟩ := (StackWords.save_kept p.call (savedWords p.call) p.call.mem).eq
    unfold saved
    rw [eq]
    exact (show CallsTaskEntry p.call.mem p.tid from ⟨current,alone⟩).of_tasks rfl rfl
  have body := walkFields (L := L) (p := Constructor.plan p) (s := stack) (obs := obs) (base := base)
    (endCost := finishCost messageCost) (Q := CallsEnd (K := K) Img.image (spec messageCost) p stack p.tid obs base)
    malloc (Constructor.allocation entry room)
    (fun _ _ _ _ held order safe _ active => finish entry message held.1 held.2 order safe active)
    RunState.route (g := []) ⟨entry.start started,.start started⟩ rfl (by intro _ h; contradiction) rfl task
  have full := (CallsInvariant.steps (fun loc => loc "malloc_run_state" _ 0 _ lookup rfl) path body).mono
    (Nat.add_le_add_right bound _)
  simpa only [Constructor.plan,observations,callsObserved,List.flatMap_nil,List.append_nil] using full

theorem linkedNative (messageCost : Nat) :
    SatisfiesCalls Img.image "malloc_run_state" (spec messageCost) :=
  nativeContract messageCost (Malloc.Public.malloc_satisfies replyRule)

end ProvableZdr.Llama2c.RunState.Machine
