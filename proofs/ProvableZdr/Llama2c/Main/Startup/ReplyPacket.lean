import ProvableZdr.Llama2c.Basic.Contracts
import LinuxUserProofs.VM.PendingCall

namespace ProvableZdr.Llama2c.Main.Startup
open X86 LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls Spec.Llama2c

/-- Match a recorded reply to the kernel's pending task, number and raw
    arguments. The caller proves the frozen allowlist row for those arguments. -/
theorem replyOfMadeCall {s : KernelState} {n : BitVec 64} {P : RawArguments → Prop}
    (made : MadeCall s n P) (args : ∀ a, P a → ttyArgsOk n.toNat a=true)
    (answers : List Answer) (path : ∀ a, P a → n.toNat=SYS_open → OpenPathOk s a.arg1) :
    replyRule (s,.reply answers) := by
  intro pair member
  change pair∈((Ladder.completedSyscall Spec.P s answers).map (s,·)).toList at member
  obtain ⟨call,found,hp⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp member)
  subst pair
  obtain ⟨tid,ref,foundRef,num,valid⟩ := made
  have task : s.external.task? tid=some ref.task := TaskAt.lookup ref.toTaskAt
  have phase : ∃ e, ref.task.phase=.syscall e := by
    have yes := ref.pending
    change ref.task.phase.syscallEntry?.isSome=true at yes
    cases ph : ref.task.phase <;> simp [ph,LinuxUser.Task.Phase.syscallEntry?] at yes ⊢
  obtain ⟨e,he⟩ := phase
  obtain ⟨other,same,_,entry⟩ := pendingSyscall?_of ref.selected task he
  rw [foundRef] at same
  cases same
  rw [entry] at num valid
  have number : (e.context.get .rax &&& 0xffffffff).toNat=n.toNat := congrArg BitVec.toNat ((syscallNumber_eq _).symm.trans num)
  have fields : call.tid=tid ∧ call.number=n.toNat ∧ call.arguments=Engine.syscallArguments e.context := by
    simp only [Ladder.completedSyscall,ref.selected,Option.bind_eq_bind,Option.bind_some,task,he] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> simp only [Option.bind_none,Option.pure_def,Option.some.injEq,
      reduceCtorEq] at found
    all_goals first | contradiction | (subst call; exact ⟨rfl,number,rfl⟩)
  refine ⟨fields.1 ▸ ref.selected,rfl,?_,?_⟩
  · change ttyArgsOk call.number call.arguments=true
    rw [fields.2.1,fields.2.2]; exact args _ valid
  · intro open_
    change OpenPathOk s call.arguments.arg1
    rw [fields.2.2]
    exact path _ valid (fields.2.1 ▸ open_)

end ProvableZdr.Llama2c.Main.Startup
