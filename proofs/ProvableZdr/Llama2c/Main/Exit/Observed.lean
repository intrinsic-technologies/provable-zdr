import ProvableZdr.Llama2c.Musl.Fn.ExitRaw
import ProvableZdr.Llama2c.Img.Instrs
import ProvableZdr.Llama2c.Game.Entry

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition

/-- Every recorded reply at the pending exit_group uses the full machine
argument. The normal exit reaches this site with RDI equal to zero. -/
theorem exitCallsOfStatus {x : State Img.image} {tid f site cont stack regs}
    (hp : PendingCall x tid f site cont stack regs)
    (num : callNumber regs = Syscalls.ExitGroup.number) (allowed : (callArguments regs).arg1 = 0 ∨ (callArguments regs).arg1 = 1)
    (answers : List Syscalls.Answer) : ∀ p ∈ Composition.callAt x.machine (.reply answers), CallOk tid p.1 p.2 := by
  intro p mem
  obtain ⟨c, found, pair⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  subst p
  obtain ⟨task, entry, selected, phase, number, args, _⟩ := hp.entry
  have nr : (entry.context.get .rax &&& 0xffffffff).toNat = SYS_exit_group :=
    congrArg BitVec.toNat (number.trans num)
  have fields : c.tid = tid ∧ c.number = SYS_exit_group ∧ c.arguments = callArguments regs := by
    simp only [Ladder.completedSyscall, hp.current, Option.bind_eq_bind, Option.bind_some, selected, phase] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> simp only [Option.bind_none, Option.pure_def, Option.some.injEq, reduceCtorEq] at found
    all_goals first | contradiction | (subst c; exact ⟨rfl, nr, args⟩)
  refine ⟨fields.1, ?_, ?_⟩
  · rw [fields.2.1, fields.2.2]
    change ((callArguments regs).arg1 == 0 || (callArguments regs).arg1 == 1) = true
    rcases allowed with h | h <;> simp [h]
  · intro opened
    rw [fields.2.1] at opened
    contradiction

theorem exitCalls {x : State Img.image} {tid f site cont stack regs}
    (hp : PendingCall x tid f site cont stack regs)
    (num : callNumber regs = Syscalls.ExitGroup.number) (zero : (callArguments regs).arg1 = 0)
    (answers : List Syscalls.Answer) : ∀ p ∈ Composition.callAt x.machine (.reply answers), CallOk tid p.1 p.2 :=
  exitCallsOfStatus hp num (.inl zero) answers

/-- At the linked _Exit syscall, running the real instruction preserves the
full zero argument in the pending CPU context for every subsequent reply. -/
theorem enterExitGroup {x : State Img.image} {u tid} {fin : KernelData → Nat → Prop}
    (agree : Agrees Img.instrs.lifting x) (running : Running x tid u)
    (endpoint : ExitThread Img.image tid fin u) (raw : Exit.Raw.Site 0 u)
    (inputs : StepInputs) :
    ∃ y : LinuxUserProofs.VM.State Img.image, Engine.step P x.machine (.run inputs) = .next y.machine [] ∧
      Agrees Img.instrs.lifting y ∧ PhaseChanged x.machine.external y.machine.external tid ∧
      ∃ f site cont stack regs, PendingCall y tid f site cont stack regs ∧
        callNumber regs = Syscalls.ExitGroup.number ∧ (callArguments regs).arg1 = 0 := by
  obtain ⟨args, _, _, _, _, _, _, next, site, live, num, _, _⟩ := endpoint
  have source := raw.argument _ _ _ next
  obtain ⟨y, go, ay, phase, regs, pending, number, slots⟩ :=
    agree.run_call Img.instrs running next site inputs
  have zero : (callArguments regs).arg1 = 0 := by
    change regs[7].get 64 = _
    rw [slots 7 (by decide) live]
    exact source
  exact ⟨y, (step_next go).1, ay, phase, _, _, _, _, _, pending, number.trans num, zero⟩

end ProvableZdr.Llama2c.Main.Exit
