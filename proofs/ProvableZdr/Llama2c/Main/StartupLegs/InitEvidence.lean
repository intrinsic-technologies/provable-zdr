import ProvableZdr.Llama2c.Main.StartupLegs.BootSpan
import ProvableZdr.Llama2c.Main.Startup.InstructionInit

namespace ProvableZdr.Llama2c.Composition.Startup

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup ProvableZdr.Llama2c.Main.Startup.Status Spec Concrete CallLegs

abbrev InitDone (l : Launch) (c : Musl.InitLibcCall) := AfterTimers
  (fun rs u => ∃ o, ReturnThread Img.image [] o u ∧ Initialized l.initial c o rs)

abbrev InitSteps (l : Launch) (c : Musl.InitLibcCall) :=
  CallSteps Img.instrs.lifting l.tid replyHistory ExpiryKeeps (InitDone l c)

/-- The musl result constrains each reply already taken on the physical path,
    even if the residual invocation has been restarted after a timer expiry. -/
theorem repliesInInit {l c n rs t x} (path : InitSteps l c n rs t)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid) :
    ∀ r ∈ rs, tlsReply r := by
  have stages : CallsProgress Img.instrs.lifting l.tid replyHistory (InitDone l c) (InitSteps l c) := by
    intro k seen u h
    cases h with
    | stop end_ => exact .stop end_
    | step go next => exact .step go next
    | call P keep go sys ready every next => exact .call P keep go sys ready every next
  obtain ⟨_,_,more,_,_,_,_,_,⟨o,_,done_⟩,_⟩ := completeOfProgress stages n path ag run only
  exact fun r mem => recorded done_ r (List.mem_append_left more mem)

theorem Physical.heapSys {l s} (h : Physical l s) : Mallocng.HeapSys s.external :=
  ⟨⟨h.kernel.quiet.current,h.kernel.noKvm,h.kernel.noHandler⟩,h.kernel.space,
    ⟨h.kernel.allocatedFiles,h.kernel.allocatedMappings⟩,h.kernel.filesApart,h.kernel.process⟩

/-- The TLS replies are exactly the two permitted calls. Read their numbers
    and arguments from the pending syscall that the model actually completed. -/
theorem tlsObserved {l : Launch} {x f site cont stack regs answers}
    (hp : PendingCall (img:=Img.image) x l.tid f site cont stack regs)
    (valid : tlsReply (x.machine,.reply answers)) : Observed l x.machine (.reply answers) := by
  refine ⟨?_,by simp [decodeAt]⟩
  intro pair mem
  obtain ⟨call,found,hp'⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp mem)
  subst pair
  obtain ⟨task,e,ht,ph,num,args,_⟩ := hp.entry
  have fields : call.tid=l.tid ∧ call.number=(callNumber regs).toNat ∧
      call.arguments=callArguments regs := by
    have nr := congrArg BitVec.toNat num
    simp only [Ladder.completedSyscall,hp.current,Option.bind_eq_bind,Option.bind_some,ht,ph] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> try contradiction
    split at found <;> simp only [Option.bind_none,Option.pure_def,Option.some.injEq,reduceCtorEq] at found
    all_goals first | contradiction | (subst call; exact ⟨rfl,nr,args⟩)
  refine ⟨fields.1,?_,?_⟩
  · change Llama2c.argsOk call.number call.arguments = true
    rw [fields.2.1,fields.2.2]
    rcases valid.2 with arch | setTid
    · obtain ⟨nr,cmd,_⟩ := pendingRegisters hp arch
      rw [nr]
      change ((callArguments regs).arg1 == 0x1002) = true
      rw [cmd]; rfl
    · rw [(pendingRegisters hp setTid).1]; rfl
  · intro number
    change call.number = Llama2c.SYS_open at number
    rw [fields.2.1] at number
    rcases valid.2 with arch | setTid
    · rw [(pendingRegisters hp arch).1] at number; contradiction
    · rw [(pendingRegisters hp setTid).1] at number; contradiction

end ProvableZdr.Llama2c.Composition.Startup
