import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.CallLegs Mallocng

/-- Ordinary decisions left in a native allocator call, including the final RET.
    A pending syscall still has the reply decision before its user continuation. -/
inductive AllocatorRank (l : Launch) (S : CallsSpec false) (c : S.Ctx) (stack : List (Frame KernelData)) :
    Nat → List (KernelState × Decision) → State Img.image → Prop where
  | running {n acc x u} (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u) (alone : OnlyTask x.machine l.tid)
      (suffix : CallSteps Img.instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l Img.instrs S c stack) n acc u) :
      AllocatorRank l S c stack (n+1) acc x
  | pending {n acc x args fn f site cont frames ready regs mem} (keeps : ExpiryKeeps ready)
      (call : CallAt Img.instrs.lifting l.tid args fn f site cont frames ready x regs mem)
      (answers : ∀ y regs m, CallAt Img.instrs.lifting l.tid args fn f site cont frames ready y regs m →
        ReplyEvery Img.instrs.knows l.tid y)
      (resume : ∀ y regs m a z u, CallAt Img.instrs.lifting l.tid args fn f site cont frames ready y regs m →
        (linuxUserVM Img.image Img.instrs.knows).step y (.reply a)=.next z [] → Running z l.tid u →
        CallSteps Img.instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l Img.instrs S c stack) n
          (acc++ReplyHistory y.machine (.reply a)) u) :
      AllocatorRank l S c stack (n+2) acc x

theorem AllocatorRank.expiry {l entry start stack S c now x y n acc file answers}
    (checked : ScratchDepth.Interior.RankedReturn l entry start stack S c)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (rank : AllocatorRank l S c stack n acc x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger file answers)=.next y []) :
    AllocatorRank l S c stack n acc y := by
  cases rank with
  | running ag run alone suffix =>
    obtain ⟨ag',run',alone',suffix'⟩ := checked.running inside ag run alone suffix go
    exact .running ag' run' alone' suffix'
  | pending keeps call every resume =>
    rcases call.agrees.trigger_every file answers with rejected|⟨_,_,_,time,found,target,armed,fired,_⟩
    · rw [rejected] at go; contradiction
    rw [fired] at go
    cases go
    exact .pending keeps (call.expired Img.instrs keeps time found target armed) every resume

end ProvableZdr.Llama2c.Main.Cleanup
