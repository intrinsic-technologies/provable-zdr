import ProvableZdr.Mallocng.ScratchDepth.Interior.ProtectInterior
import ProvableZdr.Mallocng.DestructiveRequest

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

/-- Request geometry at the actual pre-reply machine of this invocation. -/
def PendingRequests (E : HeapEnv) (l : Launch) (entry : List Decision) (start : State image)
    (stack : List (Frame KernelData)) : Prop :=
  ∀ {now x task e}, AllocatorInterior l instrs entry start stack now x →
    x.machine.external.task? l.tid = some task → task.phase = .syscall e →
    DestructiveRequest E (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)

/-- Choose a possible reply at the pending state to read the request already
    recorded there. The actual physical prefix need never take that reply. -/
theorem pendingRequests_of_contract {f : Sym} {S : CallsSpec false} (contract : SatisfiesCalls image f S)
    (member : f ∈ allocatorNames) {E : HeapEnv} {l : Launch} {entry : List Decision} {start : State image} {stack : List (Frame KernelData)} {c : S.Ctx} {args t}
    (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    {selected Rule} (trace : ∀ o rs, S.post c o rs → HeapTrace selected (siteRule E Rule) rs)
    (noExit : ∀ t rs, ¬ S.exit c l.tid t rs) : PendingRequests E l entry start stack := by
  obtain ⟨i,tid,_,_,policy,states⟩ := admitted_walk_with_rule (entry := entry) contract member pre enter ag run
    only floor quiet kvm sockets zombies trace noExit
  intro now x task e inside found phase
  rw [← tid] at found
  have state := (states inside).1
  cases state with
  | user _ running _ _ _ _ _ _ =>
    obtain ⟨_,seen,user⟩ := running.user
    rw [found] at seen
    cases seen
    rw [user] at phase
    contradiction
  | pending facts keeps call replies tail held callers =>
    obtain ⟨answers,z,go⟩ := (replies _ _ _ call).some
    have accepted := (WalkState.acceptedReplyRule (i := i) (.pending facts keeps call replies tail held callers) go).2
    rw [policy] at accepted
    exact accepted.2 call.pending.current found phase

end ProvableZdr.Mallocng.ScratchDepth.Interior
