import ProvableZdr.Gate.Contracts.Reply.ReadEvents
import ProvableZdr.Gate.Contracts.Reply.CompletionEvents
import ProvableZdr.Gate.Proof.Machine.ChildIoctl
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.ReadReturns

/-! # Boot ledger: the events of PID 1's `read` reply

`read_events`: the reply to any PID-1 `read` emits no event (the same argument as the launch
contract's `read_reply_events`, restated here outside its import closure). -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

namespace K2a

theorem read_events {h s w u es args answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (p : KernelData.PendingSyscall s.external pid1)
    (raw : Syscalls.execute s.external 0 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have targets := KernelFrame.callerTargets mi p
  have ready := Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  obtain ⟨handled, nonRestore, nonExec⟩ := Handlers.read ready mi.sockets targets raw
  rw [Contracts.Reply.complete_pid1_events (handled.ready ready) nonRestore nonExec done_]
  have which : catalog.lookup 0 = some (fun raw => growingStacks (Read.execute (.decode raw))) := rfl
  obtain ⟨last,run,events⟩ := Cleanup.OpenEvents.dispatch_outcome_events which raw
  rw [events]
  let start : Context := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩
  have general {ctx final : Context} {out} (prior : OnlyVsockSockets ctx.kernel ∧ Transfers.CallerTargets ctx.kernel)
      (ran : (growingStacks (Read.execute (.decode args))).run ctx = .ok (out,final)) : final.events = ctx.events := by
    unfold growingStacks at ran
    dsimp only [StateT.run] at ran
    generalize hf : ctx.answers.length + 1 = fuel at ran
    generalize hk : ctx.kernel = k at ran prior
    generalize ha : ctx.answers = ans at ran
    clear hf hk ha
    induction fuel generalizing k ans with
    | zero => contradiction
    | succ fuel ih =>
      conv at ran => lhs; whnf
      split at ran
      · dsimp only at ran
        split at ran
        · apply ih _ _ _ ran
          exact ⟨by unfold StackGrowth.grow; split <;> exact prior.1, prior.2.grow _ _ _ _ _⟩
        · contradiction
      · rename_i value mid ok
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
        exact (privconst% ProvableZdr.Gate.Contracts.Reply.ReadEvents ProvableZdr.Gate.Contracts.Reply.readBodyEvents)
          (last := mid) (ctx := ⟨k,ans,ctx.events,some [],ctx.cpu⟩) _ prior.1 prior.2 ok
      · contradiction
  exact general (ctx := start) ⟨mi.sockets, targets⟩ run

end K2a
end ProvableZdr.Gate.Proof.Boot
