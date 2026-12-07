import ProvableZdr.Gate.Proof.EngineProjection.ReadPipePacket
import ProvableZdr.Gate.Proof.Machine.Extra.RetryStop

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop
open LinuxUserProofs.VM

/-- Classify the full retry loop from the per-attempt result. A retry consumes at
least one answer and uses the upper stack mapping identified by the copy. -/
theorem growingPacket {α : Type} {Q : α → KernelData → Prop} {body : SysM α} {ctx : Context}
    (attempt : ∀ (c : Context), KernelFrame.Grows ctx.kernel c.kernel → c.failedGrowths ≠ none →
      match body.run c with
      | .error why => ReadStop c.kernel c why
      | .ok (x,last) => Q x last.kernel) :
    match (growingStacks body).run ctx with
    | .error why => Boot.QuietStop why
    | .ok (x,last) => Q x last.kernel := by
  let loop := privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom
  cases ran : (growingStacks body).run ctx with
  | error err =>
    refine retry_stop (body := body) (ctx := ctx) ?_ ?_ ran
    · intro k answers why grown bad
      have h := attempt {ctx with kernel := k,answers,failedGrowths := some []} grown (by simp)
      rw [bad] at h
      exact h.quiet
    · intro k answers id start n left grown bad
      have h := attempt {ctx with kernel := k,answers,failedGrowths := some []} grown (by simp)
      rw [bad] at h
      exact ⟨h.packet _ _ _ _ rfl,h.upper _ _ _ _ rfl⟩
  | ok pair =>
    obtain ⟨x,last⟩ := pair
    have go (fuel) (k : KernelData) (ans : List Answer) (grown : KernelFrame.Grows ctx.kernel k)
        (ok : loop body ctx fuel k ans = .ok (x,last)) : Q x last.kernel := by
      induction fuel generalizing k ans with
      | zero => contradiction
      | succ fuel ih =>
        conv at ok => lhs; whnf
        split at ok
        · dsimp only at ok
          split at ok
          · exact ih _ _ (grown.grow _ _ _ _ (by assumption)) ok
          · contradiction
        · rename_i y dest step
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
          have h := attempt {ctx with kernel := k,answers := ans,failedGrowths := some []} grown (by simp)
          rw [step] at h
          exact h
        · contradiction
    exact go _ _ _ .refl ran

private theorem ReadResult.direct {tid t e out last events}
    (outcome : ReadResult tid t e out last) (phase : t.phase = .syscall e)
    (quiet : t.signalPending = false) (refresh : t.rseqNotify = false) :
    replySafe.Direct tid ⟨out,last,events⟩ := by
  obtain ⟨cur,_,shape⟩ := outcome
  cases out <;> try contradiction
  case returns value =>
    obtain ⟨task,normal⟩ := shape
    simp only [KernelData.currentTask?,cur,Option.bind_some] at task
    obtain ⟨other,pending,row,_⟩ := pendingSyscall?_of cur task phase
    exact ⟨normal,other,pending,row ▸ quiet,row ▸ refresh⟩
  case blocked =>
    obtain ⟨wait,row⟩ := shape
    simp only [KernelData.currentTask?,cur,Option.bind_some] at row
    exact ⟨cur,.inr ⟨_,e,wait,row,rfl⟩⟩

/-- A classified return or block remains safe through driver release, surplus-answer
checking and completion of the saved call. -/
theorem finishPacketSafe {s tid t e ans} (body : SysM Outcome) (rseq : NoRseq s)
    (phase : t.phase = .syscall e) (quiet : t.signalPending = false) (refresh : t.rseqNotify = false)
    (packet : match body.run ⟨s.external,ans,[],none,profileCpu⟩ with
      | .error why => Boot.QuietStop why
      | .ok (out,last) => ReadResult tid t e out last.kernel) :
    Quiet.SafeResult (match runOutcome s.external ans (withDriverReleaseOnReturn body) profileCpu with
      | .error why => Step.Result.ofStop (.syscall (Engine.syscallNumber e.context).toNat) why
      | .ok r => Engine.completeSyscall P s tid r) := by
  let ctx : Context := ⟨s.external,ans,[],none,profileCpu⟩
  change (match body.run ctx with | .error why => _ | .ok (out,last) => _) at packet
  cases ran : body.run ctx with
  | error err =>
    rw [ran] at packet
    rw [runOutcome_release_error _ _ _ _ ran]
    cases packet <;> first | trivial | rfl
  | ok pair =>
    obtain ⟨out,last⟩ := pair
    rw [ran] at packet
    have released : (withDriverReleaseOnReturn body).run ctx = .ok (out,last) := by
      cases out with
      | returns v =>
        exact withDriverReleaseOnReturn_run_returns _ _ _ _ ran packet.noKvm.allKvmReferenced
          (Option.isSome_of_eq_some packet.caller.1)
      | blocked =>
        unfold withDriverReleaseOnReturn
        rw [StateT.run_bind,ran]
        rfl
      | _ => exact packet.caller.elim
    unfold runOutcome
    change Quiet.SafeResult (match ((withDriverReleaseOnReturn body).run ctx >>= _) with
      | .error why => Step.Result.ofStop _ why
      | .ok r => Engine.completeSyscall P s tid r)
    rw [released]
    cases rem : last.answers.isEmpty with
    | false => simp [rem,Bind.bind,Except.bind]; trivial
    | true =>
      simp only [Bind.bind,Except.bind,rem,Bool.not_true,Bool.false_eq_true,ite_false]
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
        rseq (packet.direct phase quiet refresh)

/-- A read handler whose attempts only reject, return, or block safely also
completes safely through the common driver-release and surplus-answer checks. -/
theorem readPacketSafe {s tid t e ans} (body : SysM Outcome) (rseq : NoRseq s)
    (phase : t.phase = .syscall e) (quiet : t.signalPending = false) (refresh : t.rseqNotify = false)
    (attempt : ∀ (c : Context), KernelFrame.Grows s.external c.kernel → c.failedGrowths ≠ none →
      match body.run c with
      | .error why => ReadStop c.kernel c why
      | .ok (out,last) => ReadResult tid t e out last.kernel) :
    Quiet.SafeResult (match runOutcome s.external ans (withDriverReleaseOnReturn (growingStacks body)) profileCpu with
      | .error why => Step.Result.ofStop (.syscall (Engine.syscallNumber e.context).toNat) why
      | .ok r => Engine.completeSyscall P s tid r) := by
  let ctx : Context := ⟨s.external,ans,[],none,profileCpu⟩
  have packet := growingPacket (ctx := ctx) (body := body) (Q := ReadResult tid t e) (by
    intro c grown scope
    have classified := attempt c grown scope
    cases h : body.run c with
    | error why => simpa only [h] using classified
    | ok pair =>
      obtain ⟨o,z⟩ := pair
      simpa only [h] using classified)
  apply finishPacketSafe _ rseq phase quiet refresh
  change (match (growingStacks body).run ctx with | .error why => _ | .ok (out,last) => _)
  generalize actual : (growingStacks body).run ctx = result at *
  cases result <;> exact packet

end ProvableZdr.Gate.Proof.EngineProjectionCases
