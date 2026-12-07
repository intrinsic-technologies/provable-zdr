import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Dispatch
import ProvableZdr.Gate.Proof.Machine.Extra.ReadCopy
import ProvableZdr.Gate.Proof.Machine.Extra.RetryStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- A single run of the syscall body either stops with a classified reason
or produces a result on which the driver release can run. -/
def AttemptResult (c : Context) : Except Stop (Outcome × Context) → Prop
  | .error why => ReadStop c.kernel c why
  | .ok (out,last) => SafeHandlerResult (.ok (out,last))

theorem growingSafe {body : SysM Outcome} (ctx : Context)
    (attempt : ∀ k xs, KernelFrame.Grows ctx.kernel k →
      let c := {ctx with kernel := k, answers := xs, failedGrowths := some []}
      AttemptResult c (body.run c)) : SafeHandlerResult ((growingStacks body).run ctx) := by
  cases result : (growingStacks body).run ctx with
  | error why =>
    have stop {k xs why} (growth : KernelFrame.Grows ctx.kernel k)
        (bad : body.run {ctx with kernel := k, answers := xs, failedGrowths := some []} = .error why) :
        ReadStop k {ctx with kernel := k, answers := xs, failedGrowths := some []} why := by
      have ok := attempt k xs growth
      simpa only [bad,AttemptResult] using ok
    exact retry_stop (fun k xs e g bad => (stop g bad).quiet)
      (fun k xs sid start n rest g bad => ⟨(stop g bad).packet _ _ _ _ rfl,(stop g bad).upper _ _ _ _ rfl⟩) result
  | ok pair =>
    obtain ⟨out,last⟩ := pair
    cases out <;> try trivial
    rename_i value
    let loop := privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom
    have go (n) (k : KernelData) (xs) (growth : KernelFrame.Grows ctx.kernel k)
        (ran : loop body ctx n k xs = .ok (.returns value,last)) :
        ∃ t, last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel := by
      induction n generalizing k xs with
      | zero => contradiction
      | succ n ih =>
        conv at ran => lhs; whnf
        split at ran
        · rename_i sid start count rest failed
          dsimp only at ran
          split at ran
          · exact ih _ _ (growth.grow _ _ _ _ (by assumption)) ran
          · contradiction
        · rename_i outcome next got
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
          have good := attempt k xs growth
          simpa only [got,AttemptResult,SafeHandlerResult] using good
        · contradiction
    exact go _ _ _ .refl result

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
