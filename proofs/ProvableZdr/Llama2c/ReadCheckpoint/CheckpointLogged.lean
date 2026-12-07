import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNativePosition

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition CallLegs Mallocng.ScratchDepth.Interior Img CheckpointNative

def observeTurn {α} (obs : KernelState → Decision → List α) (acc : List α) (s : KernelState) (d : Decision) : List α :=
  match d with
  | .reply _ => acc ++ obs s d
  | _ => acc

/-- The accumulator of this segment is the caller's initial log followed by the observations
    of the actual replies. Only the machine and the call proof supply those replies. -/
inductive Logged {α : Type} (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α) (x : State image) : Prop where
  | user {source actual n} (ag : Agrees instrs.lifting x) (run : Running x tid actual)
      (only : OnlyTask x.machine tid) (shift : Shifted source actual) (tail : Suffix tid obs Q n acc source)
  | pending {n args F f site cont stack P regs k} (keeps : ExpiryKeeps P)
      (call : CallAt instrs.lifting tid args F f site cont stack P x regs k)
      (reply : ∀ y r k', CallAt instrs.lifting tid args F f site cont stack P y r k' → ReplyEvery instrs.knows tid y)
      (tail : ∀ y r k' answers z u, CallAt instrs.lifting tid args F f site cont stack P y r k' →
        (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] → Running z tid u →
        Suffix tid obs Q n (acc ++ obs y.machine (.reply answers)) u)

theorem Logged.agrees {α tid obs Q acc x} (h : Logged (α := α) tid obs Q acc x) : Agrees instrs.lifting x := by
  cases h with
  | user ag _ _ _ _ => exact ag
  | pending _ call _ _ => exact call.agrees

theorem Logged.only {α tid obs Q acc x} (h : Logged (α := α) tid obs Q acc x) : OnlyTask x.machine tid := by
  cases h with
  | user _ _ one _ _ => exact one
  | pending _ call _ _ => exact call.alone

theorem Logged.trigger {α tid obs Q acc x y file answers} (h : Logged (α := α) tid obs Q acc x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) : Logged tid obs Q acc y := by
  rcases h.agrees.trigger_every file answers with reject | ⟨opened,st,dl,tm,found,target,armed,next,_⟩
  · rw [reject] at go; contradiction
  rw [next] at go; cases go
  cases h with
  | user ag run only shift tail =>
    have store := (running_relation ag run).store
    have run' := run.expired file st dl tm
    rw [←store] at run'
    exact .user (ag.expired file st dl tm) run' (onlyTask_expiredKernel only file st dl tm)
      (shift.afterTimer tm (store.symm ▸ found) target armed) tail
  | pending keeps call reply tail =>
    exact .pending keeps (call.expired instrs keeps tm found target armed) reply tail

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
