import ProvableZdr.Gate.Proof.EngineProjection.TransferPacket
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenRetry

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Extra.KernelStop

/-- Carry a memory predicate through the growths actually requested by the handler.
The fault address in a request can establish more than the upper mapping alone. -/
theorem growingPacketOfRequests {α : Type} {Q : α → KernelData → Prop} {body : SysM α} {ctx : Context}
    (S : KernelData → Prop) (initial : S ctx.kernel)
    (attempt : ∀ (c : Context), KernelFrame.Grows ctx.kernel c.kernel → S c.kernel → c.failedGrowths ≠ none →
      match body.run c with
      | .error why => ReadStop c.kernel c why
      | .ok (x,last) => Q x last.kernel)
    (keep : ∀ (c : Context) id start count rest stack, KernelFrame.Grows ctx.kernel c.kernel → S c.kernel →
      body.run c = .error (.input (.grewStack id start count rest)) →
      c.kernel.mappingAt? ⟨id⟩ ((start + count) * BackingStore.pageSize) = some stack →
      S (StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind)) :
    match (growingStacks body).run ctx with
    | .error why => Boot.QuietStop why
    | .ok (x,last) => Q x last.kernel := by
  let loop := privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.growingStacksFrom
  have go (n) (k : KernelData) (answers : List Answer) (grow : KernelFrame.Grows ctx.kernel k)
      (state : S k) (fuel : answers.length < n) :
      match loop body ctx n k answers with
      | .error why => Boot.QuietStop why
      | .ok (x,last) => Q x last.kernel := by
    induction n generalizing k answers with
    | zero => omega
    | succ n ih =>
      let c := {ctx with kernel := k, answers, failedGrowths := some []}
      have h := attempt c grow state (by simp [c])
      generalize actual : loop body ctx (n+1) k answers = result
      conv at actual => lhs; whnf
      split at actual
      · rename_i id start count rest ran
        change body.run c = _ at ran
        rw [ran] at h
        obtain ⟨page,upper⟩ := h.upper _ _ _ _ rfl
        have nonempty := h.packet _ _ _ _ rfl
        dsimp only at actual
        rw [upper] at actual
        rw [← actual]
        exact ih _ _ (grow.grow _ _ _ _ upper) (keep c _ _ _ _ _ grow state ran upper) (by
          have pos : 0 < answers.length := List.length_pos_iff.mpr nonempty
          rw [List.length_eraseIdx_of_lt (by change _ < answers.length; omega)]
          omega)
      · rename_i x last ran
        change body.run c = _ at ran
        rw [ran] at h
        cases actual
        exact h
      · rename_i why ran
        change body.run c = _ at ran
        rw [ran] at h
        cases actual
        exact h.quiet
  exact go _ _ _ .refl initial (by omega)

end ProvableZdr.Gate.Proof.EngineProjectionCases
