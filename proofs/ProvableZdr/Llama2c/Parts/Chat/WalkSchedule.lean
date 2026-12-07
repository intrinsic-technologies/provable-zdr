import ProvableZdr.Llama2c.ChatLoop.ChatField
import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng
open Llama2c.ChatLoop Llama2c.ChatLoop.Public Musl.Stdio
open LinuxUserProofs.Platform

/-- Preserve the invariant on the schedule case. -/
theorem walkSchedule :
  ∀ (l : Launch)
    (device : PipeDevice l)
    (ds : List Decision)
    (H : HeapState)
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (exhausted : (Ladder.trace Spec.P l.initial ds).ending = .exhausted)
    (calls : Public.PipeCalls ((chatCosts l).toPublic l) (chatActivationAt l ds H)),
  ∀ {p x y id}, Parts.Chat.ChatWalkInv l ds H p x →
    Parts.Chat.ChatWalkLedger l ds H (p ++ [.schedule id]) y →
    ¬ RowStop l .chat (atPrefix l ds) x.machine →
    (linuxUserVM Img.image Img.instrs.knows).step x (.schedule id) = .next y [] →
    PipeEffects l x.machine (.schedule id) y.machine →
    Parts.Chat.ChatWalkInv l ds H (p ++ [.schedule id]) y := by
  intro l device ds H cut here exhausted calls p x y id inv ledger before go eff
  obtain ⟨n, acc, bound, history, rank⟩ := inv.progress.resolve_left before
  have hEq : y = x := by
    cases rank with
    | running ag run alone _ =>
      obtain ⟨tk, htk, huser⟩ := run.user
      by_cases eq : id = l.tid
      · subst eq
        have hsc := ag.schedule_current run.current htk (.inl huser)
        rw [hsc] at go; cases go; rfl
      · have hnone : x.machine.external.task? id = none := by
          cases hp : x.machine.external.task? id with
          | none => rfl
          | some t => exact (eq (alone id t hp)).elim
        rw [vm_reject (engine_schedule_absent hnone)] at go; cases go
    | pending _ call _ _ =>
      obtain ⟨tk, e, htk, hph, _⟩ := call.pending.entry
      by_cases eq : id = l.tid
      · subst eq
        have hsc := call.agrees.schedule_current call.pending.current htk (.inr ⟨e, hph⟩)
        rw [hsc] at go; cases go; rfl
      · have hnone : x.machine.external.task? id = none := by
          cases hp : x.machine.external.task? id with
          | none => rfl
          | some t => exact (eq (call.alone id t hp)).elim
        rw [vm_reject (engine_schedule_absent hnone)] at go; cases go
  subst y
  have physical : Engine.step Spec.P (atPrefix l (ds ++ p)) (.schedule id) = .next x.machine [] := by
    rw [inv.machine]
    exact (step_next go).1
  have path := rowPrefixNext inv.exhausted physical
  refine ⟨inv.reach.step before go eff, inv.phys, inv.agrees, ?_, ?_,
    fun stop => (before stop).elim, inv.pipeRequest, inv.pendingMember, inv.runningMember,
    .inr ⟨n, acc, bound, ?_, rank⟩, ledger⟩
  · simpa only [List.append_assoc] using path.1
  · simpa only [List.append_assoc] using path.2
  · simpa only [List.append_assoc, replyAfter] using history.step (.schedule id)

end ProvableZdr.Llama2c.Parts.Chat
