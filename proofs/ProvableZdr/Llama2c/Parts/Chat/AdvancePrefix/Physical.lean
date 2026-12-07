import ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix.Ledger
import ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix.Reply

namespace ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt ScratchDepth.Interior

/-- Transport the cursor by the actual decision at this ordinary source. -/
theorem advance {l ds H} (cut : CutState l .chat ds H) : Advance l ds := by
  intro J visits p x d y cur src away go effects
  refine transport cut cur src go ?_ ?_
  · have active : ∃ t, x.machine.external.current = some l.tid ∧
        x.machine.external.task? l.tid = some t ∧ (t.phase = .user ∨ ∃ e, t.phase = .syscall e) := by
      rcases src.phase with ⟨u, run⟩ | ⟨_, _, _, _, _, pending⟩
      · obtain ⟨t, found, user⟩ := run.user
        exact ⟨t, run.current, found, .inl user⟩
      · obtain ⟨t, e, found, phase, _⟩ := pending.entry
        exact ⟨t, pending.current, found, .inr ⟨e, phase⟩⟩
    obtain ⟨t, current, found, phase⟩ := active
    cases d with
    | run i => exact src.runPhys cur go
    | reply a => exact replyPhys cur.phys cur.agrees src go effects
    | trigger f a => exact cur.phys.of_expiry cur.agrees go
    | schedule id =>
      by_cases same : id = l.tid
      · subst id
        rw [cur.agrees.schedule_current current found phase] at go
        cases go
        exact cur.phys
      · have absent : x.machine.external.task? id = none := by
          cases lookup : x.machine.external.task? id with
          | none => rfl
          | some tk => exact (same (cur.phys.only id tk lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go
        contradiction
    | resume id a =>
      have bad : Engine.step P x.machine (.resume id a) = .reject := by
        apply engine_resume_notBlocked
        intro tk lookup _ _ blocked
        obtain rfl := cur.phys.only id tk lookup
        cases Option.some.inj (lookup.symm.trans found)
        rcases phase with user | ⟨e, sys⟩ <;> simp_all
      rw [vm_reject bad] at go
      contradiction
    | reapExternal pid =>
      rw [vm_reject (engine_reap_noExternalZombie pid cur.phys.noExternalZombie)] at go
      contradiction
    | network id ev =>
      rw [vm_reject (engine_network_absent id ev (cur.phys.kernel.socketAbsent id))] at go
      contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
  · intro a eq
    subst d
    exact ruleAtReply cur src go effects

end ProvableZdr.Llama2c.Parts.Chat.AdvancePrefix
