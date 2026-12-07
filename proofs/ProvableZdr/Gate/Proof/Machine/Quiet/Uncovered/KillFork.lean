import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillCalls
import ProvableZdr.Gate.Proof.Sub.MTruncate.ForkFlagsBase
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Back

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open CallSetup Sub.Kept Sub.Pid1FdSources
set_option maxRecDepth 16384

/-- The register visible at the fork RET is the signed result of an actual recorded fork.
The context stays visible from completion to this RET, so no intervening PID-1 call completes. -/
theorem fork_at_ret {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400216) :
    ∃ pre x post c, h = pre ++ x :: post ∧ x.call = some c ∧ c.tid = pid1 ∧ c.nr = 57 ∧
      c.result = some (s.regValue .rax).toInt ∧
      ∀ y ∈ post, ∀ c', y.call = some c' → c'.tid ≠ pid1 := by
  obtain ⟨pre,x,post,task,en,v,split,_,found,carry,capture,shown,unmoved⟩ :=
    setter_return inv src sel (by rw [pc]; decide +kernel)
  obtain ⟨w0, prior⟩ := inv_at inv split
  have facts := src_at src split
  obtain ⟨row,ret⟩ := complete_row facts.machine found carry v
  have rip : (en.complete v).RIP.toNat = 0x400216 := capture ▸ pc
  have issue : (Pid1Prov.savedIssueContext en).RIP.toNat = 0x400214 := by omega
  have number : (Engine.syscallNumber en.context).toNat = 57 := by
    rw [issue] at row
    exact row_number row (by decide)
  rcases carry with phase | ⟨wait,phase⟩ | ⟨code,phase⟩
  · have cur := Sub.KfFields.PendingCurrent.of_prefix prior facts.prefixMachine found phase
    rcases (privconst% ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWait
        ProvableZdr.Gate.Proof.Sub.MTruncate.pending_record) prior facts.machine cur found phase (step_at inv split) with
      ⟨c,called,who⟩ | dark
    · obtain ⟨t,en',lookup,carried,num,_,result⟩ := Sub.MTruncate.pid1_record_entry called who
      obtain rfl := Option.some.inj (lookup.symm.trans found)
      have same : en' = en := Sub.MTruncate.carries_unique carried (.inl phase)
      rw [same] at num
      rw [Sub.MTruncate.scrub_callValue shown] at result
      exact ⟨pre,x,post,c,split,called,who,num.trans number,result,
        fun y mem => Cut.visible_peer (e := y) (unmoved y mem).1⟩
    · rw [dark] at shown
      cases shown
  · exact (facts.machine.pid1Ctx.blocked_number found phase number).elim
  · have gate := facts.machine.pid1Ctx.2 task found
    rw [phase] at gate
    exact gate.elim

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
