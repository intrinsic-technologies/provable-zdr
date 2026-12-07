import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillWake
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillWakeMonitor

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Sub.Pid1FdSources

private theorem quiet_suffix (pre post : List Edge) (empty : OnlyCalls [] post) :
    (monAt installed (pre ++ post)).session = (monAt installed pre).session ∧
    outstandingChild (pre ++ post) = outstandingChild pre := by
  induction post generalizing pre with
  | nil => simp
  | cons e tail ih =>
    have peer : ∀ c, e.call = some c → c.tid ≠ pid1 :=
      fun c hit who => List.not_mem_nil (empty e List.mem_cons_self c hit who)
    rw [show pre ++ e :: tail = (pre ++ [e]) ++ tail by simp]
    obtain ⟨sess,child⟩ := ih (pre ++ [e]) (fun y mem => empty y (List.mem_cons_of_mem _ mem))
    rw [sess,child,QuietRest.monAt_snoc,outstandingChild_snoc]
    exact ⟨Cut.observe_peer_session peer,Sub.MTruncate.childAfter_quiet
      (fun c hit who => (peer c hit who).elim) _⟩

/-- At the MOV immediately before the deadline kill, the R13 operand names the born,
still-present child and the monitor is collecting after this attempt's absolute sleep. -/
theorem collect_target {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x40385d) :
    ActiveKillTarget installed h s (s.regValue .r13) := by
  have r := collect_origin inv src sel pc
  apply r.target inv src (by decide) (by decide) (by decide)
  intro i q act get
  right
  obtain ⟨pre,e,post,c,split,called,who,nr,abs,res,rest⟩ := deadline_wake inv src sel pc
  have eq : h = (pre ++ [e]) ++ post := by simp [split]
  obtain ⟨v,prior⟩ := inv_at inv split
  obtain ⟨session,out⟩ := quiet_suffix (pre ++ [e]) post rest
  rw [← eq] at session out
  have kept := Sub.MTruncate.childAfter_quiet (e := e) (fun d call _ => by
    obtain rfl := Option.some.inj (call.symm.trans called)
    rw [nr]; decide) (outstandingChild pre)
  rw [outstandingChild_snoc,kept] at out
  have tracked := out.symm.trans (r.tracked (by decide) (by decide))
  have good := Sub.MTruncate.monAt_valid_take inv.endpoint.monitor (pre.length + 1)
  rw [eq,show pre.length + 1 = (pre ++ [e]).length by simp,List.take_left] at good
  rw [session]
  exact collecting_after_expiry prior (src_at src split) (step_at inv split) called who nr abs res tracked good

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
