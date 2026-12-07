import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentTurn
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Calls
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillTables
import ProvableZdr.Gate.Contracts.Reply.MonitorFinish

/-!
# PID 1's `kill` while an engine may be live

A live engine that is not the current task is parked: `user` and `syscall` rows are current
(`Batch.TaskPhases`), no row is trapped, an engine never waits (`noWaiting`, from T1p), no task is
starting (`PrefixRest.noStarting`) and no reached row is in `exec`.
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.ChildTrack

/-- A live engine that is not current is parked. -/
theorem engineAwayParked {h s w tid t} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (held : EngineReplay h s) (safe : Llama2c.PrefixConfined engineElf) (child : tid ≠ pid1)
    (found : s.external.task? tid = some t) (live : t.exitWork = none)
    (engine : childExecutable s tid = some 4) (away : s.external.current ≠ some tid) :
    ∃ ctx, t.phase = .parked ctx := by
  have phases := Sub.KfFields.TaskPhases.of_source inv src
  cases ph : t.phase with
  | user => exact (away (phases.user tid t found ph)).elim
  | parked ctx => exact ⟨ctx,rfl⟩
  | syscall entry => exact (away (phases.pending tid t entry found ph)).elim
  | blocked entry wait => exact (noWaiting held safe child found engine entry (.inl ⟨wait,ph⟩)).elim
  | interrupted entry code => exact (noWaiting held safe child found engine entry (.inr ⟨code,ph⟩)).elim
  | trapped trap => exact (phases.untrapped tid t found trap ph).elim
  | starting c a => exact (src.extra.prefixRest.noStarting _ _ c a found ph).elim
  | exiting work => simp [Task.exitWork,ph] at live
  | exec => exact (KernelFrame.noExecPhase src.machine found ph).elim

/-- When PID 1 is about to complete a kill, every earlier edge of the active attempt
failed the successful-kill test. A completed earlier kill would still be in the monitor row. -/
theorem firstKillInActiveWindow {h s w answers u es c i q} (inv : Invariant installed h s w)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (number : c.nr = 62) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (tid : Tid) :
    ∀ x ∈ attemptEdges (history h) q, gateSentKill tid x = false := by
  obtain ⟨ref, _, nr, _, _⟩ := Contracts.Attempt.call_reply rfl call
  obtain ⟨_, present, phase⟩ := pendingSyscall_lookup ref
  have atParent := (congrArg s.external.task? parent).symm.trans present
  obtain ⟨⟨j, target, _, chosen, found, eligible, _⟩, _⟩ :=
    inv.endpoint.refined.kill.pending ref.task ref.entry atParent (.inl phase) (nr.symm.trans number)
  cases Option.some.inj (active.symm.trans chosen)
  cases Option.some.inj (row.symm.trans found)
  have last := Contracts.Reply.last_all h h.length
  rw [Contracts.Reply.monK_all] at last
  have later := Contracts.Reply.noEarlierNext_of row (.inr (Nat.le_of_eq (last i active).symm))
  intro x mem
  cases sent : gateSentKill tid x with
  | false => rfl
  | true =>
    cases hc : x.call with
    | none => simp [gateSentKill, hc] at sent
    | some old =>
      simp only [gateSentKill, hc, Option.any_some, Bool.and_eq_true, beq_iff_eq] at sent
      obtain ⟨⟨⟨⟨who, kill⟩, result⟩, _⟩, _⟩ := sent
      obtain ⟨k, atEdge⟩ := List.mem_iff_getElem?.mp mem
      have win := Contracts.Reply.win_of_edge row later atEdge
      have pos := (Contracts.Reply.pos_of atEdge).2
      obtain ⟨_, _, _, _, record⟩ := Contracts.Reply.win_kill win inv.endpoint.monitor pos hc who kill
      obtain ⟨previous, prior, logged⟩ := record 0 result
      have bound := (List.getElem?_eq_some_iff.mp pos).1
      have span := Contracts.Reply.steps_mono h (Nat.succ_le_of_lt bound)
      rw [Contracts.Reply.monK_all] at span
      obtain ⟨final, atEnd, kept⟩ := Contracts.Reply.kill_keep span prior (by rw [logged]; rfl)
      cases Option.some.inj (row.symm.trans atEnd)
      cases eligible.1.symm.trans (kept.trans logged)

/-- A kill preserves the recorded channels, the active index and the outstanding child. -/
theorem parentKillMonitor {h e w c} (inv : Invariant installed h e.before w)
    (call : e.call = some c) (number : c.nr = 62) :
    Rows (monAt installed h) (observe installed (monAt installed h) e) ∧
    (∀ i, (monAt installed h).active = some i → (observe installed (monAt installed h) e).active = some i) ∧
    outstandingChild (h ++ [e]) = outstandingChild h := by
  have windows := Launch.strictWindowInv_monAt installed h
    (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  refine ⟨observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act) ?_, ?_, ?_⟩
  · rintro other hc _
    cases Option.some.inj (call.symm.trans hc)
    simp [number]
  · intro i active
    apply observe_active _ _ i active
    intro other hc
    cases Option.some.inj (call.symm.trans hc)
    simp [number]
  · simp [outstandingChild_snoc, childAfter, call, number]

/-- A delivered kill of the live engine cuts at the last edge of its old window. -/
theorem deliveredParentKillCut {h s w answers u es c i q tid p} (inv : Invariant installed h s w)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (number : c.nr = 62) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q)
    (sent : gateSentKill tid ⟨s, .reply answers, u, es⟩ = true) (live : childLive tid s = true)
    (found : u.external.process? tid.toProcessId = some p)
    (status : p.groupExit = some (.killed Signal.SIGKILL false)) :
    deadlinePrefix tid (attemptEdges (history h) q ++ [⟨s, .reply answers, u, es⟩]) =
      some (attemptEdges (history h) q) ∧ ¬ Unkilled u tid :=
  ⟨KfSigkill.kill_cut_delivered (firstKillInActiveWindow inv call parent number active row tid)
      sent live found status, by simp [Unkilled, found, status]⟩

/-- The first parent kill can fail, or succeed after the child ceased to be live.
In both cases the active attempt includes the reply and retains its uncut projection. -/
theorem undeliveredParentKillCut {h s w answers u es c i q tid} (inv : Invariant installed h s w)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (number : c.nr = 62) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q)
    (miss : gateSentKill tid ⟨s, .reply answers, u, es⟩ = false ∨ childLive tid s = false) :
    deadlinePrefix tid (attemptEdges (history h) q ++ [⟨s, .reply answers, u, es⟩]) = none := by
  let e := Edge.mk s (.reply answers) u es
  let window := attemptEdges (history h) q
  have prior := firstKillInActiveWindow inv call parent number active row tid
  cases sent : gateSentKill tid e with
  | false =>
    apply Option.isNone_iff_eq_none.mp
    cases cut : deadlinePrefix tid (window ++ [e]) with
    | none => rfl
    | some old =>
      obtain ⟨x, mem, hit⟩ := Contracts.Attempt.deadlinePrefix_killCall (by rw [cut]; rfl)
      rcases List.mem_append.mp mem with early | last
      · exact Bool.noConfusion ((prior x early).symm.trans hit)
      · cases List.mem_singleton.mp last
        exact Bool.noConfusion (sent.symm.trans hit)
  | true =>
    have dead := miss.resolve_left (fun no => Bool.noConfusion (sent.symm.trans no))
    exact TwoProcessFrame.beforeSignalDelivery_retired (gateSentKill tid) (fun x => childLive tid x.before)
      _ _ window e [] prior sent dead

end ProvableZdr.Gate.Proof.Extra.EngineReplay
