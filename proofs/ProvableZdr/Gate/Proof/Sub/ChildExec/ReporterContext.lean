import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterPosition
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchRows
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterContext
import ProvableZdr.Gate.Proof.Sub.MTruncate.WaitResult

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

/-- The saved return PC determines which arm a completed call can reenter.
At the write return the observed one-byte result permits the exit arm. -/
theorem completed_rows {s tid status xs p j e v edge} (held : Holds rules tid p (.reporter j) s)
    (old : Positions s tid status xs) (saved : taskResume? s tid = some (entryView e))
    (one : e.returnPoint.rip.toNat = 0x400170 → v = 1 → ExitAllowed tid status (xs ++ [edge])) :
    Row tid status (xs ++ [edge]) (contextView (e.complete v)) (place (contextView (e.complete v)).pc) := by
  obtain ⟨w,member,pc⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterContext
    ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep.pending_site) held saved
  obtain ⟨svc,side,rfl⟩ := wrapper_service .reporter member
  have before := old _ saved
  change Row tid status xs (entryView e) (place e.returnPoint.rip.toNat) at before
  change Row tid status _ (contextView _) (place e.returnPoint.rip.toNat)
  rw [pc] at before ⊢
  cases svc <;> first
    | exact True.intro
    | exact ExitAllowed.append before [edge]
    | exact fun ok => one pc ((Contracts.Attempt.complete_rax e v).symm.trans ok)
    | cases side

/-- Restart reissues the pending syscall with the same permission to enter
its arm. The saved status write still has no completed observation. -/
theorem restarted_rows {s tid status xs p j e code} (held : Holds rules tid p (.reporter j) s)
    (old : Positions s tid status xs) (saved : taskResume? s tid = some (entryView e)) :
    let r := contextView (rewindContext (e.complete code.result) (e.context.get .rax) code)
    Row tid status xs r (place r.pc) := by
  dsimp only
  obtain ⟨w,member,pc⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterContext
    ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep.pending_site) held saved
  have small := (by decide +kernel : ∀ w ∈ failWrappers, w.sys + 2 < 2^64) w member
  have addr : e.returnPoint.rip = BitVec.ofNat 64 (w.sys + 2) :=
    BitVec.toNat_inj.mp (pc.trans (Nat.mod_eq_of_lt small).symm)
  have ip : (e.returnPoint.rip - (2 : BitVec 64)).toNat = w.sys := by
    rw [addr]
    exact (by decide +kernel : ∀ w ∈ failWrappers, (BitVec.ofNat 64 (w.sys + 2) - 2).toNat = w.sys) w member
  have before := old _ saved
  change Row tid status xs (entryView e) (place e.returnPoint.rip.toNat) at before
  change Row tid status xs _ (place (e.returnPoint.rip - (2 : BitVec 64)).toNat)
  rw [pc] at before
  rw [ip]
  obtain ⟨svc,side,rfl⟩ := wrapper_service .reporter member
  cases svc <;> first | exact before | cases side

theorem schedule_rows {s u tid status xs p j pick es} (held : Holds rules tid p (.reporter j) s)
    (frame : ReporterStep.Frame s tid p) (old : Positions s tid status xs) (mi : MachineInv s)
    (step : Engine.step P s (.schedule pick) = .next u es) :
    Positions u tid status (xs ++ [⟨s,.schedule pick,u,es⟩]) := by
  intro r hr
  obtain ⟨t,hit⟩ := (by
    cases row : u.external.task? tid with
    | none => simp [taskResume?,row] at hr
    | some t => exact ⟨t,rfl⟩ : ∃ t, u.external.task? tid = some t)
  obtain ⟨_,was,_,_⟩ := (KernelFrame.schedule mi step).tasks.tasks _ _ hit
  have quiet : preExecObservation tid status ⟨s,.schedule pick,u,es⟩ = none := rfl
  cases (SwitchContext.ByMode.schedule frame.cpu mi step was .scheduler).scheduleOrigin hr with
  | saved source => exact (old _ source).same (quiet_snoc quiet)
  | interrupted t e code found phase =>
    apply completed_rows held old (by simp [taskResume?,found,phase,entryView])
    intro _ ok
    have neg := MTruncate.errno_toInt_neg code
    rw [ok] at neg
    contradiction
  | restarted t e code found phase =>
    exact (restarted_rows (code := code) held old (by simp [taskResume?,found,phase,entryView])).same (quiet_snoc quiet)

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
