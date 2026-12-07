import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedBoot
import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedHandler
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.Machine.Pid1RunFrame

namespace ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem advance {s : KernelState} {tid task work answers r} (mi : MachineInv s) (old : AllEntriesBacked s.external)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r) :
    AllEntriesBacked r.kernel := by
  obtain ⟨_,facts⟩ := mi.procs
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨p,hit,_,alive,_⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (hit.symm.trans found)
    simp [Task.exitWork,phase] at alive
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  rw [eq]
  unfold Syscalls.advanceExit at body
  apply stack_retries (Q := fun _ k => AllEntriesBacked k) _ body
  intro ctx last v growth accepted
  have kept := growth.induct_state (A := fun k => Procs.ExitGroupCall.Active _ k ∧ AllEntriesBacked k)
    ⟨Procs.ExitGroupCall.Active.of_machine mi facts,old⟩ (fun k id start n region _ h =>
      ⟨h.1.grow id start n region.permissions region.kind, h.2.grow id start n region.permissions region.kind⟩)
  exact kept.2.exitStage kept.1.handler kept.1.sockets kept.1.init kept.1.quiet off
    (growth.quiet.current.trans current) (by simpa only [KernelData.task?,growth.quiet.tasks] using found) accepted

theorem step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (old : AllEntriesBacked s.external) (step : Engine.step P s d = .next u es) :
    AllEntriesBacked u.external := by
  cases d with
  | run i =>
    have rows := Pid1Cases.run_frame mi step
    exact old.same rows.tables rows.opened
  | schedule t =>
    have rows := (schedule mi step).rows
    exact old.same rows.tables rows.opened
  | network id event =>
    have tables := (network_child_tables step).2.2.2.2.1
    intro key table got n entry slot
    have prev := old key table (by simpa only [KernelData.fileTable?,tables] using got) n entry slot
    have view := congrArg (fun v : EngineProjection.EngineSocketView => (v.file entry.openFileId).isSome)
      (EngineProjection.network_view step)
    simpa only [EngineProjection.engineSocketView,Option.isSome_map,prev] using view
  | resume tid answers =>
    obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
    obtain ⟨_,facts⟩ := mi.procs
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    obtain ⟨_,last,body,eq⟩ := Resume.run_value ran
    obtain ⟨_,_,_,_,rows⟩ := Fields.PeerPages.Retry.growing_descriptors mi.peerPages ready mi.pid1.noKvm
      mi.sockets (facts.waits tid) body
    change AllEntriesBacked r.kernel
    rw [eq]
    exact old.of_rows (.of_eq rows.passive.tables) rows.entries
  | reply answers =>
    cases reply mi step with
    | syscall call r pending ran =>
      have post := old.handler inv mi call ran
      have after : Completion r.kernel u.external := by assumption
      exact post.same after.rows.tables after.rows.opened
    | exit r current found phase ran =>
      have post := advance mi old current found phase ran
      have after : Completion r.kernel u.external := by assumption
      exact post.same after.rows.tables after.rows.opened
    | start =>
      have rows : ScheduleRows.Kept s.external u.external := by assumption
      exact old.same rows.tables rows.opened
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from accepted mi step).elim

/-- Replay descriptor preservation using the source machine facts of each already executed edge. -/
theorem of_prefix {h s} (reached : Reached installed h s) :
    ∀ {w}, Invariant installed h s w → (∀ e ∈ h, MachineInv e.before) → AllEntriesBacked s.external := by
  induction reached with
  | boot _ loaded => exact fun _ _ => AllEntriesBacked.boot loaded
  | @snoc h s d u es _ step ih =>
    intro w inv sources
    let e := Edge.mk s d u es
    obtain ⟨v,prior⟩ := inv.prefix h.length e (by simp [e])
    have before : Invariant installed h s v := by simpa only [List.take_left] using prior
    exact AllEntriesBacked.step before (sources e (by simp [e])) (ih before
      (fun x mem => sources x (List.mem_append_left _ mem))) step

end ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
