import ProvableZdr.Gate.Proof.Machine.Extra.ResumeSafe
import ProvableZdr.Gate.Proof.Machine.Extra.WaitRetry
import ProvableZdr.Gate.Proof.Machine.Extra.RetryStop

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Attempt (SameTables sameTables_grow noKvm_of_tables)

/-- The complete raw retry of a matching zombie needs only that parent writes
in the grown address space cannot reach a past-EOF stop at this status word. -/
theorem zombie_retry_of_growth {h s w} (inv : Invariant installed h s w) {t entry child proc status addr answers why}
    (row : s.external.task? pid1 = some t) (blocked : t.phase = .blocked entry (.child (.pid child) addr 0))
    (off : s.external.current ≠ some pid1) (small : child.val < pidMaxLimit)
    (group : s.external.process? child.toProcessId = some proc) (parent : proc.parentThread = some pid1)
    (dead : proc.exitStatus = some status)
    (bounds : ∀ k, KernelFrame.Grows s.external k → k.pastEndStop? ⟨0⟩ .write addr.toNat 4 = none)
    (raw : Syscalls.run s.external answers (resume pid1) (Engine.cpuInfo P) = .error why) : Boot.QuietStop why := by
  let ctx : Context := ⟨s.external, answers, [], none, Engine.cpuInfo P⟩
  let body := withDriverReleaseOnCompletion pid1 (resumeStep pid1)
  have walk (k : KernelData) (packet : List Answer) (stop : Stop) (grow : KernelFrame.Grows s.external k)
      (ran : body.run {ctx with kernel := k, answers := packet, failedGrowths := some []} = .error stop) :
      CopyStop k stop ∧ (∀ sid start count left, stop = .input (.grewStack sid start count left) → packet ≠ []) := by
    let now : Context := {ctx with kernel := k, answers := packet, failedGrowths := some []}
    have tables := grow.induct_state (A := SameTables s.external) (SameTables.refl _) fun v id a n r _ old =>
      old.trans (sameTables_grow v id a n r.permissions r.kind)
    have current : k.current ≠ some pid1 := tables.current ▸ off
    have atTask : k.task? pid1 = some t := by simpa only [KernelData.task?, tables.tasks] using row
    have atGroup : k.process? child.toProcessId = some proc := by simpa only [KernelData.process?, tables.processes] using group
    by_cases interrupt : packet.head? = some .interrupt
    · have bad := quiet_wait4_interrupt (c := now) atTask blocked current (inv.endpoint.pid1Quiet.not_pending row) interrupt
      cases Except.error.inj (bad.symm.trans ran)
      exact ⟨⟨.input _, fun _ _ _ _ eq => by cases eq⟩, fun _ _ _ _ eq => by cases eq⟩
    · have scan := zombie_retry_body now rfl atTask blocked current interrupt
        (noKvm_of_tables inv.endpoint.noKvm tables.openFiles tables.kvm) small atGroup parent dead ran
      exact zombie_scan now (inv.endpoint.refined.machine.images.taskSpace _ row) atGroup parent dead
        (by simp [now]) (bounds k grow) scan
  change runOutcome s.external answers (Outcome.returns <$> growingStacks body) (Engine.cpuInfo P) = _ at raw
  simp only [runOutcome, StateT.run_map] at raw
  cases result : (growingStacks body).run ctx with
  | error stopped =>
    change (growingStacks body).run ⟨s.external, answers, [], none, Engine.cpuInfo P⟩ = _ at result
    rw [result] at raw
    cases raw
    exact retry_stop (ctx := ctx)
      (fun k a stop grows err => (walk k a stop grows err).1.quiet)
      (fun k a sid start n left grows err => by
        have state := walk k a _ grows err
        exact ⟨state.2 _ _ _ _ rfl,state.1.upper _ _ _ _ rfl⟩) result
  | ok pair =>
    obtain ⟨_, final⟩ := pair
    change (growingStacks body).run ⟨s.external, answers, [], none, Engine.cpuInfo P⟩ = _ at result
    rw [result] at raw
    dsimp only [bind, Except.bind, Functor.map, Except.map] at raw
    split at raw <;> cases raw
    exact .input _

end ProvableZdr.Gate.Proof.Extra.KernelStop
