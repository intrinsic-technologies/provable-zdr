import ProvableZdr.Gate.Proof.Sub.ChildExecPath.PhaseFrame
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.DeliveryCPU
import ProvableZdr.Gate.Proof.Files.PrivateReturn

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack KernelFrame

theorem PhaseFrame.delivery {s u : KernelState} {id es out intr} (ready : Files.DeliveryReady s.external)
    (rseq : ∀ task, s.external.task? id = some task → task.rseq = none)
    (ran : Engine.deliverSignals P s id es intr = .next u out) :
    PhaseFrame s.external u.external ∧ (u.external.current = s.external.current ∨ u.external.current = none) := by
  obtain ⟨v,events,scan,returned⟩ := KernelFrame.delivery_end ready ran
  obtain ⟨phases,pick⟩ := PhaseFrame.scan scan
  cases atV : v.external.task? id with
  | some task =>
    rcases Files.unregistered_user_return atV (scan.unregistered id rseq task atV) returned with eq | eq
    · rw [eq]; exact ⟨phases,pick⟩
    · rw [eq]
      exact ⟨phases.trans (PhaseFrame.modify _ _ _ (fun _ _ => rfl)),pick⟩
  | none =>
    simp [Rseq.onUserReturn,Rseq.refreshIfNotified,atV] at returned
    obtain ⟨rfl,_⟩ := returned
    exact ⟨phases,pick⟩

/-- A signal scan that clears the current task cannot leave a child executing.
The saved contexts of survivors transfer through the same edge. -/
theorem ThreadRows.overlay {base s u tid} (old : ThreadRows base s tid)
    (phases : PhaseFrame s.external u.external) (pick : u.external.current = s.external.current ∨ u.external.current = none)
    (machine : u = {s with external := u.external}) : ThreadRows base u tid := by
  refine ⟨machine ▸ old.cpu.external _,machine ▸ old.setup.external _,phases.stored old.stored,?_⟩
  intro t found user cur
  obtain ⟨before,was,same⟩ := phases _ _ found (by simp [Task.exitWork,user])
  rcases pick with atOld | idle
  · obtain ⟨ready,row⟩ := old.live _ was (same.symm.trans user) (atOld.symm.trans cur)
    exact machine ▸ ⟨EngineProjection.ready_replaceKernel s u.external 0 true ready,row⟩
  · rw [idle] at cur; contradiction

theorem ThreadRows.delivery {base s u tid id es out intr} (old : ThreadRows base s tid)
    (restart : ∀ n code, intr = some (n,code) → ThreadRows base (Engine.settleInterrupted s n code none) tid)
    (ready : Files.DeliveryReady s.external) (rseq : ∀ task, s.external.task? id = some task → task.rseq = none)
    (ran : Engine.deliverSignals P s id es intr = .next u out) : ThreadRows base u tid := by
  obtain ⟨phases,pick⟩ := PhaseFrame.delivery ready rseq ran
  rcases delivery_cpu ready ran with eq | ⟨n,code,someIntr,eq⟩
  · exact old.overlay phases pick eq
  · exact (restart n code someIntr).overlay phases pick eq

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
