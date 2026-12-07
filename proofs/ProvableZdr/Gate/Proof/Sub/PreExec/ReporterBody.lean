import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPathProgress

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs Census
open Extra Extra.ChildTrack ChildExecPath CallSetup

/-- A byte store needs a writable stack byte, regardless of the value being stored. -/
theorem marker_store_runs {s : KernelState} {tid} (owner : KernelData.UserExecution s.external tid)
    (mem : ForkMemory s tid) (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (pc : s.RIP = 0x405db8) (sp : s.regValue .rsp = 0x4479d0) : PathState.Runs s i := by
  let addr := fun t : KernelState => t.regValue .rsp + (0x1e0 : BitVec 64)
  have access : Accessible .Memory_Write s.external (addr s) 1 := by
    change Accessible _ _ (s.regValue .rsp + 0x1e0) 1
    rw [sp]
    refine mem.access owner _ (.inr rfl) ?_
    exact fun j hj => (by decide +kernel : ∀ k : Fin 1, Pid1BssAddress (0x447bb0 + k.val)) ⟨j, hj⟩
  have bound : (addr s).toNat + 1 ≤ LinuxUserProofs.Memory.userLimit := by
    dsimp [addr]; rw [sp]; decide
  have pre := (forAllInputs_dataStorePre (addr := addr) (len := 1) (s := attemptState s i.bits) pc).mpr ⟨bound, access⟩
  obtain ⟨u, ran, _⟩ := census_run F4011a0P19.row405db8 owner (user_execution_lookup owner)
    (mem _ (TaskAt.lookup owner.toTaskAt)).1 i ready pc pre
  exact ⟨u, _, ran⟩

/-- All 26 reporter body instructions. The status load takes its operand from the
held reporter row. Progress of the later write CALL does not depend on the saved fd. -/
theorem reporter_body_runs {s : KernelState} {tid p j} (held : Holds rules tid p (.reporter j) s)
    (small : p.statusFd < 8) (owner : KernelData.UserExecution s.external tid) (mem : ForkMemory s tid)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (body : s.RIP.toNat ∈ failPcs) (sp : s.regValue .rsp = 0x4479d0) : PathState.Runs s i := by
  have cover := reporter_body_coverage _ body
  have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (by simp)
  rw [repr] at cover
  have user := user_execution_lookup owner
  have image := (mem _ (TaskAt.lookup owner.toTaskAt)).1
  rcases cover with reg | load | store | call | jump
  · obtain ⟨site, _⟩ := Option.isSome_iff_exists.mp reg
    have hit := BitVec.toNat_inj.mp site.pc.symm
    obtain ⟨u, ran, _⟩ := census_run site.row owner user image i ready hit (site.guard _ hit)
    exact ⟨u, _, ran⟩
  · obtain ⟨u, ran, _⟩ := reporter_load_step held small owner user image i ready (BitVec.toNat_inj.mp load)
    exact ⟨u, _, ran⟩
  · exact marker_store_runs owner mem i ready (BitVec.toNat_inj.mp store) sp
  · obtain ⟨site, _⟩ := Option.isSome_iff_exists.mp call
    have slot : pushAddr s = 0x4479c8 := by change s.regValue .rsp - 8 = _; rw [sp]; rfl
    obtain ⟨u, ran, _⟩ := region_call_step site.toRegionCall owner user image i ready rfl
      (by rw [slot]; decide) (by rw [slot]; refine mem.access owner _ (.inr rfl) ?_
                                 exact fun j hj => (by decide +kernel : ∀ k : Fin 8,
                                   Pid1BssAddress (0x4479c8 + k.val)) ⟨j, hj⟩)
    exact ⟨u, _, ran⟩
  · obtain ⟨site, _⟩ := Option.isSome_iff_exists.mp jump
    obtain ⟨u, ran, _⟩ := region_jump site.form owner user image i ready rfl site.checked
    exact ⟨u, _, ran⟩

end ProvableZdr.Gate.Proof.Sub.PreExec
