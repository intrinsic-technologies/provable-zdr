import ProvableZdr.Gate.Proof.Machine.Quiet.RestKill
import ProvableZdr.Gate.Proof.Machine.Quiet.RestSwitch
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- A quiet PID-1 instruction preserves the child index, the process table and the absence
of a reaped child. If it issues kill, its saved arguments come from the measured kill
instruction in the source. Only the selected successor's PC and registers remain to check. -/
theorem parent_fields {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) (quiet : NoEmission h s d u es)
    (parent : parentInstruction ⟨s,d,u,es⟩ ≠ none)
    (visible : Control.selected u →
      KillCtx (h ++ [⟨s,d,u,es⟩]) u (Machine.ThreadContext.capture u) ∧
      (outstandingChild h ≠ none → ChildWindow u.RIP.toNat)) :
    KillCut installed (h ++ [⟨s,d,u,es⟩]) u ∧ ChildLifetime (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨pc, observed⟩ := Option.ne_none_iff_exists'.mp parent
  obtain ⟨i, decision, selected, _⟩ := parentInstruction_source observed
  change d = .run i at decision
  subst d
  have rows := (run_pid1_exits inv src.machine selected.1 step).2.processes
  have back : Back s.external u.external := run_back src.machine step
  have life := inv.endpoint.refined.lifetime
  refine ⟨⟨fun on site => (visible on).1.1 site, fun on site => (visible on).1.2 site, ?_⟩,
    lifetime_of_frames (e := ⟨s,.run i,u,es⟩) life (child_kept inv quiet)
      (back.domain life.domain (fun p live => rows ▸ live)) back ?_⟩
  · intro task entry found phase nr
    rcases Census.run_pid1_direct inv selected step task found with
      user | ⟨saved, pending, issued⟩ | ⟨_, trapped⟩ | ⟨_, exiting⟩
    all_goals rcases phase with calling | ⟨_, blocked⟩
    all_goals try solve | simp_all
    cases Task.Phase.syscall.inj (pending.symm.trans calling)
    obtain ⟨atPC, _, ret, row, _⟩ := Coverage.pid1SiteNumbers_of_ctx target.pid1Ctx
      _ _ found pending 62 nr
    have onlyKill : ∀ r ∈ Coverage.syscallRows, r.2 = 62 → r.1 = ReleasePC.killSyscall := by
      decide +kernel
    have pcEq : s.RIP = atPC := by
      have saved := congrArg (fun x : BitVec 64 => x - 2) (issued.ret.symm.trans ret)
      exact (BitVec.add_sub_cancel s.RIP 2).symm.trans (saved.trans (BitVec.add_sub_cancel atPC 2))
    obtain ⟨old, signal⟩ := inv.endpoint.refined.kill.syscall selected (pcEq ▸ onlyKill _ row rfl)
    have same : SameAttempts (monAt installed h) (monAt installed (h ++ [⟨s,.run i,u,es⟩])) := by
      rw [quiet.2.2.2.2]
      exact ⟨rfl, rfl, rfl⟩
    rw [issued.arguments]
    refine ⟨target_kept same target ?_ old, signal⟩
    intro tid _ live
    simpa only [KernelData.process?, rows] using live
  · intro tid tracked cur user
    exact (visible ⟨cur,user⟩).2 (by rw [tracked]; exact Option.some_ne_none tid)

end ProvableZdr.Gate.Proof.QuietRest
