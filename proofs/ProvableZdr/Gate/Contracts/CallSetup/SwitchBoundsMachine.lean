import ProvableZdr.Gate.Census.NonPid1Frame
import ProvableZdr.Gate.Census.FrameTable
import ProvableZdr.Gate.Census.RunCensus

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Census

private def tables : List GateJumpTable := [.mainOp, .mainTag, .mainPhase, .phase, .panicFormat]

set_option maxRecDepth 16384 in
private theorem guard_source {h s w u v i es} (cov : GateTransferCoverage)
    (inv : Invariant installed h s w) (active : Control.selected s)
    (full : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v)
    {target : BitVec 64} (arrived : parentAt u target) (inside : target.toNat ∈ switchInteriorPCs) :
    s.RIP.toNat ∈ switchGuardPCs := by
  have listed : ∀ n ∈ switchInteriorPCs, ∃ j ∈ tables, ∃ k : Fin (switchPath j).steps,
      ((switchPath j).pc (k.val+1)).toNat = n := by decide +kernel
  obtain ⟨j, _, k, matched⟩ := listed _ inside
  have placed : parentAt u ((switchPath j).pc (k.val+1)) := BitVec.toNat_inj.mp matched ▸ arrived
  have protectedPath : ProtectedInterior (switchPath j) := by cases j <;> (unfold ProtectedInterior; decide +kernel)
  have single : ∀ x : Fin (switchPath j).steps,
      ((switchPath j).pc (x.val+1)).toNat ∉ ReleasePC.repeatString := by cases j <;> decide +kernel
  let e : Edge := ⟨s,.run i,u,es⟩
  have entry : (switchPath j).arrival e k.val := by
    apply Classical.byContradiction
    intro bad
    exact NoExceptionalIncoming.of_transfers protectedPath single cov full
      ⟨h,e,[],w,rfl,inv,k,placed,bad⟩
  have recorded : parentInstruction e = some s.RIP := by simp [e, parentInstruction, active.1, active.2]
  rcases entry with ⟨quiet, _⟩ | ⟨prev, _⟩
  · simp [recorded] at quiet
  · have pc := Option.some.inj (recorded.symm.trans prev)
    rw [pc]
    exact (by cases j <;> decide +kernel :
      ∀ x : Fin (switchPath j).steps, ((switchPath j).pc x.val).toNat ∈ switchGuardPCs) k

private theorem guard_step (cover : GateTransferCoverage) (handlers : Pid1HandlerPremises)
    {h s w d u es v} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (full : Invariant installed (h ++ [⟨s,d,u,es⟩]) u v) (old : SwitchGuarded s) : SwitchGuarded u := by
  intro ctx seen
  by_cases inside : ctx.RIP.toNat ∈ switchInteriorPCs
  · by_cases own : ∃ i, d = .run i ∧ Control.selected s
    · obtain ⟨i,rfl,active⟩ := own
      rcases pid1_run_row_or_syscall inv active step with row | ⟨task,entry,found,phase,_⟩
      · have selected : Control.selected u := ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
        obtain rfl := Option.some.inj (seen.symm.trans (Control.activeContext selected.1 selected.2))
        have source := guard_source cover inv active full (target := u.RIP)
          ⟨_,Control.activeContext selected.1 selected.2,rfl⟩ inside
        exact switchGuardedCtx_of_guard_step inv.endpoint.refined.machine active
          (old _ (Control.activeContext active.1 active.2)) source step
      · simp [Control.scrubContext,found,phase,bind,Option.bind] at seen
    · have frame := (nonPid1Frame_step handlers inv mi step (fun i eq sel => own ⟨i,eq,sel⟩)).1
      rcases frame.visible _ seen with prior | ⟨task,entry,val,found,held,rfl⟩
      · exact old _ prior
      · have saved := (Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 task found) held).continuation
        have excluded := List.all_eq_true.mp FrameTable.savedCont_not_switchInterior _ inside
        change (!savedContinuation entry.returnPoint.rip.toNat) = true at excluded
        simp [saved] at excluded
  · exact switchGuardedCtx_of_not_interior inside

/-- Recover the five table bounds from the actual guard instructions. A peer step
that reinstalls a completed syscall cannot install an interior guard PC. -/
theorem switchBounds_of_machine_frames (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (handlers : Pid1HandlerPremises) : SwitchBounds := by
  have guarded {h s} (reach : Reached installed h s) : ∀ {w}, Invariant installed h s w → SwitchGuarded s := by
    induction reach with
    | boot ok loaded =>
      intro w _ ctx seen
      have entry := (boot_machine (img := Img.image) rfl loaded).entry
      have pc := Control.bootContext entry (boot_pid1_process loaded).2 ctx seen
      apply switchGuardedCtx_of_not_interior
      rw [pc]
      decide
    | @snoc hist src d u es prev step ih =>
      intro v full
      obtain ⟨w,arch⟩ := full.prefix hist.length ⟨src,d,u,es⟩ (by simp)
      have prior : Invariant installed hist src w := by simpa using arch
      exact guard_step cover handlers prior (rmi prior) step full (ih prior)
  intro h s w inv active j atPC
  exact (guarded inv.reached inv).bound active j atPC

end ProvableZdr.Gate.Proof.CallSetup
