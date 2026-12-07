import ProvableZdr.Gate.Contracts.Wire.FailRegion
import ProvableZdr.Gate.Contracts.CallSetup.JumpArrival
import ProvableZdr.Gate.Contracts.Wire.WriteRegionTransfers
import ProvableZdr.Gate.Contracts.CallSetup.RetStep

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess Proof.CallSetup

private def beforeNextMarker (pc : Nat) : Prop := pc ∈ failMain ∨ pc = 0x400083 ∨ pc = 0x400b5d

private instance (n : Nat) : Decidable (beforeNextMarker n) := by unfold beforeNextMarker; infer_instance

private theorem fail_landed {h u} (active : Control.selected u) (clear : enterSite u = none)
    (pc : beforeNextMarker u.RIP.toNat) : SiteControl FailLocation h u := by
  refine site_control_selected (allowed := FailLocation) active (.inl ?_)
  rcases pc with main | cleanup | read
  · exact main
  · simp [enterSite,active.1,active.2,cleanup,ReleasePC.failHeaders] at clear
  · simp [enterSite,active.1,active.2,read,ReleasePC.failHeaders] at clear

/-- Both outcomes of every conditional branch, the failed write's jump to
the epilogue, and the two jumps to the next site markers. -/
theorem fail_jump_control {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    {f : JumpForm} (listed : (s.RIP.toNat,f) ∈ failJumps)
    (step : Engine.step P s (.run i) = .next u es) (clear : enterSite u = none) :
    SiteControl FailLocation (h ++ [⟨s,.run i,u,es⟩]) u := by
  have table : ∀ p ∈ failJumps, 0x400000 ≤ p.1 ∧ p.1 < 0x407000 ∧ p.2.check (BitVec.ofNat 64 p.1) = true ∧
      beforeNextMarker (p.2.target (BitVec.ofNat 64 p.1)).toNat ∧
      (p.2.conditional = true → beforeNextMarker (p.1 + p.2.length)) := by decide +kernel
  obtain ⟨lo,hi,code,jumped,fall⟩ := table _ listed
  simp only [BitVec.ofNat_toNat] at code jumped
  obtain ⟨next,dst⟩ := checked_site_jump (post := beforeNextMarker) inv active f lo hi code jumped fall step
  exact fail_landed next clear dst

/-- Each fail writer pushes one of the two measured continuations. -/
theorem fail_call_control {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (writer : s.RIP.toNat = 0x40107b ∨ s.RIP.toNat = 0x40116a)
    (step : Engine.step P s (.run i) = .next u es) :
    SiteControl FailLocation (h ++ [⟨s,.run i,u,es⟩]) u := by
  have direct : gateCallLength s.RIP.toNat = some 5 := by rcases writer with p | p <;> rw [p] <;> decide +kernel
  have target : relativeBranchAt s.RIP.toNat = some writePrelude.entry := by
    rcases writer with p | p <;> rw [p] <;> decide +kernel
  obtain ⟨next,jump,f,tail,head,ret⟩ := direct_site_call inv active direct step
  have landed := Option.some.inj (jump.symm.trans target)
  refine site_control_selected (allowed := FailLocation) next (.inr ⟨.inl (landed ▸ writePrelude.begins),
    f,tail,head,?_⟩)
  rw [ret]
  change (s.RIP.toNat + 5) % 2^64 ∈ [0x401080,0x40116f]
  rcases writer with p | p <;> rw [p] <;> decide

/-- Between the CALL and RET, even the hidden SYSCALL context carries the
same frame and resumes at the measured wrapper return. -/
theorem fail_wrapper_control {h s w i u es f tail} (inv : Invariant installed h s w)
    (active : Control.selected s) (atPC : s.RIP ∈ writePrelude.sites ∨ s.RIP = writePrelude.issue)
    (head : callStack h = f :: tail) (origin : f.continuation.toNat ∈ [0x401080,0x40116f])
    (step : Engine.step P s (.run i) = .next u es) :
    SiteControl FailLocation (h ++ [⟨s,.run i,u,es⟩]) u := by
  exact write_wrapper_control inv active atPC head
    (fun _ _ saved wherePC => .inr ⟨wherePC,f,tail,saved,origin⟩) step

end ProvableZdr.Gate.Contracts.Wire
