import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkRunCore
import ProvableZdr.Gate.Contracts.Receive.MainStackLoad

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Contracts.Wire

/-- The main frame's stack pointer. -/
theorem main_rsp (p : Premises) {h s w} (inv : Invariant installed h s w)
    (active : Control.selected s) (body : Receive.MainRows.InMainBody s.RIP.toNat) :
    s.regValue .rsp = 0x44bfa0 :=
  Receive.gateMain_body_rsp p.coverage p.onlyStart @Pid1Phase.reply @Pid1Phase.resume p.liveFrames
    p.retAligned Receive.pid1VisibleKept_closed p.machine inv active body


theorem Walk.run (p : Premises) : RunStep := by
  intro h s w i u es inv active step walk
  apply Walk.run_of inv (p.machine inv) active step walk (skel p inv) (p.prep inv) ?_
    (p.switch inv active) (ret_top p inv active) (into_walk p inv active step)
  intro mem
  apply main_rsp p inv active
  rcases List.mem_append.mp mem with main | special
  · exact main_body (List.all_eq_true.mp mainPCs_checked _ main)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with pc | pc | pc <;> rw [pc] <;> exact ⟨by decide, by decide, by decide⟩

end ProvableZdr.Gate.Proof.Pid1Entries
