import ProvableZdr.Gate.Contracts.Receive.AttestSiteOrigin
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge

/-- The unconditional ATTEST prologue enters gate_phase outside the range
in which the parent may run with an outstanding child. -/
private def attestPrologue : List (BitVec 64) :=
  [0x400d32,0x400d39,0x400d40,0x400d45,0x400d48,0x400014,0x400016,0x400019,0x400020]

private theorem attest_prologue_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP ∈ attestPrologue)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (u.RIP ∈ attestPrologue ∨ u.RIP = 0x4011a0) := by
  simp only [attestPrologue,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with pc | pc | pc | pc | pc | pc | pc | pc | pc
  · obtain ⟨sel,rip⟩ := attest_main_selected_next 0 m active pc step
    exact ⟨sel,.inl (by rw [rip]; decide)⟩
  · obtain ⟨sel,rip⟩ := attest_main_selected_next 1 m active pc step
    exact ⟨sel,.inl (by rw [rip]; decide)⟩
  · obtain ⟨sel,rip⟩ := attest_main_selected_next 2 m active pc step
    exact ⟨sel,.inl (by rw [rip]; decide)⟩
  · obtain ⟨sel,rip⟩ := attest_main_selected_next 3 m active pc step
    exact ⟨sel,.inl (by rw [rip]; decide)⟩
  · obtain ⟨_,_,sel,rip,_,_,_⟩ := direct_call_exec (dest := 0x400014) m active
      (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel) step
    exact ⟨sel,.inl (by rw [rip]; decide)⟩
  · obtain ⟨sel,rip⟩ := ReqEndRows.step400014 m active pc step
    exact ⟨sel,.inl (by rw [rip]; decide)⟩
  · obtain ⟨sel,rip⟩ := ReqEndRows.step400016 m active pc step
    exact ⟨sel,.inl (by rw [rip]; decide)⟩
  · obtain ⟨sel,rip⟩ := ReqEndRows.step400019 m active pc step
    exact ⟨sel,.inl (by rw [rip]; decide)⟩
  · obtain ⟨_,_,sel,rip,_,_,_⟩ := direct_call_exec (dest := 0x4011a0) m active
      (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel) step
    exact ⟨sel,.inr rip⟩

/-- At a hidden PID-1 completion, the last ATTEST marker was executed by
the sole task and loaded the measured session address into RDI. -/
theorem attest_hidden_session_origin (kept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (site : siteAt h s = .attest)
    (clear : enterSite s = none) (hidden : Control.scrubContext s = none) :
    ∃ pre first tail cursor, h = pre ++ first :: tail ∧ Invariant installed pre first.before cursor ∧
      enterSite first.before = some .attest ∧ (∀ e ∈ tail, enterSite e.before = none) ∧
      Solo pid1 first.after ∧ parentInstruction first = some 0x400d32 ∧
      first.after.RIP = 0x400d39 ∧ first.after.regValue .rdi = 0x44e040 := by
  obtain ⟨pre,first,tail,cursor,rfl,atFirst,mark,silent,origin⟩ := attest_site_session_origin inv site clear
  refine ⟨pre,first,tail,cursor,rfl,atFirst,mark,silent,?_⟩
  rcases origin with hit | ⟨tid,child⟩
  · exact hit
  · exfalso
    refine no_child_at_prologue kept machine (outside := 0x4011a0) (by decide +kernel)
      attest_prologue_step inv child ?_ hidden
    intro s0 path
    cases path with
    | cons =>
      obtain ⟨active,rip⟩ := attest_marked mark
      refine ⟨_,Control.activeContext active.1 active.2,?_⟩
      change s0.RIP ∈ attestPrologue
      have pc : s0.RIP = 0x400d32 := rip
      rw [pc]
      decide

end ProvableZdr.Gate.Proof.Receive
