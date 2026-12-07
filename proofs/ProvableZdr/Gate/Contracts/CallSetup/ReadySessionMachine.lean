import ProvableZdr.Gate.Contracts.CallSetup.CensusPath
import ProvableZdr.Gate.Contracts.CallSetup.ReadySession

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Census.F4011a0P00

private def readyPath : InstructionPath :=
  ⟨fun j => ([0x4011b1,0x4011b4,0x4011b7,0x4011ba,0x4012ad,0x4012b3,
    0x4012b9,0x4012bf,0x4012c5,0x4012cf,0x4012d9,0x4012e0] : List (BitVec 64)).getD j 0,11⟩

set_option maxRecDepth 32768 in
private theorem readyRowsChecked : ∀ j : Fin readyPath.steps, All.allEntries.all (pathRowCheck readyPath j) = true := by
  decide +kernel

private theorem keepRow {h s u i es} (row : GateEffectSite)
    (m : Control.MachineControl h s) (sel : Control.selected s) (pc : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es)
    (keeps : ∀ t, Component.reg 3 ∉ (row.effect t).components) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx := by
  obtain ⟨hold,ext⟩ := row.step m sel pc run
  exact ⟨by unfold KernelTables; rw [ext],hold.agrees.agree (.reg 3) (keeps _) rfl⟩

private theorem keepJump {h s u i es} {pc : BitVec 64} (f : JumpForm)
    (m : Control.MachineControl h s) (sel : Control.selected s) (ip : s.RIP = pc)
    (run : Engine.step P s (.run i) = .next u es)
    (lo : 0x400000 ≤ pc.toNat) (hi : pc.toNat < 0x407000) (ok : f.check pc = true) :
    KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx := by
  obtain ⟨ext,gprs,_⟩ := f.step m sel (ip ▸ lo) (ip ▸ hi) (ip ▸ ok) run
  exact ⟨by unfold KernelTables; rw [ext],by simp [State.regValue,gprs]⟩

private theorem readyKeep {h s u i es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es)
    (pcs : s.RIP ∈ [0x4011b4,0x4011b7,0x4011ba,0x4012ad,0x4012b3,0x4012b9,
      0x4012bf,0x4012c5,0x4012cf,0x4012d9]) : KernelTables s u ∧ u.regValue .rbx = s.regValue .rbx := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pcs
  rcases pcs with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · obtain ⟨tables,_,rbx,_⟩ := dispatcher_lea_effect m sel ip run
    exact ⟨tables,rbx⟩
  · obtain ⟨tables,regs,_⟩ := dispatcher_cmp_effect m sel ip run
    exact ⟨tables,regs .rbx⟩
  · obtain ⟨tables,regs,_⟩ := dispatcher_ja_effect m sel ip run
    exact ⟨tables,regs .rbx⟩
  · exact keepRow row4012ad m sel ip run (by intro t; change _ ∉ [Component.flags,.rip]; decide)
  · exact keepJump (.jcc32 4 0x1926) m sel ip run (by decide) (by decide) (by decide +kernel)
  · exact keepRow row4012b9 m sel ip run (by intro t; change _ ∉ [Component.flags,.rip]; decide)
  · exact keepJump (.jcc32 5 0x4518) m sel ip run (by decide) (by decide) (by decide +kernel)
  · exact keepRow row4012c5 m sel ip run (by intro t; change Component.reg 3 ∉ [Component.mem _ _,.rip]; simp)
  · exact keepRow row4012cf m sel ip run (by intro t; change _ ∉ [Component.reg 0,.rip]; decide)
  · exact keepRow row4012d9 m sel ip run (by intro t; change Component.reg 3 ∉ [Component.mem _ _,.rip]; simp)

/-- READY reaches its output buffer with the same session that was passed to gate_phase. -/
theorem readySession_on {h s w} (pm : PastMachine h) (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4012e0) : s.regValue .rbx = 0x44e040 := by
  have runField : ∀ (j : Fin readyPath.steps), 0 ≤ j.val → ∀ {h t w i u es}, PastMachine h →
      Invariant installed h t w → Control.selected t → t.RIP = readyPath.pc j.val →
      (0 < j.val → t.regValue .rbx = 0x44e040) → Engine.step P t (.run i) = .next u es →
      KernelTables t u ∧ u.regValue .rbx = 0x44e040 := by
    intro j _ h t w i u es q prior sel ip old run
    by_cases zero : j.val = 0
    · have start : t.RIP = 0x4011b1 := ip.trans (by rw [zero]; rfl)
      obtain ⟨tables,rbx,_⟩ := dispatcher_mov_effect prior.endpoint.refined.machine sel start run
      exact ⟨tables,rbx.trans (Receive.gate_phase_session_on q.1 q.2 prior sel start)⟩
    · have pos : 0 < j.val := Nat.pos_of_ne_zero zero
      have pcs : ∀ k : Fin readyPath.steps, 0 < k.val → readyPath.pc k.val ∈
          [0x4011b4,0x4011b7,0x4011ba,0x4012ad,0x4012b3,0x4012b9,0x4012bf,0x4012c5,0x4012cf,0x4012d9] := by decide
      obtain ⟨tables,rbx⟩ := readyKeep prior.endpoint.refined.machine sel run (ip ▸ pcs j pos)
      exact ⟨tables,rbx.trans (old pos)⟩
  exact (field_of_path_steps_when (b := readyPath) PastMachine (fun q => PastMachine.trunc q)
    (fun q iv => PastMachine.not_of_rows (by decide +kernel) readyRowsChecked q iv) 0
    (fun _ t => t.regValue .rbx = 0x44e040)
    (by decide +kernel) (fun view v => (Receive.register_view view _).trans v) runField pm inv
    (k := 11) (by decide) (by decide) ⟨_,Control.activeContext active.1 active.2,pc⟩).2

theorem readySession_of_machine (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (_sb : SwitchBounds) : ReadySession :=
  fun inv active pc => readySession_on (PastMachine.of_global rmi cover inv) inv active pc

end ProvableZdr.Gate.Proof.CallSetup
