import ProvableZdr.Gate.Proof.AttestSiteSteps
import ProvableZdr.Gate.Contracts.CallSetup.PendingPC
import ProvableZdr.Gate.Contracts.CallSetup.EffectSite

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess LinuxUser.Machine CallSetup

/-! # Silent runs at the ATTEST site, row by row

`attest_runs_silent` reduces `AttestRunsSilent` to a coverage premise over a
list of certified rows: every PID 1 run at the site is at one of the rows'
PCs, at one of the 26 measured SYSCALL instructions, or is shown silent
otherwise (REP string rows and crypto executions). -/

private theorem user_phase' {p : Task.Phase} (yes : p.isUser = true) : p = .user := by
  cases p <;> first | rfl | contradiction

/-- An accepted run of the current PID 1 is a selected user state. -/
theorem run_selected {s i u es} (cur : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) : Control.selected s := by
  cases ex : s.external.userExecution? pid1 with
  | none => simp [Engine.step,cur,ex] at step
  | some ref =>
    have user := ref.user
    change ref.task.phase.isUser = true at user
    refine ⟨cur,?_⟩
    rw [show s.external.task? pid1 = some ref.task from (Option.some_get ref.present).symm]
    simpa using user

/-- A certified gate instruction row is silent. -/
theorem gate_row_silent {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) : CensusSilent s u es := by
  obtain ⟨ref,existsRef,_⟩ := m.user active
  have region := row.range
  rw [←atPC] at region
  have gate := m.gateAt active region.1 region.2.1
  have guards := gate.pre (atPC.symm ▸ row.placed) i
  rw [atPC] at guards
  have text := m.fetch active row.text
  have ⟨encoded,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from atPC ▸ text)
    (refusalFree_ne_nil row.free) row.short
  obtain ⟨v,one,_,_,mem⟩ := engineStep_of_stepExact s pid1 ref i existsRef (gate.ready region.2.2 i)
    (row.model _ _) (row.exactModel _ _) text (row.guard _ guards) (refusal_of_codeAt s row.bytes row.free encoded low)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (one.symm.trans run)
  exact ⟨rfl,by rw [mem,applyWrites_byteStores]⟩

/-- A measured SYSCALL instruction is silent. -/
theorem measured_syscall_silent {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (placed : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) : CensusSilent s u es := by
  let check (n : Nat) := let off := n-0x400000
    decide (chunkedRead Img.textSection.bytes off 2 = [0x0f,0x05] ∧ off+2 ≤ Img.textSection.bytes.size ∧
      Img.textSection.address + BitVec.ofNat 64 off = BitVec.ofNat 64 n ∧
      0x400000 ≤ n ∧ n < 0x407000 ∧ n ∉ ReleasePC.repeatString)
  have checked : (syscallPCs.map BitVec.toNat).all check = true := by decide +kernel
  have ⟨bytes,bounds,base,lo,hi,single⟩ := of_decide_eq_true
    (show decide _ = true from List.all_eq_true.mp checked _ (List.mem_map.mpr ⟨_,placed,rfl⟩))
  have text := Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
    _ 2 bytes (by decide) bounds (by simpa using base)
  obtain ⟨ref,_,_⟩ := m.user active
  obtain ⟨encoded,bound⟩ := codeAt_of_codeIn (m.fetch active text) (by decide) (by decide)
  have setup := m.syscall active
  have ran := Syscall.engineStep_syscall s pid1 ref.task i active.1 (TaskAt.lookup ref.toTaskAt)
    (user_phase' ref.user) ref.spacePresent ((m.gateAt active lo hi).ready single i) setup.lstar setup.sce encoded bound
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
  exact ⟨rfl,rfl⟩

end ProvableZdr.Gate.Proof
