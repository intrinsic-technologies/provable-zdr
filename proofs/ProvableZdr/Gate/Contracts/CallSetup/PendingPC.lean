import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs LinuxUser.Machine

private theorem user_phase {p : Task.Phase} (yes : p.isUser = true) : p = .user := by
  cases p <;> first | rfl | contradiction

/-- The CPU waits at LSTAR after any of the 26 measured system calls. -/
theorem measured_syscall_kernel_pc {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (placed : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) : u.RIP = syscallEntry := by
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
  have ran := Syscall.engineStep_syscall s pid1 ref.task i active.1 (TaskAt.lookup ref.toTaskAt) (user_phase ref.user) ref.spacePresent
    ((m.gateAt active lo hi).ready single i) setup.lstar setup.sce encoded bound
  cases (Step.Result.next.inj (step.symm.trans ran)).1
  exact setup.lstar

/-- No scheduler choice, network input, timer or reap changes the waiting
CPU's instruction pointer before its current pending call receives a reply. -/
theorem pending_nonreply_pc {s u d es task entry} (current : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (other : ∀ a, d ≠ .reply a) (step : Engine.step P s d = .next u es) : u.RIP = s.RIP := by
  cases d with
  | reply a => exact (other a rfl).elim
  | run i => rw [VM.engine_run_pending i current found phase] at step; contradiction
  | resume tid a => rw [VM.engine_resume_pending tid a current found phase] at step; contradiction
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current current found (.inr ⟨entry,phase⟩)] at step
      cases step
      rfl
    · rw [VM.engine_schedule_other_pending current found phase eq] at step
      contradiction
  | trigger file a =>
    rcases VM.engine_trigger_every P s file a with fail | ⟨_,_,_,_,_,_,_,actual,_⟩
    · rw [fail] at step; contradiction
    · cases (Step.Result.next.inj (step.symm.trans actual)).1
      rfl
  | network id a =>
    exact congrArg (fun v => v.machine.RIP) (EngineProjection.network_view step)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    simp only [Engine.step] at step
    split at step <;> try contradiction
    split at step <;> cases step <;> rfl

end ProvableZdr.Gate.Proof.CallSetup
