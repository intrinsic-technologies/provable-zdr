import ProvableZdr.Gate.Proof.Pid1Prov.PrepSource
import ProvableZdr.Gate.Proof.Pid1Prov.PrepSites

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1
open Spec Spec.Gate LinuxUser LinuxUserPrelude Census.Prov Launch

private theorem writeSetup_at_call {h s} (prep : PrepInv h s) (on : Control.selected s)
    (pc : s.RIP = 0x403379) : WriteSetupState h s := by
  have away {pcs : List (BitVec 64)} (mem : s.RIP ∈ pcs) (skip : (0x403379 : BitVec 64) ∉ pcs) : False :=
    skip (pc ▸ mem)
  have user (c : KernelData.PendingSyscall s.external pid1) : False := by
    have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
    have selected := on.2
    rw [task] at selected
    simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at selected
  have noMemset {dst count} (m : MemsetStage dst count s) : False := by
    have high : 0x4066d0 ≤ s.RIP.toNat := by
      cases m <;> first | (rename_i ip; rw [ip]; decide) | (first | assumption | simp_all)
    rw [pc] at high
    exact (by decide : ¬ 0x4066d0 ≤ (0x403379 : BitVec 64).toNat) high
  have ctx := Control.activeContext on.1 on.2
  cases prep with
  | withChild _ _ _ outside | outside _ _ outside =>
    exact (outside _ ctx (by change s.RIP.toNat ∈ _; rw [pc]; decide +kernel)).elim
  | inRbxPre _ _ _ st =>
    have mem : s.RIP.toNat ∈ rbxPrePCs := st.1
    rw [pc] at mem
    exact ((by decide +kernel : (0x403379 : BitVec 64).toNat ∉ rbxPrePCs) mem).elim
  | inRbxBody _ st =>
    exact ((by decide +kernel : 0x403379 ∉ rbxBodyPCs) (by simpa [pc] using st.inPCs)).elim
  | atClockEntry _ _ rip _ => rw [pc] at rip; contradiction
  | inPrep stage =>
    cases stage with
    | pipes p =>
      cases p with
      | prePipe1 _ _ pcs _ _ _ _ _ _ _ => exact (away pcs (by decide)).elim
      | inMemset1 _ _ st _ _ _ _ _ | inMemset2 _ _ st _ _ _ _ _ => exact (noMemset st).elim
      | inPipe2Pre _ _ _ st _ _ => exact (away st.pc (by decide)).elim
      | inPipe2Pending _ _ pend _ => obtain ⟨c, _⟩ := pend.call; exact (user c).elim
      | inPipe2Ret _ _ _ rip _ _ _ _ _ => rw [pc] at rip; cases ‹Pipe2Which› <;> contradiction
      | postPipe which _ _ _ _ _ body => cases which <;> exact (away body.1 (by decide)).elim
    | format f =>
      cases f with
      | f1 st | f2 st => exact (away st.inPCs (by decide +kernel)).elim
    | writeSetup st => exact st
    | inWritePre _ _ ex =>
      obtain ⟨_,_,_,_,_,_,_,st,_⟩ := ex
      exact (away st.pc (by decide)).elim
    | inWritePending _ ex => obtain ⟨_,_,_,_,pend⟩ := ex; obtain ⟨c,_⟩ := pend.call; exact (user c).elim
    | inWriteRet _ _ _ rip _ _ _ _ _ _ => rw [pc] at rip; contradiction
    | postWrite _ st | wipeClose _ st | toClock st => exact (away st.inPCs (by decide +kernel)).elim
    | inClosePre _ _ ex =>
      obtain ⟨_,_,_,_,_,st,_⟩ := ex
      exact (away st.pc (by decide)).elim
    | inClosePending _ ex => obtain ⟨_,_,_,pend⟩ := ex; obtain ⟨c,_⟩ := pend.call; exact (user c).elim
    | inCloseRet _ _ rip _ _ _ => rw [pc] at rip; contradiction

/-- At the child-stdin CALL, RDI names the first pipe's recorded write end. -/
theorem stdinCallerPipe {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x403379) :
    ∃ f id, descriptorFile? s pid1 ((s.regValue .rdi).setWidth 32).toNat = some f ∧
      f.target = .pipe id := by
  have ip : s.RIP = 0x403379 := BitVec.eq_of_toNat_eq pc
  obtain ⟨id, fd, _, pipe, _, arg⟩ := (writeSetup_at_call (Pid1Prov.prepInv_of_source inv src) sel ip).p3
  obtain ⟨f, found, target, _⟩ := pipe.wrExist
  have bound : fd < 2^32 := Nat.lt_trans pipe.fd0Lt (by decide : 8 < 2^32)
  rw [arg (by rw [ip]; decide)]
  exact ⟨f, id, by simpa [Nat.mod_eq_of_lt bound] using found, target⟩

end ProvableZdr.Gate.Proof.Sub.ParkedPid1
