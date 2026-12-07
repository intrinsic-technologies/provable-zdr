import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeClosing

/-! # From a cleared positive descriptor to the measured close instruction -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeClosing
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000


private theorem issue {fd h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x400232) (arg : s.regValue .rdi = BitVec.ofNat 64 fd)
    (run : Engine.step P s (.run i) = .next u es) : State fd u := by
  obtain ⟨task,entry,found,phase,call,_⟩ := F400220.step400232 inv on pc run
  have ip : (Pid1Prov.savedIssueContext entry).RIP = 0x400232 := by
    change entry.returnPoint.rip - 2 = _
    rw [call.ret,pc]; decide
  intro ctx here
  obtain rfl := Here.unique here (show Here u (Pid1Prov.savedIssueContext entry) from .inr ⟨task,entry,found,.inl phase,rfl⟩)
  exact ⟨.p400232,ip,(congrArg Syscalls.RawArguments.arg1 call.arguments).trans arg,fun no => nomatch no⟩

theorem run {fd h s w i u es} (small : fd ≤ 7) (inv : Invariant installed h s w) (on : Control.selected s)
    (old : State fd s) (step : Engine.step P s (.run i) = .next u es) : State fd u := by
  obtain ⟨p,pc,arg,guard⟩ := old _ (here_capture on)
  change s.RIP = p.pc at pc
  by_cases sys : p = .p400232
  · subst p; exact issue inv on pc arg step
  have onU : Control.selected u := by
    rcases pid1_run_row_or_syscall inv on step with row | ⟨_,_,_,_,iss⟩
    · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
    · have off : p ≠ .p400232 → p.pc.toNat ∉ syscallPCs.map BitVec.toNat := by cases p <;> decide +kernel
      exact (off sys (pc ▸ List.mem_map_of_mem iss.site)).elim
  have keep : (regsAt p.pc.toNat).any (fun rs => decide (Syntax.Reg.rdi ∉ rs)) = true := by
    revert sys; cases p <;> decide +kernel
  have value := (reg_kept keep inv on (congrArg BitVec.toNat pc) step).trans arg
  have positive : ((BitVec.ofNat 64 fd) &&& (BitVec.ofNat 64 fd)).msb = false := by
    have vals : fd = 0 ∨ fd = 1 ∨ fd = 2 ∨ fd = 3 ∨ fd = 4 ∨ fd = 5 ∨ fd = 6 ∨ fd = 7 := by omega
    rcases vals with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  change s.regValue .rdi = BitVec.ofNat 64 fd at arg
  intro ctx here
  obtain rfl := here_selected onU here
  cases p with
  | p400220 =>
    exact ⟨.p400222,(F400220.step400220 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p400222 =>
    exact ⟨.p400224,(F400220.step400222 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p400224 =>
    exact ⟨.p400227,(F400220.step400224 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p400227 =>
    exact ⟨.p40022a,(F400220.step400227 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p40022a =>
    exact ⟨.p40022d,(F400220.step40022a inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p40022d =>
    exact ⟨.p400232,(F400220.step40022d inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p400232 =>
    exact (sys rfl).elim
  | p400487 =>
    exact ⟨.p40048d,(F400400.step400487 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p40048d =>
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb :=
      (F400400.row40048d.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    exact ⟨.p400490,(F400400.step40048d inv on pc step).2.2.1,value,fun _ => (arg ▸ flag).trans positive⟩
  | p400490 =>
    have sign := guard rfl
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at sign
    have jump := (Receive.jumpForm_step_exact (.jcc8 9 0x32) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 9 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 9 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by simp [condHolds,sign]
    rw [taken,pc] at jump
    exact ⟨.p4004c4,jump,value,fun no => nomatch no⟩
  | p4004c4 =>
    exact ⟨.p4004c7,(F400400.step4004c4 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p4004c7 =>
    exact ⟨.p400220,(F400400.step4004c7 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p400699 =>
    exact ⟨.p40069f,(F4005f0.step400699 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p40069f =>
    exact ⟨.p4006a2,(F4005f0.step40069f inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p4006a2 =>
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb :=
      (F4005f0.row4006a2.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    exact ⟨.p4006a5,(F4005f0.step4006a2 inv on pc step).2.2.1,value,fun _ => (arg ▸ flag).trans positive⟩
  | p4006a5 =>
    have sign := guard rfl
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at sign
    have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xb9) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,sign]
    rw [taken,pc] at jump
    exact ⟨.p4006a7,jump,value,fun no => nomatch no⟩
  | p4006a7 =>
    exact ⟨.p400220,(F4005f0.step4006a7 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p4033f6 =>
    exact ⟨.p403400,(F4011a0P08.step4033f6 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p403400 =>
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb :=
      (F4011a0P08.row403400.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    exact ⟨.p403403,(F4011a0P08.step403400 inv on pc step).2.2.1,value,fun _ => (arg ▸ flag).trans positive⟩
  | p403403 =>
    have sign := guard rfl
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at sign
    have jump := (Receive.jumpForm_step_exact (.jcc32 8 0x29f) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 6) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,sign]
    rw [taken,pc] at jump
    exact ⟨.p403409,jump,value,fun no => nomatch no⟩
  | p403409 =>
    exact ⟨.p400220,(F4011a0P08.step403409 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p4037ca =>
    exact ⟨.p4037d4,(F4011a0P09.step4037ca inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p4037d4 =>
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb :=
      (F4011a0P09.row4037d4.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    exact ⟨.p4037d7,(F4011a0P09.step4037d4 inv on pc step).2.2.1,value,fun _ => (arg ▸ flag).trans positive⟩
  | p4037d7 =>
    have sign := guard rfl
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at sign
    have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xe) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,sign]
    rw [taken,pc] at jump
    exact ⟨.p4037d9,jump,value,fun no => nomatch no⟩
  | p4037d9 =>
    exact ⟨.p400220,(F4011a0P09.step4037d9 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p4037ee =>
    exact ⟨.p4037f8,(F4011a0P09.step4037ee inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p4037f8 =>
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb :=
      (F4011a0P09.row4037f8.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    exact ⟨.p4037fb,(F4011a0P09.step4037f8 inv on pc step).2.2.1,value,fun _ => (arg ▸ flag).trans positive⟩
  | p4037fb =>
    have sign := guard rfl
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at sign
    have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xe) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,sign]
    rw [taken,pc] at jump
    exact ⟨.p4037fd,jump,value,fun no => nomatch no⟩
  | p4037fd =>
    exact ⟨.p400220,(F4011a0P09.step4037fd inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p403812 =>
    exact ⟨.p40381c,(F4011a0P09.step403812 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p40381c =>
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb :=
      (F4011a0P09.row40381c.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    exact ⟨.p40381f,(F4011a0P09.step40381c inv on pc step).2.2.1,value,fun _ => (arg ▸ flag).trans positive⟩
  | p40381f =>
    have sign := guard rfl
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at sign
    have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xe) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,sign]
    rw [taken,pc] at jump
    exact ⟨.p403821,jump,value,fun no => nomatch no⟩
  | p403821 =>
    exact ⟨.p400220,(F4011a0P09.step403821 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p403a1a =>
    exact ⟨.p403a20,(F4011a0P10.step403a1a inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p403a20 =>
    exact ⟨.p403a23,(F4011a0P10.step403a20 inv on pc step).2.2.1,value,fun no => nomatch no⟩
  | p403a23 =>
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb :=
      (F4011a0P10.row403a23.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    exact ⟨.p403a26,(F4011a0P10.step403a23 inv on pc step).2.2.1,value,fun _ => (arg ▸ flag).trans positive⟩
  | p403a26 =>
    have sign := guard rfl
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at sign
    have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xb8) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,sign]
    rw [taken,pc] at jump
    exact ⟨.p403a28,jump,value,fun no => nomatch no⟩
  | p403a28 =>
    exact ⟨.p400220,(F4011a0P10.step403a28 inv on pc step).2.2.1,value,fun no => nomatch no⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeClosing
