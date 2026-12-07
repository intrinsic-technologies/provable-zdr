import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputClose

/-! # The first iteration of each input-reader close, including its signed guard -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputClose
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem issued {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x400232) (fd : s.regValue .rdi = 2) (step : Engine.step P s (.run i) = .next u es) :
    State u := by
  obtain ⟨task,entry,found,phase,call,_⟩ := F400220.step400232 inv on pc step
  have ip : (Pid1Prov.savedIssueContext entry).RIP = 0x400232 := by
    change entry.returnPoint.rip - 2 = _
    rw [call.ret,pc]; decide
  have arg : (Pid1Prov.savedIssueContext entry).get .rdi = 2 :=
    (congrArg Syscalls.RawArguments.arg1 call.arguments).trans fd
  intro ctx here
  obtain rfl := Here.unique here (show Here u (Pid1Prov.savedIssueContext entry) from .inr ⟨task,entry,found,.inl phase,rfl⟩)
  exact ⟨.p400232,ip,arg,fun bad => nomatch bad⟩

theorem run (bss : BssFdStepSrc) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (old : State s)
    (step : Engine.step P s (.run i) = .next u es) : State u := by
  obtain ⟨p,pc,regs,word⟩ := old _ (here_capture on)
  change s.RIP = p.pc at pc
  by_cases sys : p = .p400232
  · subst p
    exact issued inv on pc regs step
  have active : Control.selected u := by
    rcases pid1_run_row_or_syscall inv on step with row | ⟨_,_,_,_,issue⟩
    · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
    · have off : p ≠ .p400232 → p.pc.toNat ∉ syscallPCs.map BitVec.toNat := by cases p <;> decide +kernel
      exact (off sys (pc ▸ List.mem_map_of_mem issue.site)).elim
  have kept (r : Syntax.Reg) (cert : (regsAt p.pc.toNat).any (fun rs => decide (r ∉ rs)) = true) :
      u.regValue r = s.regValue r := reg_kept cert inv on (congrArg BitVec.toNat pc) step
  have go (q : Point) (atPC : u.RIP = q.pc) (values : q.regs (ThreadContext.capture u))
      (cert : q.needsWord = true → p.needsWord = true ∧ p.pc ∉ bssFdWriterPCs) : State u := by
    intro ctx here
    obtain rfl := here_selected active here
    refine ⟨q,atPC,values,fun need j lt => ?_⟩
    obtain ⟨needOld,off⟩ := cert need
    have same := bss inv src step (fun _ _ _ hit => off (pc ▸ hit)) (fun _ _ no => nomatch no)
    exact (same _ (fd_pipes (a := 0x451080) (by decide) (by decide) j lt)).trans (word needOld j lt)
  cases p with
  | p40045f =>
    exact go .p400463 (F400400.step40045f inv on pc step).2.2.1 trivial (by decide +kernel)
  | p400463 =>
    exact go .p400469 (F400400.step400463 inv on pc step).2.2.1 trivial (by decide +kernel)
  | p400469 =>
    exact go .p40046f (F400400.step400469 inv on pc step).2.2.1 trivial (by decide +kernel)
  | p40046f =>
    have low : u.regValue .r13 = mergeGPR 8 1 (s.regValue .r13) := (F400400.row40046f.step inv.endpoint.refined.machine on pc step).1.writes
    exact go .p400472 (F400400.step40046f inv on pc step).2.2.1 (by change (u.regValue .r13).extractLsb' 0 8 = 1; rw [low,Launch.mergeGPR8_extract]) (by decide +kernel)
  | p400472 =>
    change (s.regValue .r13).extractLsb' 0 8 = 1 at regs
    have base := LibStores.rbp_body_src inv src on (by rw [pc]; decide) (by rw [pc]; decide)
    have move : u.regValue .rbx = s.regValue .rbp := (F400400.row400472.step inv.endpoint.refined.machine on pc step).1.writes
    exact go .p400475 (F400400.step400472 inv on pc step).2.2.1 ⟨move.trans base, (congrArg (fun x : BitVec 64 => x.extractLsb' 0 8) (kept .r13 (by decide +kernel))).trans regs⟩ (by decide +kernel)
  | p400475 =>
    change s.regValue .rbx = 0x451080 ∧ (s.regValue .r13).extractLsb' 0 8 = 1 at regs
    obtain ⟨old_rbx,old_r13b⟩ := regs
    have move : u.regValue .rax = s.regValue .rbx := (F400400.row400475.step inv.endpoint.refined.machine on pc step).1.writes
    exact go .p400478 (F400400.step400475 inv on pc step).2.2.1 ⟨move.trans old_rbx, (congrArg (fun x : BitVec 64 => x.extractLsb' 0 8) (kept .r13 (by decide +kernel))).trans old_r13b⟩ (by decide +kernel)
  | p400478 =>
    change s.regValue .rax = 0x451080 ∧ (s.regValue .r13).extractLsb' 0 8 = 1 at regs
    obtain ⟨old_rax,old_r13b⟩ := regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((s.regValue .r13).extractLsb' 0 8 &&& 1) == 0) := (F400400.row400478.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [old_r13b] at flag
    exact go .p40047c (F400400.step400478 inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans old_rax, flag⟩ (by decide +kernel)
  | p40047c =>
    change s.regValue .rax = 0x451080 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 5 0x1d) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p40049b jump ((kept .rax (by decide +kernel)).trans old_rax) (by decide +kernel)
  | p40049b =>
    change s.regValue .rax = 0x451080 at regs
    exact go .p40049e (F400400.step40049b inv on pc step).2.2.1 ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p40049e =>
    change s.regValue .rax = 0x451080 at regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax &&& s.regValue .rax == 0) := (F400400.row40049e.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [regs] at flag
    exact go .p4004a1 (F400400.step40049e inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans regs, flag⟩ (by decide +kernel)
  | p4004a1 =>
    change s.regValue .rax = 0x451080 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x5) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p4004a3 jump ((kept .rax (by decide +kernel)).trans old_rax) (by decide +kernel)
  | p4004a3 =>
    change s.regValue .rax = 0x451080 at regs
    have bound := LibStores.r14_loop_src inv src on (by rw [pc]; decide) (by rw [pc]; decide)
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - s.regValue .r14 == 0) := (F400400.row4004a3.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [regs,bound] at flag
    exact go .p4004a6 (F400400.step4004a3 inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans regs, flag⟩ (by decide +kernel)
  | p4004a6 =>
    change s.regValue .rax = 0x451080 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 5 0xd8) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p400480 jump ((kept .rax (by decide +kernel)).trans old_rax) (by decide +kernel)
  | p400480 =>
    change s.regValue .rax = 0x451080 at regs
    exact go .p400484 (F400400.step400480 inv on pc step).2.2.1 ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p400484 =>
    change s.regValue .rax = 0x451080 at regs
    exact go .p400487 (F400400.step400484 inv on pc step).2.2.1 ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p400487 =>
    change s.regValue .rax = 0x451080 at regs
    have addr : WordClose.address .requestLoop s = 0x451080 := regs
    have operand := WordClose.reset_operand bss .requestLoop inv src on (congrArg BitVec.toNat pc) (fd := 2)
      (by rw [addr]; exact word rfl) (by decide)
    exact go .p40048d (F400400.step400487 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans operand) (by decide +kernel)
  | p40048d =>
    change s.regValue .rdi = 2 at regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb := (F400400.row40048d.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    rw [regs] at flag
    exact go .p400490 (F400400.step40048d inv on pc step).2.2.1 ⟨(kept .rdi (by decide +kernel)).trans regs, flag⟩ (by decide +kernel)
  | p400490 =>
    change s.regValue .rdi = 2 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at regs
    obtain ⟨old_fd,old_s⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 9 0x32) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 9 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 9 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by simp [condHolds,old_s]
    rw [taken,pc] at jump
    exact go .p4004c4 jump ((kept .rdi (by decide +kernel)).trans old_fd) (by decide +kernel)
  | p4004c4 =>
    change s.regValue .rdi = 2 at regs
    exact go .p4004c7 (F400400.step4004c4 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p4004c7 =>
    change s.regValue .rdi = 2 at regs
    exact go .p400220 (F400400.step4004c7 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p400648 =>
    exact go .p40064d (F4005f0.step400648 inv on pc step).2.2.1 trivial (by decide +kernel)
  | p40064d =>
    exact go .p400653 (F4005f0.step40064d inv on pc step).2.2.1 trivial (by decide +kernel)
  | p400653 =>
    have low : u.regValue .rbp = mergeGPR 8 1 (s.regValue .rbp) := (F4005f0.row400653.step inv.endpoint.refined.machine on pc step).1.writes
    exact go .p400656 (F4005f0.step400653 inv on pc step).2.2.1 (by change (u.regValue .rbp).extractLsb' 0 8 = 1; rw [low,Launch.mergeGPR8_extract]) (by decide +kernel)
  | p400656 =>
    change (s.regValue .rbp).extractLsb' 0 8 = 1 at regs
    exact go .p40065d (F4005f0.step400656 inv on pc step).2.2.1 ⟨(F4005f0.row400656.step inv.endpoint.refined.machine on pc step).1.writes, (congrArg (fun x : BitVec 64 => x.extractLsb' 0 8) (kept .rbp (by decide +kernel))).trans regs⟩ (by decide +kernel)
  | p40065d =>
    change s.regValue .rax = 0x451080 ∧ (s.regValue .rbp).extractLsb' 0 8 = 1 at regs
    obtain ⟨old_rax,old_bpl⟩ := regs
    exact go .p400660 (F4005f0.step40065d inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans old_rax, (congrArg (fun x : BitVec 64 => x.extractLsb' 0 8) (kept .rbp (by decide +kernel))).trans old_bpl⟩ (by decide +kernel)
  | p400660 =>
    change s.regValue .rax = 0x451080 ∧ (s.regValue .rbp).extractLsb' 0 8 = 1 at regs
    obtain ⟨old_rax,old_bpl⟩ := regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((s.regValue .rbp).extractLsb' 0 8 &&& 1) == 0) := (F4005f0.row400660.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [old_bpl] at flag
    exact go .p400664 (F4005f0.step400660 inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans old_rax, flag⟩ (by decide +kernel)
  | p400664 =>
    change s.regValue .rax = 0x451080 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x1a) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p400666 jump ((kept .rax (by decide +kernel)).trans old_rax) (by decide +kernel)
  | p400666 =>
    change s.regValue .rax = 0x451080 at regs
    exact go .p400669 (F4005f0.step400666 inv on pc step).2.2.1 ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p400669 =>
    change s.regValue .rax = 0x451080 at regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax &&& s.regValue .rax == 0) := (F4005f0.row400669.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [regs] at flag
    exact go .p40066c (F4005f0.step400669 inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans regs, flag⟩ (by decide +kernel)
  | p40066c =>
    change s.regValue .rax = 0x451080 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x52) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p40066e jump ((kept .rax (by decide +kernel)).trans old_rax) (by decide +kernel)
  | p40066e =>
    change s.regValue .rax = 0x451080 at regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - 0x451088 == 0) := (F4005f0.row40066e.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [regs] at flag
    exact go .p400674 (F4005f0.step40066e inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans regs, flag⟩ (by decide +kernel)
  | p400674 =>
    change s.regValue .rax = 0x451080 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x4a) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p400676 jump ((kept .rax (by decide +kernel)).trans old_rax) (by decide +kernel)
  | p400676 =>
    change s.regValue .rax = 0x451080 at regs
    exact go .p40067a (F4005f0.step400676 inv on pc step).2.2.1 ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p40067a =>
    change s.regValue .rax = 0x451080 at regs
    have jump := (F4005f0.step40067a inv on pc step).2.2.2.2.2.2
    have dest : u.RIP = 0x400696 := jump.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    exact go .p400696 dest ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p400696 =>
    change s.regValue .rax = 0x451080 at regs
    exact go .p400699 (F4005f0.step400696 inv on pc step).2.2.1 ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p400699 =>
    change s.regValue .rax = 0x451080 at regs
    have addr : WordClose.address .stopLoop s = 0x451080 := regs
    have operand := WordClose.reset_operand bss .stopLoop inv src on (congrArg BitVec.toNat pc) (fd := 2)
      (by rw [addr]; exact word rfl) (by decide)
    exact go .p40069f (F4005f0.step400699 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans operand) (by decide +kernel)
  | p40069f =>
    change s.regValue .rdi = 2 at regs
    exact go .p4006a2 (F4005f0.step40069f inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p4006a2 =>
    change s.regValue .rdi = 2 at regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb := (F4005f0.row4006a2.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    rw [regs] at flag
    exact go .p4006a5 (F4005f0.step4006a2 inv on pc step).2.2.1 ⟨(kept .rdi (by decide +kernel)).trans regs, flag⟩ (by decide +kernel)
  | p4006a5 =>
    change s.regValue .rdi = 2 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at regs
    obtain ⟨old_fd,old_s⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xb9) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_s]
    rw [taken,pc] at jump
    exact go .p4006a7 jump ((kept .rdi (by decide +kernel)).trans old_fd) (by decide +kernel)
  | p4006a7 =>
    change s.regValue .rdi = 2 at regs
    exact go .p400220 (F4005f0.step4006a7 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p4039ce =>
    change s.regValue .r14 = 0x451080 ∧ s.regValue .rbx = 0x451088 at regs
    obtain ⟨old_r14,old_end⟩ := regs
    exact go .p4039d4 (F4011a0P10.step4039ce inv on pc step).2.2.1 ⟨(kept .r14 (by decide +kernel)).trans old_r14, (kept .rbx (by decide +kernel)).trans old_end⟩ (by decide +kernel)
  | p4039d4 =>
    change s.regValue .r14 = 0x451080 ∧ s.regValue .rbx = 0x451088 at regs
    obtain ⟨old_r14,old_end⟩ := regs
    exact go .p4039da (F4011a0P10.step4039d4 inv on pc step).2.2.1 ⟨(kept .r14 (by decide +kernel)).trans old_r14, (kept .rbx (by decide +kernel)).trans old_end⟩ (by decide +kernel)
  | p4039da =>
    change s.regValue .r14 = 0x451080 ∧ s.regValue .rbx = 0x451088 at regs
    obtain ⟨old_r14,old_end⟩ := regs
    have low : u.regValue .rbp = mergeGPR 8 1 (s.regValue .rbp) := (F4011a0P10.row4039da.step inv.endpoint.refined.machine on pc step).1.writes
    exact go .p4039dd (F4011a0P10.step4039da inv on pc step).2.2.1 ⟨(kept .r14 (by decide +kernel)).trans old_r14, (kept .rbx (by decide +kernel)).trans old_end, by change (u.regValue .rbp).extractLsb' 0 8 = 1; rw [low,Launch.mergeGPR8_extract]⟩ (by decide +kernel)
  | p4039dd =>
    change s.regValue .r14 = 0x451080 ∧ s.regValue .rbx = 0x451088 ∧ (s.regValue .rbp).extractLsb' 0 8 = 1 at regs
    obtain ⟨old_r14,old_end,old_bpl⟩ := regs
    have move : u.regValue .rax = s.regValue .r14 := (F4011a0P10.row4039dd.step inv.endpoint.refined.machine on pc step).1.writes
    exact go .p4039e0 (F4011a0P10.step4039dd inv on pc step).2.2.1 ⟨move.trans old_r14, (kept .rbx (by decide +kernel)).trans old_end, (congrArg (fun x : BitVec 64 => x.extractLsb' 0 8) (kept .rbp (by decide +kernel))).trans old_bpl⟩ (by decide +kernel)
  | p4039e0 =>
    change s.regValue .rax = 0x451080 ∧ s.regValue .rbx = 0x451088 ∧ (s.regValue .rbp).extractLsb' 0 8 = 1 at regs
    obtain ⟨old_rax,old_end,old_bpl⟩ := regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (((s.regValue .rbp).extractLsb' 0 8 &&& 1) == 0) := (F4011a0P10.row4039e0.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [old_bpl] at flag
    exact go .p4039e4 (F4011a0P10.step4039e0 inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans old_rax, (kept .rbx (by decide +kernel)).trans old_end, flag⟩ (by decide +kernel)
  | p4039e4 =>
    change s.regValue .rax = 0x451080 ∧ s.regValue .rbx = 0x451088 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_end,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x1a) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p4039e6 jump ⟨(kept .rax (by decide +kernel)).trans old_rax, (kept .rbx (by decide +kernel)).trans old_end⟩ (by decide +kernel)
  | p4039e6 =>
    change s.regValue .rax = 0x451080 ∧ s.regValue .rbx = 0x451088 at regs
    obtain ⟨old_rax,old_end⟩ := regs
    exact go .p4039e9 (F4011a0P10.step4039e6 inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans old_rax, (kept .rbx (by decide +kernel)).trans old_end⟩ (by decide +kernel)
  | p4039e9 =>
    change s.regValue .rax = 0x451080 ∧ s.regValue .rbx = 0x451088 at regs
    obtain ⟨old_rax,old_end⟩ := regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax &&& s.regValue .rax == 0) := (F4011a0P10.row4039e9.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [old_rax] at flag
    exact go .p4039ec (F4011a0P10.step4039e9 inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans old_rax, (kept .rbx (by decide +kernel)).trans old_end, flag⟩ (by decide +kernel)
  | p4039ec =>
    change s.regValue .rax = 0x451080 ∧ s.regValue .rbx = 0x451088 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_end,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x52) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p4039ee jump ⟨(kept .rax (by decide +kernel)).trans old_rax, (kept .rbx (by decide +kernel)).trans old_end⟩ (by decide +kernel)
  | p4039ee =>
    change s.regValue .rax = 0x451080 ∧ s.regValue .rbx = 0x451088 at regs
    obtain ⟨old_rax,old_end⟩ := regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax - s.regValue .rbx == 0) := (F4011a0P10.row4039ee.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.1
    rw [old_rax,old_end] at flag
    exact go .p4039f1 (F4011a0P10.step4039ee inv on pc step).2.2.1 ⟨(kept .rax (by decide +kernel)).trans old_rax, flag⟩ (by decide +kernel)
  | p4039f1 =>
    change s.regValue .rax = 0x451080 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at regs
    obtain ⟨old_rax,old_z⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 4 0x4d) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_z]
    rw [taken,pc] at jump
    exact go .p4039f3 jump ((kept .rax (by decide +kernel)).trans old_rax) (by decide +kernel)
  | p4039f3 =>
    change s.regValue .rax = 0x451080 at regs
    exact go .p4039f7 (F4011a0P10.step4039f3 inv on pc step).2.2.1 ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p4039f7 =>
    change s.regValue .rax = 0x451080 at regs
    have jump := (F4011a0P10.step4039f7 inv on pc step).2.2.2.2.2.2
    have dest : u.RIP = 0x403a17 := jump.elim id (fun ⟨_,bad,_⟩ => nomatch bad)
    exact go .p403a17 dest ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p403a17 =>
    change s.regValue .rax = 0x451080 at regs
    exact go .p403a1a (F4011a0P10.step403a17 inv on pc step).2.2.1 ((kept .rax (by decide +kernel)).trans regs) (by decide +kernel)
  | p403a1a =>
    change s.regValue .rax = 0x451080 at regs
    have addr : WordClose.address .overflowLoop s = 0x451080 := regs
    have operand := WordClose.reset_operand bss .overflowLoop inv src on (congrArg BitVec.toNat pc) (fd := 2)
      (by rw [addr]; exact word rfl) (by decide)
    exact go .p403a20 (F4011a0P10.step403a1a inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans operand) (by decide +kernel)
  | p403a20 =>
    change s.regValue .rdi = 2 at regs
    exact go .p403a23 (F4011a0P10.step403a20 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p403a23 =>
    change s.regValue .rdi = 2 at regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb := (F4011a0P10.row403a23.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    rw [regs] at flag
    exact go .p403a26 (F4011a0P10.step403a23 inv on pc step).2.2.1 ⟨(kept .rdi (by decide +kernel)).trans regs, flag⟩ (by decide +kernel)
  | p403a26 =>
    change s.regValue .rdi = 2 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at regs
    obtain ⟨old_fd,old_s⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xb8) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_s]
    rw [taken,pc] at jump
    exact go .p403a28 jump ((kept .rdi (by decide +kernel)).trans old_fd) (by decide +kernel)
  | p403a28 =>
    change s.regValue .rdi = 2 at regs
    exact go .p400220 (F4011a0P10.step403a28 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p4037c3 =>
    exact go .p4037ca (F4011a0P09.step4037c3 inv on pc step).2.2.1 trivial (by decide +kernel)
  | p4037ca =>
    have addr : WordClose.address .inputRead s = 0x451080 := (WordClose.inputRead.at_reset inv src on (congrArg BitVec.toNat pc)).1
    have operand := WordClose.reset_operand bss .inputRead inv src on (congrArg BitVec.toNat pc) (fd := 2)
      (by rw [addr]; exact word rfl) (by decide)
    exact go .p4037d4 (F4011a0P09.step4037ca inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans operand) (by decide +kernel)
  | p4037d4 =>
    change s.regValue .rdi = 2 at regs
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb := (F4011a0P09.row4037d4.step inv.endpoint.refined.machine on pc step).1.flags.2.2.2.2.1
    rw [regs] at flag
    exact go .p4037d7 (F4011a0P09.step4037d4 inv on pc step).2.2.1 ⟨(kept .rdi (by decide +kernel)).trans regs, flag⟩ (by decide +kernel)
  | p4037d7 =>
    change s.regValue .rdi = 2 ∧ (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at regs
    obtain ⟨old_fd,old_s⟩ := regs
    have jump := (Receive.jumpForm_step_exact (.jcc8 8 0xe) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then _ else s.RIP + 2) at jump
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by simp [condHolds,old_s]
    rw [taken,pc] at jump
    exact go .p4037d9 jump ((kept .rdi (by decide +kernel)).trans old_fd) (by decide +kernel)
  | p4037d9 =>
    change s.regValue .rdi = 2 at regs
    exact go .p400220 (F4011a0P09.step4037d9 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p400220 =>
    change s.regValue .rdi = 2 at regs
    exact go .p400222 (F400220.step400220 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p400222 =>
    change s.regValue .rdi = 2 at regs
    exact go .p400224 (F400220.step400222 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p400224 =>
    change s.regValue .rdi = 2 at regs
    exact go .p400227 (F400220.step400224 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p400227 =>
    change s.regValue .rdi = 2 at regs
    exact go .p40022a (F400220.step400227 inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p40022a =>
    change s.regValue .rdi = 2 at regs
    exact go .p40022d (F400220.step40022a inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p40022d =>
    change s.regValue .rdi = 2 at regs
    exact go .p400232 (F400220.step40022d inv on pc step).2.2.1 ((kept .rdi (by decide +kernel)).trans regs) (by decide +kernel)
  | p400232 =>
    exact (sys rfl).elim

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputClose
