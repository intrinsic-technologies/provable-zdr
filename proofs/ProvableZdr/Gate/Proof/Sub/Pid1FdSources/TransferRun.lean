import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelTransfer
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelWordStep
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsWalkCore
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotClause

/-! # The measured paths that publish or close a model descriptor held in a register -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserPrelude X86 X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites Sub.MTruncate

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem ret_targets {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (run : Engine.step P s (.run i) = .next u es)
    (pc : BitVec 64) (ip : s.RIP = pc) (ret : StepSpec pc (.ord .retPop .ret)) (points : List Nat)
    (reached : ReleasePC.reached pc.toNat = true)
    (check : successors.all (fun r => match r.2 with
      | .call fn dest => fn != fnOf pc.toNat || points.contains dest
      | _ => true) = true) : u.RIP.toNat ∈ points := by
  obtain ⟨_,_,topAt,land⟩ := ret inv on ip run
  obtain ⟨f,tail,head,top⟩ := PhaseLoops.ret_topS inv src on topAt
  obtain ⟨_,_,_,cont⟩ := frame_fn inv (head ▸ List.mem_cons_self)
  have member := selected_top_frame_flow inv (Pid1FdSources.parts_of_src src) (past_of_src src) on (ip ▸ reached) head
  have ok := List.all_eq_true.mp check _ member
  rw [ip] at ok
  rw [land,top,cont]
  simpa using ok

private theorem transfer_at {u : KernelState} (on : Control.selected u) (p : TransferPoint)
    (pc : u.RIP = p.pc) (reg : u.regValue p.reg = 2) (guard : p.guard (ThreadContext.capture u)) :
    ModelTransfer u := fun _ here => here_selected on here ▸ ⟨p,pc,reg,guard⟩

private theorem close_issued {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (pc : s.RIP = 0x400232) (operand : s.regValue .rdi = 2)
    (step : Engine.step P s (.run i) = .next u es) : ModelTransfer u := by
  obtain ⟨task,entry,found,phase,issued,_⟩ := F400220.step400232 inv on pc step
  have ip : (Pid1Prov.savedIssueContext entry).RIP = 0x400232 := by
    change entry.returnPoint.rip - 2 = _
    rw [issued.ret,pc]; decide
  have arg : (Pid1Prov.savedIssueContext entry).get .rdi = 2 :=
    (congrArg Syscalls.RawArguments.arg1 issued.arguments).trans operand
  intro ctx here
  have eq := Here.unique here (show Here u (Pid1Prov.savedIssueContext entry) from
    .inr ⟨task,entry,found,.inl phase,rfl⟩)
  exact eq ▸ ⟨.closeSys,ip,arg,trivial⟩

/-- A selected instruction either keeps the descriptor in the measured transfer
path, or executes the create store that publishes the word. -/
theorem transfer_run_of_agreement (agree : SourceAgreement) {h s w i u es g} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : ModelTransfer s) (on : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (after : Control.MachineControl g u) :
    (s.RIP = 0x400ff3 ∧ ModelBytes u 2) ∨ ModelTransfer u := by
  obtain ⟨p,pc,two,guard⟩ := old _ (here_capture on)
  change s.RIP = p.pc at pc
  change s.regValue p.reg = 2 at two
  by_cases sys : p = .closeSys
  · subst p
    exact .inr (close_issued inv on pc two run)
  have active : Control.selected u := by
    rcases pid1_run_row_or_syscall inv on run with row | ⟨_,_,_,_,issue⟩
    · exact ⟨row.current.trans on.1,row.task ▸ on.2⟩
    · have away : p ≠ .closeSys → p.pc.toNat ∉ syscallPCs.map BitVec.toNat := by cases p <;> decide +kernel
      exact (away sys (pc ▸ List.mem_map_of_mem issue.site)).elim
  have kept (r : Syntax.Reg) (small : (regsAt p.pc.toNat).any (fun rs => decide (r ∉ rs)) = true) :
      u.regValue r = s.regValue r := reg_kept small inv on (congrArg BitVec.toNat pc) run
  have go (q : TransferPoint) (ip : u.RIP = q.pc) (reg : u.regValue q.reg = 2)
      (flags : q.guard (ThreadContext.capture u) := by trivial) : (s.RIP = 0x400ff3 ∧ ModelBytes u 2) ∨ ModelTransfer u :=
    .inr (transfer_at active q ip reg flags)
  cases p with
  | created =>
    have dest := ret_targets inv src on run _ pc F4003b0.step4003c8 [0x400fe1] (by decide +kernel) (by decide +kernel)
    exact go .interruptedTest (BitVec.eq_of_toNat_eq (List.mem_singleton.mp dest)) ((kept .rax (by decide +kernel)).trans two)
  | truncated =>
    have dest := ret_targets inv src on run _ pc F4003d0.step4003e8 [0x4008ce,0x400905] (by decide +kernel) (by decide +kernel)
    have rax := (kept .rax (by decide +kernel)).trans two
    simp only [List.mem_cons,List.not_mem_nil,or_false] at dest
    rcases dest with first | retry
    · exact go .firstTest (BitVec.eq_of_toNat_eq first) rax
    · exact go .retryTest (BitVec.eq_of_toNat_eq retry) rax
  | store => exact .inl ⟨pc,create_model_bytes_of_agreement agree inv src on pc run after⟩
  | closeSys => exact (sys rfl).elim
  | interruptedTest =>
    have rip := (F400980P2.step400fe1 inv on pc run).2.2.1
    have eff := (F400980P2.row400fe1.step inv.endpoint.refined.machine on pc run).1
    refine go .interruptedBranch rip ((kept .rax (by decide +kernel)).trans two) ?_
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) 0xfffffffffffffffc).ZF := eff.flags.2.2.2.1
    change s.regValue .rax = 2 at two
    rw [two] at flag
    exact flag
  | rangeTest =>
    have rip := (F400980P2.step400fe7 inv on pc run).2.2.1
    have eff := (F400980P2.row400fe7.step inv.endpoint.refined.machine on pc run).1
    refine go .rangeBranch rip ((kept .rax (by decide +kernel)).trans two) ?_
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec (s.regValue .rax) 0x7fffffff).CF := eff.flags.1
    change s.regValue .rax = 2 at two
    rw [two] at flag
    exact flag
  | firstTest =>
    have rip := (F4005f0.step4008ce inv on pc run).2.2.1
    have eff := (F4005f0.row4008ce.step inv.endpoint.refined.machine on pc run).1
    refine go .firstBranch rip ((kept .rax (by decide +kernel)).trans two) ?_
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb := eff.flags.2.2.2.2.1
    change s.regValue .rax = 2 at two
    rw [two] at flag
    exact flag
  | retryTest =>
    have rip := (F4005f0.step400905 inv on pc run).2.2.1
    have eff := (F4005f0.row400905.step inv.endpoint.refined.machine on pc run).1
    refine go .retryBranch rip ((kept .rax (by decide +kernel)).trans two) ?_
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb := eff.flags.2.2.2.2.1
    change s.regValue .rax = 2 at two
    rw [two] at flag
    exact flag
  | stopTest =>
    have rip := (F4005f0.step4006f2 inv on pc run).2.2.1
    have eff := (F4005f0.row4006f2.step inv.endpoint.refined.machine on pc run).1
    refine go .stopBranch rip ((kept .rdi (by decide +kernel)).trans two) ?_
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb := eff.flags.2.2.2.2.1
    change s.regValue .rdi = 2 at two
    rw [two] at flag
    exact flag
  | weightsTest =>
    have rip := (F4011a0P08.step4032a8 inv on pc run).2.2.1
    have eff := (F4011a0P08.row4032a8.step inv.endpoint.refined.machine on pc run).1
    refine go .weightsBranch rip ((kept .rdi (by decide +kernel)).trans two) ?_
    have flag : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rdi &&& s.regValue .rdi).msb := eff.flags.2.2.2.2.1
    change s.regValue .rdi = 2 at two
    rw [two] at flag
    exact flag
  | interruptedBranch =>
    have j := (jcc_step (JumpForm.jcc8 4 0xf5) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc8 4 0xf5).target s.RIP else BitVec.add s.RIP 2) at j
    change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at guard
    have taken : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
      simp [condHolds,guard]
    rw [taken,pc] at j
    exact go .rangeTest j ((kept .rax (by decide +kernel)).trans two)
  | rangeBranch =>
    have j := (jcc_step (JumpForm.jcc32 7 0x158) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc32 7 0x158).target s.RIP else BitVec.add s.RIP 6) at j
    change (StatusFlags.ofRFLAGS s.RFLAGS).CF = true at guard
    have taken : condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
      simp [condHolds,guard]
    rw [taken,pc] at j
    exact go .store j ((kept .rax (by decide +kernel)).trans two)
  | firstBranch =>
    have j := (jcc_step (JumpForm.jcc8 8 0x13) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc8 8 0x13).target s.RIP else BitVec.add s.RIP 2) at j
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at guard
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
      simp [condHolds,guard]
    rw [taken,pc] at j
    exact go .move j ((kept .rax (by decide +kernel)).trans two)
  | retryBranch =>
    have j := (jcc_step (JumpForm.jcc8 9 0xc9) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 9 (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc8 9 0xc9).target s.RIP else BitVec.add s.RIP 2) at j
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at guard
    have taken : condHolds 9 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
      simp [condHolds,guard]
    rw [taken,pc] at j
    exact go .move j ((kept .rax (by decide +kernel)).trans two)
  | stopBranch =>
    have j := (jcc_step (JumpForm.jcc8 8 0x5) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc8 8 0x5).target s.RIP else BitVec.add s.RIP 2) at j
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at guard
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
      simp [condHolds,guard]
    rw [taken,pc] at j
    exact go .stopClose j ((kept .rdi (by decide +kernel)).trans two)
  | weightsBranch =>
    have j := (jcc_step (JumpForm.jcc8 8 0xe) inv.endpoint.refined.machine on
      (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) run).2.2.2
    change u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc8 8 0xe).target s.RIP else BitVec.add s.RIP 2) at j
    change (StatusFlags.ofRFLAGS s.RFLAGS).SF = false at guard
    have taken : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
      simp [condHolds,guard]
    rw [taken,pc] at j
    exact go .weightsClose j ((kept .rdi (by decide +kernel)).trans two)
  | move =>
    have eff := (F4005f0.row4008d3.step inv.endpoint.refined.machine on pc run).1
    exact go .truncateClose (F4005f0.step4008d3 inv on pc run).2.2.1 (eff.writes.trans two)
  | stopClose => exact go .closeEntry (F4005f0.step4006f7 inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)
  | weightsClose => exact go .closeEntry (F4011a0P08.step4032ad inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)
  | truncateClose => exact go .closeEntry (F4005f0.step4008d6 inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)
  | closeEntry => exact go .clearRdx (F400220.step400220 inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)
  | clearRdx => exact go .clearR10 (F400220.step400222 inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)
  | clearR10 => exact go .clearR8 (F400220.step400224 inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)
  | clearR8 => exact go .clearR9 (F400220.step400227 inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)
  | clearR9 => exact go .setNr (F400220.step40022a inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)
  | setNr => exact go .closeSys (F400220.step40022d inv on pc run).2.2.1 ((kept .rdi (by decide +kernel)).trans two)

theorem transfer_run (frame : Pid1FdsFrame) {h s w i u es g} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (old : ModelTransfer s) (on : Control.selected s)
    (run : Engine.step P s (.run i) = .next u es) (after : Control.MachineControl g u) :
    (s.RIP = 0x400ff3 ∧ ModelBytes u 2) ∨ ModelTransfer u :=
  transfer_run_of_agreement (agreesAt frame) inv src old on run after

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOpen
