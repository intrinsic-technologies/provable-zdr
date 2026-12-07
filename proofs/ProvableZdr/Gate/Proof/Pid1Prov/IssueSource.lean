import ProvableZdr.Gate.Census.Prov.WrapperHistory
import ProvableZdr.Gate.Proof.Pid1Prov.WriteBounds

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUserProofs X86Proofs X86.UserProcess CallSetup Census.Prov

private def fits : OperandValue → Bool
  | .literal n => decide (n < 2^64)
  | _ => true

private def issueRow (b : Nat × List Instruction) : Bool :=
  match wrapperState b.1 with
  | none => false
  | some w =>
    let rs := b.2.foldl (fun a op => op.apply a) OperandValue.input
    decide (w.issue = b.1 ∧ b.1 ≠ 0x401450 ∧ b.1 ≠ 0x401458) && ReleasePC.reached b.1 &&
      registers.all (fun r => decide (w.registers r = rs r) && fits (rs r))

set_option maxRecDepth 8192 in
private theorem rows : Wrappers.blocks.all issueRow = true := by decide +kernel

private theorem cover : ∀ p ∈ syscallPCs.map BitVec.toNat, p ∈ Wrappers.blocks.map Prod.fst := by decide +kernel

/-- The archived machine and transfer facts establish membership at every
parent wrapper issue, including cases that copy or overwrite input registers. -/
theorem issueTable_of_parent {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s)
    (site : s.RIP ∈ syscallPCs) (parent : s.RIP.toNat ∉ childIssues) :
    HoldsAt gateTable h s (ThreadContext.capture s) := by
  obtain ⟨b,listed,ip⟩ := List.mem_map.mp (cover _ (List.mem_map.mpr ⟨_,site,rfl⟩))
  obtain ⟨_,_,start,_,values⟩ := registersAtIssue listed inv past machines on ip.symm
  have ok := List.all_eq_true.mp rows _ listed
  cases row : wrapperState b.1 with
  | none => simp [issueRow,row] at ok
  | some wr =>
    simp only [issueRow,row,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨issue,lo,hi⟩,reached⟩,regs⟩ := ok
    have hasCase : wr.issue ∉ childIssues := (issue.trans ip) ▸ parent
    refine ⟨casesAt b.1,?_,{values := constantFacts wr.registers},?_,?_,by simp,by simp⟩
    · change gateTable s.RIP.toNat = some _
      have quiet : pointerStoreAt b.1 = none := ip ▸ noPointerAtIssue site
      simp [gateTable,← ip,reached,pointerCases,quiet]
    · simp [casesAt,lo,hi,row,wrapperCases,hasCase]
    intro f listedFact
    obtain ⟨r,mem,eq⟩ := List.mem_filterMap.mp listedFact
    have checked := List.all_eq_true.mp regs r mem
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
    have rs := checked.1
    cases sym : wr.registers r with
    | input g | offset g d => simp [sym] at eq
    | literal n =>
      simp only [sym,Option.some.injEq] at eq
      subst f
      have lit := rs.symm.trans sym
      have small : n < 2^64 := by simpa only [lit,fits,decide_eq_true_eq] using checked.2
      apply exactValue_iff.mpr
      change (s.regValue r).toNat = _
      rw [values r,lit]
      exact Nat.mod_eq_of_lt small

/-- Only the seven writing syscall numbers impose caller-dependent buffer
premises. This includes the remainder of an interrupted relative sleep. -/
theorem copyBounds_of_nonwriting {n : Nat} (quiet : n ∉ [0,16,61,228,230,293,318])
    (Q : Nat → Prop) (k : KernelData) (a : RawArguments) : CopyBounds Q k n a := by
  constructor <;> intro eq <;> subst n <;> exact (quiet (by decide)).elim

/-- Measured parent issue sites that complete without a user-buffer bound. -/
def nonwritingIssues : List Nat := Coverage.syscallRows.filterMap fun (pc,nr) =>
  if pc ∈ childIssues ∨ nr ∈ [0,16,61,228,230,293,318] then none else some pc

private theorem nonwriting_parent : ∀ pc ∈ nonwritingIssues, pc ∉ childIssues := by decide +kernel

private theorem nonwriting_nr : ∀ row ∈ Coverage.syscallRows, row.1 ∈ nonwritingIssues →
    row.2 ∉ [0,16,61,228,230,293,318] := by decide +kernel

/-- At these measured sites both issue inputs follow from the source archive.
The destination kernel and the set of protected bytes can be arbitrary. -/
theorem issueSourceInputs_nonwriting {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (machines : ∀ e ∈ h, MachineInv e.before)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs) (quiet : s.RIP.toNat ∈ nonwritingIssues)
    (Q : Nat → Prop) (k : KernelData) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧
      CopyBounds Q k (Engine.syscallNumber (ThreadContext.capture s)).toNat
        (Engine.syscallArguments (ThreadContext.capture s)) := by
  have table := issueTable_of_parent inv past machines on site (nonwriting_parent _ quiet)
  have policy := (syscall_registers_of_table table site).1
  exact ⟨table,copyBounds_of_nonwriting (nonwriting_nr _ policy.row quiet) Q k _⟩

/-- The joint machine takes the measured two-byte SYSCALL and installs the
architecture's exact pending state for this instruction's input bits. -/
theorem measuredSyscall_pending {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task, s.external.task? pid1 = some task ∧ u = Syscall.pending s pid1 task i.bits ∧ es = [] := by
  have m := inv.endpoint.refined.machine
  have checked := List.all_eq_true.mp
    (privconst% ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers ProvableZdr.Gate.Proof.CallSetup.checked) _ site
  obtain ⟨bytes,bound,base,lo,hi,single,_⟩ := of_decide_eq_true (show decide _ = true from checked)
  have text := Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) _ 2 bytes (by decide) bound base
  obtain ⟨ref,_,_⟩ := m.user on
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn (m.fetch on text) (by decide) (by decide)
  have user : ref.task.phase = .user := by
    exact (privconst% ProvableZdr.Gate.Census.Step ProvableZdr.Gate.Proof.Census.user_phase_of_isUser) ref.user
  have setup := m.syscall on
  have ran := Syscall.engineStep_syscall s pid1 ref.task i on.1 (TaskAt.lookup ref.toTaskAt)
    user ref.spacePresent ((m.gateAt on lo hi).ready single i) setup.lstar setup.sce encoded low
  exact ⟨_,TaskAt.lookup ref.toTaskAt,Step.Result.next.inj (step.symm.trans ran)⟩

/-- Issuing a measured SYSCALL changes the task's phase. The shadow call stack,
address spaces and backing still describe the source instruction's memory. -/
theorem issueMemory {h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) :
    callStack (h ++ [⟨s,.run i,u,es⟩]) = callStack h ∧
    u.external.spaces = s.external.spaces ∧ u.external.backing = s.external.backing := by
  have keep : ∀ pc ∈ syscallPCs.map BitVec.toNat, gateKeepsFrames pc = true := by decide +kernel
  refine ⟨by rw [callStack_snoc,stackChange_of_keepPC (e := ⟨s,.run i,u,es⟩)
    (keep _ (List.mem_map.mpr ⟨_,site,rfl⟩))]; rfl,?_⟩
  obtain ⟨_,_,rfl,_⟩ := measuredSyscall_pending inv on site step
  exact ⟨rfl,rfl⟩

/-- The NSM descriptor and the response pointer it contains can both be checked
before the instruction issues. All other copy bounds use only the arguments. -/
theorem CopyBounds.of_issue {Q n args h s w i u es} (inv : Invariant installed h s w)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs)
    (step : Engine.step P s (.run i) = .next u es) (atSource : CopyBounds Q s.external n args) :
    CopyBounds Q u.external n args := by
  obtain ⟨_,spaces,backing⟩ := issueMemory inv on site step
  refine {atSource with ioctl := fun nr => ?_}
  obtain ⟨header,response⟩ := atSource.ioctl nr
  refine ⟨header,fun sp found => ?_⟩
  have old : s.external.space? ⟨0⟩ = some sp := by
    simpa only [KernelData.space?,spaces] using found
  simpa only [backing] using response sp old

end ProvableZdr.Gate.Proof.Pid1Prov
