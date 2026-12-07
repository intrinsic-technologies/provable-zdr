import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov

/-- These four wrappers only issue calls with no write bound, even before
using the stronger control-flow assertion that only a child can enter them. -/
def quietChildSites : List Nat := [0x400190,0x4001b4,0x4002ae,0x4002ce]

private theorem fixedNumber {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (hit : s.RIP.toNat ∈ quietChildSites) :
    (Engine.syscallNumber (ThreadContext.capture s)).toNat ∈ [33,34,117,119] := by
  have literal {b : Nat × List Census.Prov.Instruction} {n : Nat} (listed : b ∈ Wrappers.blocks)
      (pc : s.RIP.toNat = b.1)
      (nr : (b.2.foldl (fun rs op => op.apply rs) OperandValue.input) .rax = .literal n)
      (small : n < 2^32) : (Engine.syscallNumber (ThreadContext.capture s)).toNat = n := by
    obtain ⟨_,_,_,_,values⟩ := registersAtIssue listed inv src.extra.transfers src.prefixMachine on pc
    have rax := values .rax
    rw [nr] at rax
    change ((s.regValue .rax).setWidth 32).toNat = n
    rw [rax]
    change ((BitVec.ofNat 64 n).setWidth 32).toNat = n
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  simp only [quietChildSites,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with pc | pc | pc | pc
  · rw [literal (b := (0x400190,Wrappers.pre400190)) (n := 33) (by decide +kernel) pc rfl (by decide)]; decide
  · rw [literal (b := (0x4001b4,Wrappers.pre4001b4)) (n := 34) (by decide +kernel) pc rfl (by decide)]; decide
  · rw [literal (b := (0x4002ae,Wrappers.pre4002ae)) (n := 117) (by decide +kernel) pc rfl (by decide)]; decide
  · rw [literal (b := (0x4002ce,Wrappers.pre4002ce)) (n := 119) (by decide +kernel) pc rfl (by decide)]; decide

theorem writeBounds_quietChild {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (site : s.RIP ∈ syscallPCs) (hit : s.RIP.toNat ∈ quietChildSites)
    (step : Engine.step P s (.run i) = .next u es) :
    ∃ task entry, u.external.task? pid1 = some task ∧ task.phase = .syscall entry ∧
      Extra.CallWriteBounds (Extra.ProtByte (h ++ [⟨s,.run i,u,es⟩])) u entry := by
  obtain ⟨task,entry,found,phase,issued,_⟩ := Census.stepSpec_of_syscall site inv on rfl step
  refine ⟨task,entry,found,phase,?_⟩
  have nr : Engine.syscallNumber entry.context = Engine.syscallNumber (ThreadContext.capture s) := by
    change ((entry.context.get .rax).setWidth 32).setWidth 64 = _
    rw [issued.rax]; rfl
  have allowed := fixedNumber inv src on hit
  unfold Extra.CallWriteBounds AvoidRel.SyscallWriteDisjoint
  rw [nr]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with eq | eq | eq | eq <;> rw [eq] <;> trivial

/-- The PID-1 policy rules out precisely the three child wrappers whose modeled
syscalls have an unsatisfiable write bound. -/
theorem forbiddenChild_of_registers {s : KernelState} {n a}
    (policy : Coverage.Pid1CallRegisters s.RIP n a)
    (child : s.RIP.toNat ∈ [0x400136,0x400255,0x400367]) : False := by
  have impossible : ∀ row ∈ Coverage.syscallRows, row.1 ∈ [0x400136,0x400255,0x400367] →
      row.2 ∉ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] := by decide +kernel
  exact impossible _ policy.row child policy.allowed

end ProvableZdr.Gate.Proof.Pid1Prov
