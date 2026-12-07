import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Census.Rows.F400560
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F4011a0P10
import ProvableZdr.Gate.Census.Rows.F4011a0P18

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov X86.Syntax

private def readBlocks : List (Nat × List Census.Prov.Instruction) := [
  (0x4005ab,[⟨0x4005a0,0x4005a5,.rdx,.immediate 1⟩,
             ⟨0x4005a5,0x4005a8,.rdi,.copy .rbx⟩,
             ⟨0x4005a8,0x4005ab,.rsi,.copy .r14⟩]),
  (0x4009e9,[⟨0x4009e0,0x4009e3,.rdi,.copy .r14⟩,
             ⟨0x4009e3,0x4009e6,.rsi,.copy .r15⟩,
             ⟨0x4009e6,0x4009e9,.rdx,.copy .rbx⟩]),
  (0x400a4b,[⟨0x400a40,0x400a45,.rdx,.immediate 1⟩,
             ⟨0x400a45,0x400a48,.rdi,.copy .r14⟩,
             ⟨0x400a48,0x400a4b,.rsi,.copy .rbx⟩]),
  (0x400b79,[⟨0x400b70,0x400b73,.rdi,.copy .r15⟩,
             ⟨0x400b73,0x400b76,.rsi,.copy .r12⟩,
             ⟨0x400b76,0x400b79,.rdx,.copy .r13⟩]),
  (0x400ceb,[⟨0x400ce2,0x400ce5,.rdi,.copy .r13⟩,
             ⟨0x400ce5,0x400ce8,.rsi,.copy .rbp⟩,
             ⟨0x400ce8,0x400ceb,.rdx,.copy .r15⟩]),
  (0x4038d7,[⟨0x4038cc,0x4038d1,.rdx,.immediate 1⟩,
             ⟨0x4038d1,0x4038d4,.rdi,.copy .r15⟩,
             ⟨0x4038d4,0x4038d7,.rsi,.copy .r13⟩]),
  (0x403954,[⟨0x403949,0x40394e,.rdx,.immediate 0x400⟩,
             ⟨0x40394e,0x403951,.rdi,.copy .r15⟩,
             ⟨0x403951,0x403954,.rsi,.copy .r13⟩]),
  (0x405781,[⟨0x405778,0x40577b,.rdi,.copy .r15⟩,
             ⟨0x40577b,0x40577e,.rsi,.copy .rbp⟩,
             ⟨0x40577e,0x405781,.rdx,.copy .r13⟩])]

private theorem certified {b} (block : b ∈ readBlocks) : ∀ op ∈ b.2, op.Certified := by
  intro op mem
  simp only [readBlocks,List.mem_cons,List.not_mem_nil,or_false] at block
  rcases block with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals rcases mem with rfl | rfl | rfl
  · exact ⟨assignGate F400560.row4005a0 .rdx (.immediate 1) (fun _ _ _ eff => eff.writes),F400560.step4005a0⟩
  · exact ⟨assignGate F400560.row4005a5 .rdi (.copy .rbx) (fun _ _ _ eff => eff.writes),F400560.step4005a5⟩
  · exact ⟨assignGate F400560.row4005a8 .rsi (.copy .r14) (fun _ _ _ eff => eff.writes),F400560.step4005a8⟩
  · exact ⟨assignGate F400980P0.row4009e0 .rdi (.copy .r14) (fun _ _ _ eff => eff.writes),F400980P0.step4009e0⟩
  · exact ⟨assignGate F400980P0.row4009e3 .rsi (.copy .r15) (fun _ _ _ eff => eff.writes),F400980P0.step4009e3⟩
  · exact ⟨assignGate F400980P0.row4009e6 .rdx (.copy .rbx) (fun _ _ _ eff => eff.writes),F400980P0.step4009e6⟩
  · exact ⟨assignGate F400980P0.row400a40 .rdx (.immediate 1) (fun _ _ _ eff => eff.writes),F400980P0.step400a40⟩
  · exact ⟨assignGate F400980P0.row400a45 .rdi (.copy .r14) (fun _ _ _ eff => eff.writes),F400980P0.step400a45⟩
  · exact ⟨assignGate F400980P0.row400a48 .rsi (.copy .rbx) (fun _ _ _ eff => eff.writes),F400980P0.step400a48⟩
  · exact ⟨assignGate F400980P0.row400b70 .rdi (.copy .r15) (fun _ _ _ eff => eff.writes),F400980P0.step400b70⟩
  · exact ⟨assignGate F400980P0.row400b73 .rsi (.copy .r12) (fun _ _ _ eff => eff.writes),F400980P0.step400b73⟩
  · exact ⟨assignGate F400980P0.row400b76 .rdx (.copy .r13) (fun _ _ _ eff => eff.writes),F400980P0.step400b76⟩
  · exact ⟨assignGate F400980P1.row400ce2 .rdi (.copy .r13) (fun _ _ _ eff => eff.writes),F400980P1.step400ce2⟩
  · exact ⟨assignGate F400980P1.row400ce5 .rsi (.copy .rbp) (fun _ _ _ eff => eff.writes),F400980P1.step400ce5⟩
  · exact ⟨assignGate F400980P1.row400ce8 .rdx (.copy .r15) (fun _ _ _ eff => eff.writes),F400980P1.step400ce8⟩
  · exact ⟨assignFast F4011a0P10.row4038cc .rdx (.immediate 1) (fun _ _ _ eff => eff.writes),F4011a0P10.step4038cc⟩
  · exact ⟨assignFast F4011a0P10.row4038d1 .rdi (.copy .r15) (fun _ _ _ eff => eff.writes),F4011a0P10.step4038d1⟩
  · exact ⟨assignFast F4011a0P10.row4038d4 .rsi (.copy .r13) (fun _ _ _ eff => eff.writes),F4011a0P10.step4038d4⟩
  · exact ⟨assignFast F4011a0P10.row403949 .rdx (.immediate 0x400) (fun _ _ _ eff => eff.writes),F4011a0P10.step403949⟩
  · exact ⟨assignFast F4011a0P10.row40394e .rdi (.copy .r15) (fun _ _ _ eff => eff.writes),F4011a0P10.step40394e⟩
  · exact ⟨assignFast F4011a0P10.row403951 .rsi (.copy .r13) (fun _ _ _ eff => eff.writes),F4011a0P10.step403951⟩
  · exact ⟨assignFast F4011a0P18.row405778 .rdi (.copy .r15) (fun _ _ _ eff => eff.writes),F4011a0P18.step405778⟩
  · exact ⟨assignFast F4011a0P18.row40577b .rsi (.copy .rbp) (fun _ _ _ eff => eff.writes),F4011a0P18.step40577b⟩
  · exact ⟨assignFast F4011a0P18.row40577e .rdx (.copy .r13) (fun _ _ _ eff => eff.writes),F4011a0P18.step40577e⟩

def readBufferReg : Nat → Reg
  | 0x4005ab => .r14
  | 0x4009e9 => .r15
  | 0x400a4b => .rbx
  | 0x400b79 => .r12
  | 0x400ceb => .rbp
  | 0x4038d7 => .r13
  | 0x403954 => .r13
  | 0x405781 => .rbp
  | _ => .rsi

def readLength : Nat → OperandValue
  | 0x4005ab => .literal 1
  | 0x4009e9 => .input .rbx
  | 0x400a4b => .literal 1
  | 0x400b79 => .input .r13
  | 0x400ceb => .input .r15
  | 0x4038d7 => .literal 1
  | 0x403954 => .literal 0x400
  | 0x405781 => .input .r13
  | _ => .input .rdx

private theorem paths : ∀ b ∈ readBlocks, ProtectedSetup b := by decide +kernel

private theorem operands : ∀ b ∈ readBlocks,
    let rs := b.2.foldl (fun rs op => op.apply rs) OperandValue.input
    rs .rsi = .input (readBufferReg b.1) ∧ rs (readBufferReg b.1) = .input (readBufferReg b.1) ∧
      rs .rdx = readLength b.1 ∧
      (match readLength b.1 with | .input r => rs r = .input r | .literal _ => True | .offset _ _ => False) := by
  intro b member
  simp only [readBlocks,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,by first | exact True.intro | rfl⟩

/-- The buffer and byte count issued by the read wrapper at each of its eight
callers. The registers are read in the live CALL frame's pre-instruction state. -/
theorem readArguments_at_issue {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x4000ce) :
    let args := Engine.syscallArguments (ThreadContext.capture s)
    ∃ f, (callStack h).head? = some f ∧ f.edge.before.RIP.toNat ∈ gateDirectSources 0x4000c0 ∧
      args.arg2 = f.edge.before.regValue (readBufferReg f.edge.before.RIP.toNat) ∧
      args.arg3 = (readLength f.edge.before.RIP.toNat).eval f.edge.before.regValue := by
  let wrapper := (0x4000ce,Wrappers.pre4000ce)
  obtain ⟨_,⟨f,head,_,site,_,keep⟩,values⟩ :=
    callerAtIssue (b := wrapper) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  have sites : gateDirectSources (wrapperEntryPC wrapper).toNat = readBlocks.map Prod.fst := by decide +kernel
  obtain ⟨b,listed,ip⟩ := List.mem_map.mp (sites ▸ site)
  obtain ⟨_,_,prior,earlier,archive,sel⟩ := callerArchive inv past machines (List.mem_of_head? head)
  obtain ⟨_,_,entrance,_,_,regs⟩ := registersFromSetup (paths _ listed) (certified listed) prior earlier archive sel ip.symm
  obtain ⟨ptr,base,count,saved⟩ := operands _ listed
  refine ⟨f,head,site,?_,?_⟩
  · have source := (regs .rsi).trans (congrArg (OperandValue.eval entrance.get) ptr)
    have original := (regs (readBufferReg b.1)).trans (congrArg (OperandValue.eval entrance.get) base)
    rw [← ip]
    exact (values .rsi).trans ((keep .rsi (by decide)).trans (source.trans original.symm))
  · have source := (regs .rdx).trans (congrArg (OperandValue.eval entrance.get) count)
    rw [← ip]
    apply (values .rdx).trans ((keep .rdx (by decide)).trans (source.trans ?_))
    cases len : readLength b.1 with
    | literal _ => rfl
    | input r =>
      rw [len] at saved
      exact ((regs r).trans (congrArg (OperandValue.eval entrance.get) saved)).symm
    | offset _ _ => simp [len] at saved

end ProvableZdr.Gate.Proof.Pid1Prov
