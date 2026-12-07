import ProvableZdr.Gate.Census.Prov.WrapperCaller
import ProvableZdr.Gate.Proof.Pid1Prov.IssueSource
import ProvableZdr.Gate.Census.Rows.F4005f0
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4011a0P09

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov

private def sleepBlocks : List (Nat × List Census.Prov.Instruction) := [
  (0x400951,[⟨0x400949,0x40094b,.rdi,.immediate 0⟩,⟨0x40094b,0x40094e,.rsi,.copy .rbx⟩,
             ⟨0x40094e,0x400951,.rdx,.copy .r14⟩]),
  (0x400f56,[⟨0x400f4c,0x400f51,.rdi,.immediate 1⟩,⟨0x400f51,0x400f54,.rsi,.copy .r15⟩,
             ⟨0x400f54,0x400f56,.rdx,.immediate 0⟩]),
  (0x403849,[⟨0x40383f,0x403844,.rdi,.immediate 1⟩,⟨0x403844,0x403847,.rsi,.copy .rbp⟩,
             ⟨0x403847,0x403849,.rdx,.immediate 0⟩])]

private theorem xorZero {x y : BitVec 64} {s : KernelState}
    (eq : y = ((x.setWidth 32 ^^^ x.setWidth 32).setWidth 64)) :
    y = (RegisterSource.immediate 0).value s := by
  rw [eq,BitVec.xor_self]
  rfl

private theorem certified {b} (listed : b ∈ sleepBlocks) : ∀ op ∈ b.2, op.Certified := by
  intro op mem
  simp only [sleepBlocks,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  all_goals rcases mem with rfl | rfl | rfl
  · exact ⟨assignGate F4005f0.row400949 .rdi (.immediate 0) (fun s _ _ ef => xorZero (x := s.regValue .rdi) ef.writes),F4005f0.step400949⟩
  · exact ⟨assignGate F4005f0.row40094b .rsi (.copy .rbx) (fun _ _ _ ef => ef.writes),F4005f0.step40094b⟩
  · exact ⟨assignGate F4005f0.row40094e .rdx (.copy .r14) (fun _ _ _ ef => ef.writes),F4005f0.step40094e⟩
  · exact ⟨assignGate F400980P2.row400f4c .rdi (.immediate 1) (fun _ _ _ ef => ef.writes),F400980P2.step400f4c⟩
  · exact ⟨assignGate F400980P2.row400f51 .rsi (.copy .r15) (fun _ _ _ ef => ef.writes),F400980P2.step400f51⟩
  · exact ⟨assignGate F400980P2.row400f54 .rdx (.immediate 0) (fun s _ _ ef => xorZero (x := s.regValue .rdx) ef.writes),F400980P2.step400f54⟩
  · exact ⟨assignFast F4011a0P09.row40383f .rdi (.immediate 1) (fun _ _ _ ef => ef.writes),F4011a0P09.step40383f⟩
  · exact ⟨assignFast F4011a0P09.row403844 .rsi (.copy .rbp) (fun _ _ _ ef => ef.writes),F4011a0P09.step403844⟩
  · exact ⟨assignFast F4011a0P09.row403847 .rdx (.immediate 0) (fun s _ _ ef => xorZero (x := s.regValue .rdx) ef.writes),F4011a0P09.step403847⟩

private theorem path : ∀ b ∈ sleepBlocks, ProtectedSetup b := by decide +kernel

private theorem modes : ∀ b ∈ sleepBlocks,
    let rs := b.2.foldl (fun rs op => op.apply rs) OperandValue.input
    (if b.1 = 0x400951 then
      rs .rdi = .literal 0 ∧ rs .rdx = .input .r14 ∧ rs .r14 = .input .r14
    else rs .rdi = .literal 1 ∧ rs .rdx = .literal 0) := by decide +kernel

/-- The two absolute sleeps have a null remainder. Only the relative sleep can
write a remainder, using the pointer from its actual caller's R14. -/
theorem sleepMode_of_table {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x400349) :
    let raw := Engine.syscallArguments (ThreadContext.capture s)
    ∃ f, (callStack h).head? = some f ∧
      ((f.edge.before.RIP = 0x400951 ∧ raw.arg2 = 0 ∧ raw.arg4 = f.edge.before.regValue .r14) ∨
       (raw.arg2 = 1 ∧ raw.arg4 = 0)) := by
  let wrapper := (0x400349,Wrappers.pre400349)
  obtain ⟨start,⟨f,head,_,site,_,keep⟩,values⟩ :=
    callerAtIssue (b := wrapper) (by decide +kernel) (by decide) inv past machines on (by rw [pc]; rfl)
  have allSites : gateDirectSources (wrapperEntryPC wrapper).toNat = sleepBlocks.map Prod.fst := by decide +kernel
  obtain ⟨b,listed,ip⟩ := List.mem_map.mp (allSites ▸ site)
  obtain ⟨pre,v,prior,earlier,archive,sel⟩ := callerArchive inv past machines (List.mem_of_head? head)
  obtain ⟨_,_,entrance,_,_,regs⟩ := registersFromSetup (path _ listed) (certified listed) prior earlier archive sel ip.symm
  have flags : s.regValue .rsi = f.edge.before.regValue .rdi :=
    (values .rsi).trans (keep .rdi (by decide))
  have remainder : s.regValue .r10 = f.edge.before.regValue .rdx :=
    (values .r10).trans (keep .rdx (by decide))
  have di := regs .rdi
  have dx := regs .rdx
  have mode := modes b listed
  refine ⟨f,head,?_⟩
  split at mode
  · rename_i rel
    obtain ⟨flag,pointer,r14⟩ := mode
    have base := regs .r14
    rw [r14] at base
    rw [flag] at di
    rw [pointer] at dx
    exact Or.inl ⟨BitVec.toNat_inj.mp (ip.symm.trans rel),flags.trans di,remainder.trans (dx.trans base.symm)⟩
  · obtain ⟨flag,pointer⟩ := mode
    rw [flag] at di
    rw [pointer] at dx
    exact Or.inr ⟨flags.trans di,remainder.trans dx⟩

/-- Only the relative caller needs a sixteen-byte separation proof. -/
theorem sleepRemainder_of_table {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x400349)
    (Q : Nat → Prop) (relative : ∀ f, (callStack h).head? = some f → f.edge.before.RIP = 0x400951 →
      ∀ j < 16, ¬ Q ((f.edge.before.regValue .r14).toNat + j)) :
    sleepRemainderDisjoint Q (Engine.syscallArguments (ThreadContext.capture s)) := by
  obtain ⟨f,head,⟨site,_,ptr⟩ | ⟨_,null⟩⟩ := sleepMode_of_table inv past machines on pc
  · right; right
    rw [ptr]
    exact relative f head site
  · exact Or.inr (Or.inl null)

/-- Full source membership and write bounds for clock_nanosleep. A caller
other than the relative-sleep site needs no memory-separation hypothesis. -/
theorem issueSourceInputs_sleep {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) (pc : s.RIP = 0x400349)
    (Q : Nat → Prop) (k : KernelData) (relative : ∀ f, (callStack h).head? = some f →
      f.edge.before.RIP = 0x400951 → ∀ j < 16, ¬ Q ((f.edge.before.regValue .r14).toNat+j)) :
    HoldsAt gateTable h s (ThreadContext.capture s) ∧
      CopyBounds Q k (Engine.syscallNumber (ThreadContext.capture s)).toNat
        (Engine.syscallArguments (ThreadContext.capture s)) := by
  have site : s.RIP ∈ syscallPCs := pc ▸ (by decide : (0x400349 : BitVec 64) ∈ syscallPCs)
  have table := issueTable_of_parent inv past machines on site (by rw [pc]; decide)
  have policy := (syscall_registers_of_table table site).1
  have checked : ∀ row ∈ Coverage.syscallRows, row.1 = 0x400349 → row.2 = 230 := by decide +kernel
  have number : (Engine.syscallNumber (ThreadContext.capture s)).toNat = 230 := checked _ policy.row (by change s.RIP.toNat = 0x400349; rw [pc]; rfl)
  refine ⟨table,?_⟩
  rw [number]
  constructor <;> intro tag <;> try contradiction
  exact sleepRemainder_of_table inv past machines on pc Q relative

end ProvableZdr.Gate.Proof.Pid1Prov
