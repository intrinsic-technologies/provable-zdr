import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Census.Prov.WrapperHistory
import ProvableZdr.Gate.Census.Prov.SpillRows
import ProvableZdr.Gate.Census.Rows.F4011a0P01
import ProvableZdr.Gate.Census.Rows.F4011a0P02
import ProvableZdr.Gate.Census.Rows.F4011a0P03
import ProvableZdr.Gate.Census.Rows.F4011a0P04
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4011a0P08

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census Census.Prov

set_option maxRecDepth 65536

private def setup40194a : Nat × List Instruction :=
  (0x40194a, [⟨0x40193a,0x40193f,.rdx,.immediate 0x41⟩,
    ⟨0x40193f,0x401942,.rdi,.copy .r12⟩,
    ⟨0x401942,0x40194a,.rsi,.stack 0x1e8⟩])

private theorem certified40194a : ∀ op ∈ setup40194a.2, op.Certified := by
  intro op member
  simp only [setup40194a, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P01.row40193a .rdx (.immediate 0x41) (fun _ _ _ eff => eff.writes), F4011a0P01.step40193a⟩
  · exact ⟨assignFast F4011a0P02.row40193f .rdi (.copy .r12) (fun _ _ _ eff => eff.writes), F4011a0P02.step40193f⟩
  · exact ⟨assignFast F4011a0P02.row401942 .rsi (.stack 0x1e8) (fun _ _ _ eff => eff.writes), F4011a0P02.step401942⟩

theorem args40194a {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x40194a) :
    s.regValue .rdi = s.regValue .r12 ∧ s.regValue .rdx = 0x41 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup40194a)
    (by decide +kernel) certified40194a inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have dest : s.regValue .rdi = start.get .r12 := vals .rdi
  have input : s.regValue .r12 = start.get .r12 := vals .r12
  exact ⟨dest.trans input.symm,vals .rdx⟩

private def setup401bed : Nat × List Instruction :=
  (0x401bed, [⟨0x401bdd,0x401be2,.rdx,.immediate 0x41⟩,
    ⟨0x401be2,0x401bea,.rdi,.stack 0x200⟩,
    ⟨0x401bea,0x401bed,.rsi,.copy .r12⟩])

private theorem certified401bed : ∀ op ∈ setup401bed.2, op.Certified := by
  intro op member
  simp only [setup401bed, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P02.row401bdd .rdx (.immediate 0x41) (fun _ _ _ eff => eff.writes), F4011a0P02.step401bdd⟩
  · exact ⟨assignFast F4011a0P02.row401be2 .rdi (.stack 0x200) (fun _ _ _ eff => eff.writes), F4011a0P02.step401be2⟩
  · exact ⟨assignFast F4011a0P02.row401bea .rsi (.copy .r12) (fun _ _ _ eff => eff.writes), F4011a0P02.step401bea⟩

theorem args401bed {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x401bed) :
    s.regValue .rdi = 0x447bd0 ∧ s.regValue .rdx = 0x41 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup401bed)
    (by decide +kernel) certified401bed inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0x200 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup401c08 : Nat × List Instruction :=
  (0x401c08, [⟨0x401bf3,0x401bf8,.rdx,.immediate 0x61⟩,
    ⟨0x401bf8,0x401c00,.rdi,.stack 0x160⟩,
    ⟨0x401c00,0x401c08,.rsi,.stack 0x1e0⟩])

private theorem certified401c08 : ∀ op ∈ setup401c08.2, op.Certified := by
  intro op member
  simp only [setup401c08, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P02.row401bf3 .rdx (.immediate 0x61) (fun _ _ _ eff => eff.writes), F4011a0P02.step401bf3⟩
  · exact ⟨assignFast F4011a0P02.row401bf8 .rdi (.stack 0x160) (fun _ _ _ eff => eff.writes), F4011a0P02.step401bf8⟩
  · exact ⟨assignFast F4011a0P02.row401c00 .rsi (.stack 0x1e0) (fun _ _ _ eff => eff.writes), F4011a0P02.step401c00⟩

theorem args401c08 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x401c08) :
    s.regValue .rdi = 0x447b30 ∧ s.regValue .rdx = 0x61 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup401c08)
    (by decide +kernel) certified401c08 inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0x160 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup401f30 : Nat × List Instruction :=
  (0x401f30, [⟨0x401f1b,0x401f23,.rsi,.stack 0x1e8⟩,
    ⟨0x401f23,0x401f2b,.rdi,.stack 0x80⟩,
    ⟨0x401f2b,0x401f30,.rdx,.immediate 0x41⟩])

private theorem certified401f30 : ∀ op ∈ setup401f30.2, op.Certified := by
  intro op member
  simp only [setup401f30, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P03.row401f1b .rsi (.stack 0x1e8) (fun _ _ _ eff => eff.writes), F4011a0P03.step401f1b⟩
  · exact ⟨assignFast F4011a0P03.row401f23 .rdi (.stack 0x80) (fun _ _ _ eff => eff.writes), F4011a0P03.step401f23⟩
  · exact ⟨assignFast F4011a0P03.row401f2b .rdx (.immediate 0x41) (fun _ _ _ eff => eff.writes), F4011a0P03.step401f2b⟩

theorem args401f30 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x401f30) :
    s.regValue .rdi = 0x447a50 ∧ s.regValue .rdx = 0x41 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup401f30)
    (by decide +kernel) certified401f30 inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0x80 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup40267c : Nat × List Instruction :=
  (0x40267c, [⟨0x402667,0x40266f,.rsi,.stack 0x1e8⟩,
    ⟨0x40266f,0x402677,.rdi,.stack 0xf8⟩,
    ⟨0x402677,0x40267c,.rdx,.immediate 0x41⟩])

private theorem certified40267c : ∀ op ∈ setup40267c.2, op.Certified := by
  intro op member
  simp only [setup40267c, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P04.row402667 .rsi (.stack 0x1e8) (fun _ _ _ eff => eff.writes), F4011a0P04.step402667⟩
  · exact ⟨assignFast F4011a0P04.row40266f .rdi (.stack 0xf8) (fun _ _ _ eff => eff.writes), F4011a0P04.step40266f⟩
  · exact ⟨assignFast F4011a0P04.row402677 .rdx (.immediate 0x41) (fun _ _ _ eff => eff.writes), F4011a0P04.step402677⟩

theorem args40267c {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x40267c) :
    s.regValue .rdi = 0x447ac8 ∧ s.regValue .rdx = 0x41 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup40267c)
    (by decide +kernel) certified40267c inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0xf8 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup402c62 : Nat × List Instruction :=
  (0x402c62, [⟨0x402c4d,0x402c55,.r12,.stack 0x1e0⟩,
    ⟨0x402c55,0x402c58,.r13,.immediate 0⟩,
    ⟨0x402c58,0x402c5d,.rdx,.immediate 0x3fe⟩,
    ⟨0x402c5d,0x402c60,.rdi,.copy .r12⟩,
    ⟨0x402c60,0x402c62,.rsi,.immediate 0⟩])

private theorem certified402c62 : ∀ op ∈ setup402c62.2, op.Certified := by
  intro op member
  simp only [setup402c62, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P06.row402c4d .r12 (.stack 0x1e0) (fun _ _ _ eff => eff.writes), F4011a0P06.step402c4d⟩
  · refine ⟨assignFast F4011a0P06.row402c55 .r13 (.immediate 0) ?_, F4011a0P06.step402c55⟩
    intro s i u eff
    have writes := eff.writes
    change u.regValue .r13 = (((s.regValue .r13).setWidth 32 ^^^ (s.regValue .r13).setWidth 32).setWidth 64) at writes
    simpa [RegisterSource.value] using writes
  · exact ⟨assignFast F4011a0P06.row402c58 .rdx (.immediate 0x3fe) (fun _ _ _ eff => eff.writes), F4011a0P06.step402c58⟩
  · exact ⟨assignFast F4011a0P06.row402c5d .rdi (.copy .r12) (fun _ _ _ eff => eff.writes), F4011a0P06.step402c5d⟩
  · refine ⟨assignFast F4011a0P06.row402c60 .rsi (.immediate 0) ?_, F4011a0P06.step402c60⟩
    intro s i u eff
    have writes := eff.writes
    change u.regValue .rsi = (((s.regValue .rsi).setWidth 32 ^^^ (s.regValue .rsi).setWidth 32).setWidth 64) at writes
    simpa [RegisterSource.value] using writes

theorem args402c62 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x402c62) :
    s.regValue .rdi = 0x447bb0 ∧ s.regValue .rdx = 0x3fe := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup402c62)
    (by decide +kernel) certified402c62 inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0x1e0 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup402d35 : Nat × List Instruction :=
  (0x402d35, [⟨0x402d20,0x402d28,.rsi,.stack 0x180⟩,
    ⟨0x402d28,0x402d30,.rdi,.stack 0xf8⟩,
    ⟨0x402d30,0x402d35,.rdx,.immediate 0x41⟩])

private theorem certified402d35 : ∀ op ∈ setup402d35.2, op.Certified := by
  intro op member
  simp only [setup402d35, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P06.row402d20 .rsi (.stack 0x180) (fun _ _ _ eff => eff.writes), F4011a0P06.step402d20⟩
  · exact ⟨assignFast F4011a0P06.row402d28 .rdi (.stack 0xf8) (fun _ _ _ eff => eff.writes), F4011a0P06.step402d28⟩
  · exact ⟨assignFast F4011a0P06.row402d30 .rdx (.immediate 0x41) (fun _ _ _ eff => eff.writes), F4011a0P06.step402d30⟩

theorem args402d35 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x402d35) :
    s.regValue .rdi = 0x447ac8 ∧ s.regValue .rdx = 0x41 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup402d35)
    (by decide +kernel) certified402d35 inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0xf8 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup402d90 : Nat × List Instruction :=
  (0x402d90, [⟨0x402d7e,0x402d83,.rdx,.immediate 0xa0⟩,
    ⟨0x402d83,0x402d8b,.r14,.stack 0x1e0⟩,
    ⟨0x402d8b,0x402d8e,.rdi,.copy .r14⟩,
    ⟨0x402d8e,0x402d90,.rsi,.immediate 0⟩])

private theorem certified402d90 : ∀ op ∈ setup402d90.2, op.Certified := by
  intro op member
  simp only [setup402d90, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P06.row402d7e .rdx (.immediate 0xa0) (fun _ _ _ eff => eff.writes), F4011a0P06.step402d7e⟩
  · exact ⟨assignFast F4011a0P06.row402d83 .r14 (.stack 0x1e0) (fun _ _ _ eff => eff.writes), F4011a0P06.step402d83⟩
  · exact ⟨assignFast F4011a0P06.row402d8b .rdi (.copy .r14) (fun _ _ _ eff => eff.writes), F4011a0P06.step402d8b⟩
  · refine ⟨assignFast F4011a0P06.row402d8e .rsi (.immediate 0) ?_, F4011a0P06.step402d8e⟩
    intro s i u eff
    have writes := eff.writes
    change u.regValue .rsi = (((s.regValue .rsi).setWidth 32 ^^^ (s.regValue .rsi).setWidth 32).setWidth 64) at writes
    simpa [RegisterSource.value] using writes

theorem args402d90 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x402d90) :
    s.regValue .rdi = 0x447bb0 ∧ s.regValue .rdx = 0xa0 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup402d90)
    (by decide +kernel) certified402d90 inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0x1e0 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup40313f : Nat × List Instruction :=
  (0x40313f, [⟨0x40312d,0x403135,.rdi,.stack 0x204⟩,
    ⟨0x403135,0x40313a,.rdx,.immediate 0xdc⟩,
    ⟨0x40313a,0x40313c,.rsi,.immediate 0⟩,
    ⟨0x40313c,0x40313f,.r12,.copy .rcx⟩])

private theorem certified40313f : ∀ op ∈ setup40313f.2, op.Certified := by
  intro op member
  simp only [setup40313f, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P07.row40312d .rdi (.stack 0x204) (fun _ _ _ eff => eff.writes), F4011a0P07.step40312d⟩
  · exact ⟨assignFast F4011a0P07.row403135 .rdx (.immediate 0xdc) (fun _ _ _ eff => eff.writes), F4011a0P07.step403135⟩
  · refine ⟨assignFast F4011a0P07.row40313a .rsi (.immediate 0) ?_, F4011a0P07.step40313a⟩
    intro s i u eff
    have writes := eff.writes
    change u.regValue .rsi = (((s.regValue .rsi).setWidth 32 ^^^ (s.regValue .rsi).setWidth 32).setWidth 64) at writes
    simpa [RegisterSource.value] using writes
  · exact ⟨assignFast F4011a0P07.row40313c .r12 (.copy .rcx) (fun _ _ _ eff => eff.writes), F4011a0P07.step40313c⟩

theorem args40313f {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x40313f) :
    s.regValue .rdi = 0x447bd4 ∧ s.regValue .rdx = 0xdc := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup40313f)
    (by decide +kernel) certified40313f inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0x204 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup40342c : Nat × List Instruction :=
  (0x40342c, [⟨0x403421,0x403426,.rdx,.immediate 0x41⟩,
    ⟨0x403426,0x403429,.rdi,.copy .r15⟩,
    ⟨0x403429,0x40342c,.rsi,.copy .r14⟩])

private theorem certified40342c : ∀ op ∈ setup40342c.2, op.Certified := by
  intro op member
  simp only [setup40342c, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P08.row403421 .rdx (.immediate 0x41) (fun _ _ _ eff => eff.writes), F4011a0P08.step403421⟩
  · exact ⟨assignFast F4011a0P08.row403426 .rdi (.copy .r15) (fun _ _ _ eff => eff.writes), F4011a0P08.step403426⟩
  · exact ⟨assignFast F4011a0P08.row403429 .rsi (.copy .r14) (fun _ _ _ eff => eff.writes), F4011a0P08.step403429⟩

theorem args40342c {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x40342c) :
    s.regValue .rdi = s.regValue .r15 ∧ s.regValue .rdx = 0x41 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup40342c)
    (by decide +kernel) certified40342c inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have dest : s.regValue .rdi = start.get .r15 := vals .rdi
  have input : s.regValue .r15 = start.get .r15 := vals .r15
  exact ⟨dest.trans input.symm,vals .rdx⟩

private def setup403444 : Nat × List Instruction :=
  (0x403444, [⟨0x40342f,0x403437,.rdi,.stack 0x221⟩,
    ⟨0x403437,0x40343f,.rsi,.stack 0xf8⟩,
    ⟨0x40343f,0x403444,.rdx,.immediate 0x41⟩])

private theorem certified403444 : ∀ op ∈ setup403444.2, op.Certified := by
  intro op member
  simp only [setup403444, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨assignFast F4011a0P08.row40342f .rdi (.stack 0x221) (fun _ _ _ eff => eff.writes), F4011a0P08.step40342f⟩
  · exact ⟨assignFast F4011a0P08.row403437 .rsi (.stack 0xf8) (fun _ _ _ eff => eff.writes), F4011a0P08.step403437⟩
  · exact ⟨assignFast F4011a0P08.row40343f .rdx (.immediate 0x41) (fun _ _ _ eff => eff.writes), F4011a0P08.step40343f⟩

theorem args403444 {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x403444) :
    s.regValue .rdi = 0x447bf1 ∧ s.regValue .rdx = 0x41 := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup403444)
    (by decide +kernel) certified403444 inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  have sp : s.regValue .rsp = start.get .rsp := vals .rsp
  have dest : s.regValue .rdi = start.get .rsp + 0x221 := vals .rdi
  rw [← sp, phaseRsp_eq inv.endpoint.refined.machine active pc (by decide)] at dest
  exact ⟨dest, vals .rdx⟩

private def setup402bfc : Nat × List Instruction :=
  (0x402bfc, [⟨0x402bf5,0x402bfa,.rdx,.immediate 0x361d⟩,
    ⟨0x402bfa,0x402bfc,.rsi,.immediate 0⟩])

private theorem certified402bfc : ∀ op ∈ setup402bfc.2, op.Certified := by
  intro op member
  simp only [setup402bfc, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨assignFast F4011a0P06.row402bf5 .rdx (.immediate 0x361d) (fun _ _ _ eff => eff.writes), F4011a0P06.step402bf5⟩
  · refine ⟨assignFast F4011a0P06.row402bfa .rsi (.immediate 0) ?_, F4011a0P06.step402bfa⟩
    intro s i u eff
    have writes := eff.writes
    change u.regValue .rsi = (((s.regValue .rsi).setWidth 32 ^^^ (s.regValue .rsi).setWidth 32).setWidth 64) at writes
    simpa [RegisterSource.value] using writes

theorem args402bfc {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x402bfc) :
    s.regValue .rdx = 0x361d := by
  obtain ⟨_,_,start,_,_,vals⟩ := registersFromSetup (b := setup402bfc)
    (by decide +kernel) certified402bfc inv src.extra.transfers src.prefixMachine active (pc ▸ rfl)
  exact vals .rdx

end ProvableZdr.Gate.Proof.Pid1Prov
