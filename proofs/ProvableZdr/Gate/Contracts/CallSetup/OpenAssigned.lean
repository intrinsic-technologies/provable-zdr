import ProvableZdr.Gate.Contracts.CallSetup.AssignmentRule
import ProvableZdr.Gate.Contracts.CallSetup.AssignmentBlock
import ProvableZdr.Gate.Contracts.CallSetup.WeightsForward

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess Crypto
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def loadOpenRows : List AssignmentRule := [
  gate_assignment 0x404d37, 8, .r8, .stack 0x160,
    (lea_r64_effect_step _ 0x4c (by decide) 0 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
    (lea_r64_effect_exact _ 0x4c (by decide) 0 (.sib 4 none 0 (.d32 0x160)) (by decide) (by decide) (by decide)),
  gate_assignment 0x404d3f, 5, .rdx, .immediate 1,
    (mov_r32_imm32_effect_step _ 0xba (by decide) 1),(mov_r32_imm32_effect_exact _ 0xba (by decide) 1),
  gate_assignment 0x404d44, 6, .r9, .immediate 32,
    (mov_r32_imm32_rex_effect_step _ 0x41 0xb9 (by decide) (by decide) 32),
    (mov_r32_imm32_rex_effect_exact _ 0x41 0xb9 (by decide) (by decide) 32),
  gate_assignment 0x404d4a, 2, .rcx, .immediate 0,
    (xor_r32_r32_effect_step _ 0xc9 (by decide)),(xor_r32_r32_effect_exact _ 0xc9 (by decide))]

private def recordRows : List AssignmentRule := [
  gate_assignment 0x401245, 5, .rcx, .immediate 15,
    (mov_r32_imm32_effect_step _ 0xb9 (by decide) 15),(mov_r32_imm32_effect_exact _ 0xb9 (by decide) 15),
  gate_assignment 0x40124a, 3, .rdi, .copy .rbx,
    (mov_r64_r64_effect_step _ 0x48 0xdf (by decide) (by decide)),
    (mov_r64_r64_effect_exact _ 0x48 0xdf (by decide) (by decide)),
  gate_assignment 0x40124d, 3, .rdx, .copy .rax,
    (mov_r64_r64_effect_step _ 0x48 0xc2 (by decide) (by decide)),
    (mov_r64_r64_effect_exact _ 0x48 0xc2 (by decide) (by decide)),
  gate_assignment 0x401250, 3, .r8, .copy .r14,
    (mov_r64_r64_effect_step _ 0x4d 0xf0 (by decide) (by decide)),
    (mov_r64_r64_effect_exact _ 0x4d 0xf0 (by decide) (by decide)),
  gate_assignment 0x401253, 3, .r9, .copy .r15,
    (mov_r64_r64_effect_step _ 0x4d 0xf9 (by decide) (by decide)),
    (mov_r64_r64_effect_exact _ 0x4d 0xf9 (by decide) (by decide))]

def RecordStart : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401245 →
  s.regValue .rbx = 0x451060 ∧ s.regValue .rsi = 0x447bb0 ∧
    (s.regValue .rax = 0x4072c6 ∨ s.regValue .rax = 0x4070e0) ∧
    s.regValue .r14 = 0x4510c8 ∧ reg s .r15 ≤ 0x100008

private structure RecordArgs where
  aad : BitVec 64
  label : aad = 0x4072c6 ∨ aad = 0x4070e0
  count : BitVec 64
  bound : count.toNat ≤ 0x100008

private def initial (a : RecordArgs) : KnownRegs
  | .rbx => some 0x451060 | .rsi => some 0x447bb0 | .rax => some a.aad
  | .r14 => some 0x4510c8 | .r15 => some a.count | _ => none

theorem record_open_forward_when (Q : List Edge → Prop) (back : ∀ {h e}, Q (h ++ [e]) → Q h)
    (transfers : ∀ {h s w}, Q h → Invariant installed h s w → PriorTransfers h)
    (source : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s → s.RIP = 0x401245 →
      s.regValue .rbx = 0x451060 ∧ s.regValue .rsi = 0x447bb0 ∧
        (s.regValue .rax = 0x4072c6 ∨ s.regValue .rax = 0x4070e0) ∧
        s.regValue .r14 = 0x4510c8 ∧ reg s .r15 ≤ 0x100008)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401256)
    (df : s.RFLAGS.DF = 0) : GcmRegisters .request s ∨ GcmRegisters .finish s := by
  let b := callBlocks[0]'(by decide +kernel)
  let start := b.steps-recordRows.length
  have mem : b ∈ callBlocks := List.getElem_mem ..
  obtain ⟨a,regs⟩ := assignment_block_cases_when initial mem Q back transfers recordRows start
    (by decide +kernel) (by decide) (by decide +kernel)
    (fun {h t w} q prior active ip => by
      obtain ⟨key,iv,label,buf,len⟩ := source q prior active (ip.trans (by decide +kernel))
      refine ⟨⟨t.regValue .rax,label,t.regValue .r15,len⟩,?_⟩
      intro g v eq
      cases g <;> simp [initial] at eq <;> subst v <;> first | rfl | assumption) qh inv sel (pc.trans (by decide +kernel))
  have key := regs .rdi 0x451060 rfl
  have iv := regs .rsi 0x447bb0 rfl
  have ad := regs .rdx a.aad rfl
  have n := regs .rcx 15 rfl
  have buf := regs .r8 0x4510c8 rfl
  have len := Nat.le_trans (Nat.le_of_eq (congrArg BitVec.toNat (regs .r9 a.count rfl))) a.bound
  rcases a.label with request | finish
  · exact .inl ⟨congrArg BitVec.toNat key,congrArg BitVec.toNat iv,congrArg BitVec.toNat (ad.trans request),
      congrArg BitVec.toNat n,congrArg BitVec.toNat buf,len,df⟩
  · exact .inr ⟨congrArg BitVec.toNat key,congrArg BitVec.toNat iv,congrArg BitVec.toNat (ad.trans finish),
      congrArg BitVec.toNat n,congrArg BitVec.toNat buf,len,df⟩

theorem record_open_forward (coverage : GateTransferCoverage) (source : RecordStart) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x401256)
    (df : s.RFLAGS.DF = 0) : GcmRegisters .request s ∨ GcmRegisters .finish s :=
  record_open_forward_when (fun _ => True) (fun _ => trivial) (fun _ iv => coverage.prior iv)
    (fun _ prior => source prior) trivial inv sel pc df

theorem load_open_forward_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x404d4c) (key : reg s .rdi = 0x447a70)
    (nonce : reg s .rsi = 0x447a80) (df : s.RFLAGS.DF = 0) : GcmRegisters .load s := by
  let b := callBlocks[16]'(by decide +kernel)
  have mem : b ∈ callBlocks := List.getElem_mem ..
  have regs := assignment_block_when mem PriorTransfers (fun q => q.prefix) (fun q _ => q) loadOpenRows
    (b.steps-loadOpenRows.length) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    transfers inv sel (pc.trans (by decide +kernel))
  exact ⟨key,nonce,congrArg BitVec.toNat (regs .rdx 1 rfl),congrArg BitVec.toNat (regs .rcx 0 rfl),
    congrArg BitVec.toNat (regs .r8 0x447b30 rfl),Nat.le_of_eq (congrArg BitVec.toNat (regs .r9 32 rfl)),df⟩

theorem load_open_forward (coverage : GateTransferCoverage) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x404d4c) (key : reg s .rdi = 0x447a70)
    (nonce : reg s .rsi = 0x447a80) (df : s.RFLAGS.DF = 0) : GcmRegisters .load s :=
  load_open_forward_on (coverage.prior inv) inv sel pc key nonce df

theorem open_callers_of_sources (coverage : GateTransferCoverage) (weights : WeightsBlockSource) (record : RecordStart)
    (load : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x404d4c →
      reg s .rdi = 0x447a70 ∧ reg s .rsi = 0x447a80)
    (forward : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat ∈ openOp.sites →
      s.RFLAGS.DF = 0) : GcmOpenCallers := by
  intro h s w inv sel pc
  have df := forward inv sel pc
  simp only [openOp,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with recPC | wtPC | ldPC
  · rcases record_open_forward coverage record inv sel (BitVec.toNat_inj.mp recPC) df with req | finish
    · exact ⟨.request,recPC,req⟩
    · exact ⟨.finish,recPC,finish⟩
  · exact ⟨.weights,wtPC,weights_registers_forward coverage weights inv sel (BitVec.toNat_inj.mp wtPC) df⟩
  · have ip : s.RIP = 0x404d4c := BitVec.toNat_inj.mp ldPC
    obtain ⟨key,nonce⟩ := load inv sel ip
    exact ⟨.load,ldPC,load_open_forward coverage inv sel ip key nonce df⟩

end ProvableZdr.Gate.Proof.CallSetup
