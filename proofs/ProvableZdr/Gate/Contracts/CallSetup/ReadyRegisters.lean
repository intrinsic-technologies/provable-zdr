import ProvableZdr.Gate.Contracts.CallSetup.AssignmentBlock
import ProvableZdr.Gate.Contracts.CallSetup.AssignmentRule
import ProvableZdr.Gate.Contracts.CallSetup.SetupGcmSeal
import ProvableZdr.Gate.Contracts.CallSetup.Literals

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess CryptoBridge Crypto
set_option maxRecDepth 8192

def readyRows : List AssignmentRule := [
  gate_assignment 0x4012fd, 5, .rcx, .immediate 17,
    (mov_r32_imm32_effect_step _ 0xb9 (by decide) 17), (mov_r32_imm32_effect_exact _ 0xb9 (by decide) 17),
  gate_assignment 0x401302, 6, .r9, .immediate 5,
    (mov_r32_imm32_rex_effect_step _ 0x41 0xb9 (by decide) (by decide) 5),
    (mov_r32_imm32_rex_effect_exact _ 0x41 0xb9 (by decide) (by decide) 5),
  gate_assignment 0x401308, 3, .rdi, .copy .rbx,
    (mov_r64_r64_effect_step _ 0x48 0xdf (by decide) (by decide)),
    (mov_r64_r64_effect_exact _ 0x48 0xdf (by decide) (by decide)),
  gate_assignment 0x40130b, 7, .rsi, .immediate 0x407142,
    (mov_r64_imm32_effect_step _ 0x48 0xc6 (by decide) (by decide) (by decide) 0x407142),
    (mov_r64_imm32_effect_exact _ 0x48 0xc6 (by decide) (by decide) (by decide) 0x407142),
  gate_assignment 0x401312, 7, .rdx, .immediate 0x407131,
    (mov_r64_imm32_effect_step _ 0x48 0xc2 (by decide) (by decide) (by decide) 0x407131),
    (mov_r64_imm32_effect_exact _ 0x48 0xc2 (by decide) (by decide) (by decide) 0x407131)]

private noncomputable def readyBlock : BlockSpan := callBlocks[1]'(by decide +kernel)

theorem ready_call_constants_on {h s w} (transfers : PriorTransfers h) (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401319) :
    reg s .rsi = 0x407142 ∧ reg s .rdx = 0x407131 ∧ reg s .rcx = 17 ∧ reg s .r9 = 5 := by
  have member : readyBlock ∈ callBlocks := List.getElem_mem ..
  have atPC : s.RIP = readyBlock.pc readyBlock.steps := pc
  have rs := assignment_block_when member PriorTransfers (fun q => q.prefix) (fun q _ => q) readyRows
    (readyBlock.steps-readyRows.length) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) transfers inv sel atPC
  exact ⟨congrArg BitVec.toNat (rs .rsi 0x407142 (by decide +kernel)),
    congrArg BitVec.toNat (rs .rdx 0x407131 (by decide +kernel)),
    congrArg BitVec.toNat (rs .rcx 17 (by decide +kernel)),
    congrArg BitVec.toNat (rs .r9 5 (by decide +kernel))⟩

theorem ready_call_constants (coverage : GateTransferCoverage) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401319) :
    reg s .rsi = 0x407142 ∧ reg s .rdx = 0x407131 ∧ reg s .rcx = 17 ∧ reg s .r9 = 5 :=
  ready_call_constants_on (coverage.prior inv) inv sel pc

theorem seal_callers_of_pointers (coverage : GateTransferCoverage)
    (ready : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x401319 →
      reg s .rdi = 0x451070 ∧ reg s .r8 = 0x5510e9 ∧ s.RFLAGS.DF = 0)
    (reply : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40659f →
      s.RFLAGS.DF = 0 ∧ reg s .rdi = 0x451070 ∧ reg s .rdx = 0x4072d8 ∧ reg s .rcx = 15 ∧
        reg s .r8 = 0x5510f1) : GcmSealCallers := by
  constructor
  · intro h s w inv sel pc
    obtain ⟨key,out,df⟩ := ready inv sel pc
    obtain ⟨nonce,aad,n,_⟩ := ready_call_constants coverage inv sel pc
    exact ⟨key,nonce,aad,n,out,df⟩
  · intro h s w inv sel pc
    obtain ⟨df,key,aad,len,out⟩ := reply inv sel pc
    exact ⟨key,aad,len,out,df⟩

end ProvableZdr.Gate.Proof.CallSetup
