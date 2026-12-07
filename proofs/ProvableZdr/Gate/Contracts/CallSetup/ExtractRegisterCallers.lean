import ProvableZdr.Gate.Contracts.CallSetup.AssignmentBlock
import ProvableZdr.Gate.Contracts.CallSetup.ExtractAssignments
import ProvableZdr.Gate.Contracts.CallSetup.SetupLabeledExtract

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser X86 Crypto
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

def ExtractSite.blockIndex : ExtractSite → Nat
  | .eae => 8 | .pskId => 10 | .infoHash => 11 | .secret => 12

noncomputable def ExtractSite.span (k : ExtractSite) : BlockSpan :=
  callBlocks[k.blockIndex]'(by cases k <;> decide +kernel)

def ExtractMemory (k : ExtractSite) (s : KernelState) : Prop :=
  s.RFLAGS.DF = 0 ∧ ∀ i : Fin 4, Control.frameWord s (0x4479f0+8*i.val) k.cells[i].1 ∧
    Control.frameWord s (k.lens+8*i.val) k.cells[i].2

theorem extract_caller_at (k : ExtractSite) (coverage : GateTransferCoverage)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP.toNat = k.pc)
    (mem : ExtractMemory k s) : ExtractCaller k s := by
  let rows := extractRows k
  let b := k.span
  let offset := b.steps - rows.length
  have member : b ∈ callBlocks := List.getElem_mem ..
  have endPC : (b.pc b.steps).toNat = k.pc := by cases k <;> decide +kernel
  have regs := assignment_block member coverage rows offset
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel) inv sel
    (BitVec.toNat_inj.mp (ip.trans endPC.symm))
  have atReg (g : Syntax.Reg) (n : Nat) (eq : rows.foldl AssignmentRule.assign phaseRegs g = some (BitVec.ofNat 64 n))
      (small : n < 2^64) : reg s g = n := by
    have val := congrArg BitVec.toNat (regs g _ eq)
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at val
    cases g <;> exact val
  exact ⟨atReg .rdi _ (by cases k <;> decide +kernel) (by decide),
    atReg .rsi _ (by cases k <;> decide +kernel) (by decide),
    atReg .rdx _ (by cases k <;> decide +kernel) (by cases k <;> decide),
    atReg .rcx _ (by cases k <;> decide +kernel) (by cases k <;> decide),
    atReg .r8 _ (by cases k <;> decide +kernel) (by cases k <;> decide),
    atReg .r9 _ (by cases k <;> decide +kernel) (by decide),mem.1,mem.2⟩

theorem extract_callers_of_memory (coverage : GateTransferCoverage)
    (memory : ∀ k : ExtractSite, ∀ {h s w}, Invariant installed h s w → Control.selected s →
      s.RIP.toNat = k.pc → ExtractMemory k s) : ExtractCallers := by
  intro h s w inv active pc
  simp only [extractOp,List.mem_cons,List.not_mem_nil,or_false] at pc
  have which : ∃ k : ExtractSite, s.RIP.toNat = k.pc := by
    rcases pc with p | p | p | p
    · exact ⟨.eae,p⟩
    · exact ⟨.pskId,p⟩
    · exact ⟨.infoHash,p⟩
    · exact ⟨.secret,p⟩
  obtain ⟨k,atPC⟩ := which
  exact ⟨k,atPC,extract_caller_at k coverage inv active atPC (memory k inv active atPC)⟩

end ProvableZdr.Gate.Proof.CallSetup
