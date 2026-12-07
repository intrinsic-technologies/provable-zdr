import X86Proofs.Program.ReadWrite.LoadFlags
import X86Proofs.Instructions.MovLoad.Step
import P256.Proofs.Common.Instructions.Mul.Memory.Decode
import P256.Proofs.Common.Instructions.Mul.Memory.Form

set_option autoImplicit false

open X86Proofs

namespace P256.Proofs.Common.Instructions

open X86 X86.Machine X86.UserProcess X86.Helpers

theorem mul_m64_step [Bindings] (s : RamState) (h : ReadyToStep s) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (hcode : BytesAt s s.RIP (rex :: 0xF7 :: am.modrm 4 :: am.tail))
    (hlow : s.RIP.toNat + (3 + am.tail.length) ≤ 2^32)
    (hread : MemReadable s (am.addrAt s (3 + am.tail.length)) 8) :
    X86.Machine.step s = some (.next (afterStep s (3 + am.tail.length) fun t =>
      mulResult64 {dataAccess t "load" with
        Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))}
        ((Operand.mem (am.addrAt s (3 + am.tail.length)) : Operand 64).read t))) := by
  have hlow' : s.RIP.toNat + (rex :: 0xF7 :: am.modrm 4 :: am.tail).length ≤ 2^32 := by
    simp only [List.length_cons]; omega
  have hdecode := decodeLegacy0_run_of_rex_F7_mul_memory s h rex (am.modrm 4)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) (by rw [AddrMode.modrmReg_modrm]) am.tail hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (rex :: 0xF7 :: am.modrm 4 :: am.tail) :=
    hcode
  have hea := effectiveAddress_run (beforeFetch s) 4 h.fetchReady h.ram.cpu.ds h.ram.cpu.ss am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j _ => getElem?_cons3 _ _ _ _ j) (by simp; omega) (by have := am.tail_length_le; omega)
  rw [show 4 + am.tail.length = 3 + am.tail.length + 1 by omega] at hea
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), flatData am.isStack,
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (3 + am.tail.length + 1)) := hea
  let t := afterFetches (beforeFetch s) (3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have ht : DataReady t := h.dataReady.of_sameControls ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl rfl rfl h.ram.memory.tables
  have haddr : am.addr (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) =
      am.addrAt s (3 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))
  rw [haddr] at hrip
  rw [mul_m64_form _ t _ _ _ _ (hrex.operand_size s.DS) rfl rfl _ _ _ _ _ hea hrip ht hread.low
    hread.mem] at hdecode
  apply eq_of_finishDecoded (fun t : RamState => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0xF7 _ hrex.rexPrefix (legacyOpcode_of_check _ ⟨by decide, by decide⟩)
    hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

theorem ReadyToStep.afterStep_mulLoad [Bindings] {s : RamState} (h : ReadyToStep s) (length : Nat)
    (src : RamState → BitVec 64) (nextIP : BitVec 64) :
    ReadyToStep (afterStep s length fun t =>
      mulResult64 {dataAccess t "load" with Next_IP := nextIP} (src t)) := by
  refine h.of_fixedPart ?_ rfl
  simp only [fixedPart, afterStep, finishStep, mulResult64, setFlags, afterFetches,
    beforeFetch, resetStepFields, clearStatusFlags_store, dataAccess]

end P256.Proofs.Common.Instructions
