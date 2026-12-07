import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Img.Evals2
import X86Proofs.Lift.Generated.Values.Jmp

namespace ProvableZdr.Llama2c.Main
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.Platform
set_option maxRecDepth 18000

/-- For a memory-indirect jump the eight-byte operand must be readable, and the RIP
loaded from it must lie below the user limit, for every instruction input. -/
theorem jumpInputs {p : BitVec 64} {len : Nat} {am : AddrMode} {s : KernelState} (rip : s.RIP = p) :
    ForAllInputs (DataJmpMemPre p len am) s ↔
      Readable s.external (am.addr s (p + BitVec.ofNat 64 len)) 8 ∧ (jmpM64Effect p len am s).rip.toNat < Memory.userLimit := by
  constructor
  · intro h
    exact ⟨(forAllInputs_dataLoadPre rip).mp (fun tsc pfp => (h tsc pfp).1),(h 0 true).2⟩
  · intro h tsc pfp
    exact ⟨(forAllInputs_dataLoadPre rip).mpr h.1 tsc pfp,h.2⟩

private theorem jumpEval {cm : CodeMap} {p : BitVec 64} {m : KernelData} {len : Nat} {am : AddrMode}
    {rs : List Reg} {args : Values Value rs.length} :
    OpOn.eval cm (.exec p (ForAllInputs (DataJmpMemPre p len am)) (jmpM64Effect p len am) rs) args m =
      if Readable m (am.addr (Op.state p rs args m) (p + BitVec.ofNat 64 len)) 8 ∧
          (jmpM64Effect p len am (Op.state p rs args m)).rip.toNat < Memory.userLimit then
        some (⟨1,0⟩,m) else none := by
  have noMem : ∀ (s : KernelState), ∀ c ∈ (jmpM64Effect p len am s).components, c.isMem = false :=
    fun _ => noMem_of_filter (by rw [jmpM64Effect_components]; rfl)
  have guard : Guard cm (ForAllInputs (DataJmpMemPre p len am)) (jmpM64Effect p len am) (Op.state p rs args m) m ↔
      Readable m (am.addr (Op.state p rs args m) (p + BitVec.ofNat 64 len)) 8 ∧
      (jmpM64Effect p len am (Op.state p rs args m)).rip.toNat < Memory.userLimit := by
    rw [Guard,jumpInputs (Op.state_RIP_kernel rs args m),Op.state_external_kernel]
    exact and_iff_left (writesOk_noMem (noMem _))
  by_cases h : Readable m (am.addr (Op.state p rs args m) (p + BitVec.ofNat 64 len)) 8 ∧
      (jmpM64Effect p len am (Op.state p rs args m)).rip.toNat < Memory.userLimit
  · simp only [OpOn.eval,guard.mpr h,h,and_self,↓reduceIte,external_noMem (noMem _),Op.state_external_kernel]
  · simp only [OpOn.eval,mt guard.mp h,h,↓reduceIte]

def lane (v : Regs) : BitVec 64 := ((Value.get 64 v[0]).setWidth 8).setWidth 64
def tableAddress (v : Regs) := (lane v <<< 3)+4273152
def loaded (v : Regs) (m : KernelData) := memLoad m (tableAddress v) 64

open Img.Fn.main in
attribute [local cfg_eval] jumpEval movzxR32R8Effect_components jmpM64Effect_components in
theorem_by switch_eval (cm : CodeMap) (mem : KernelData) (π : Placement) (v : Regs) :
    (b9 π).eval (dialect cm) v mem = _ := by
  cfg_eval
  lift_evaluated
  cfg_name_stores
  rfl

end ProvableZdr.Llama2c.Main
