import ProvableZdr.Gate.Contracts.CallSetup.StoreRanges

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- Each record proves the address calculation against the actual located
lift body for arbitrary register and memory contents. -/
structure DispatcherStore where
  pc : Nat
  offset : Nat
  width : Nat
  body : 0x4011b1 ≤ pc ∧ pc ≤ 0x4057e4
  locals : offset + width ≤ 0x5e8
  range : ∀ (s : KernelState) (i : StepInputs), s.RIP.toNat = pc →
    pid1StoreRanges s i = [(s.regValue .rsp + BitVec.ofNat 64 offset, width)]

syntax "phase_store " num "," num "," num "," num "," num "," term : term

macro_rules
| `(phase_store $addr:num, $offset:num, $width:num, $block:num, $j:num, $body:term) =>
  `(({ pc := $addr, offset := $offset, width := $width, body := by decide, locals := by decide
       range := by
         intro s i atSite
         have pc : s.RIP = BitVec.ofNat 64 $addr := BitVec.toNat_inj.mp atSite
         let loc : Control.Location := ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, $block, $j, $body Img.place_f_4011a0⟩
         have found : Control.locate (BitVec.ofNat 64 $addr) = some loc := by kernel_rfl
         unfold pid1StoreRanges
         rw [pc, found]
         rfl } : DispatcherStore))

end ProvableZdr.Gate.Proof.CallSetup
