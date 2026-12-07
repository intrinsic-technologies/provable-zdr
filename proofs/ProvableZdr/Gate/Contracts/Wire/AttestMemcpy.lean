import ProvableZdr.Gate.Contracts.CallSetup.StoreBytes
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs X86 X86.UserProcess X86Proofs X86Proofs.Lift

local instance : X86.Machine.Bindings := Platform.Profile.bindings 0

private theorem locate_lead : Control.locate 0x406807 = some
    ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 1, 7, Img.Fn.f_4067f0.b1 Img.place_f_4067f0⟩ := by
  kernel_rfl

theorem memcpy_lead_stores {s : KernelState} (i : StepInputs) (pc : s.RIP = 0x406807) :
    let t := attemptState s i.bits
    pid1Stores s i = if rcx.read t = 0 then [] else writeBytes
      ⟨(Operand.mem (rdi.read t) : Operand 8), (Operand.mem (rsi.read t) : Operand 8).read t⟩ := by
  intro t
  unfold pid1Stores
  rw [pc,locate_lead]
  change (repMovsStepEffect 8 0x406807 2 t).writes.flatMap writeBytes = _
  by_cases empty : rcx.read t = 0 <;> simp only [repMovsStepEffect,empty,ite_true,ite_false,repMovsIterEffect,List.flatMap_cons,List.flatMap_nil] <;> simp [writeBytes]

private theorem locate_word : Control.locate 0x406813 = some
    ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 3, 11, Img.Fn.f_4067f0.b3 Img.place_f_4067f0⟩ := by
  kernel_rfl

theorem memcpy_word_stores {s : KernelState} (i : StepInputs) (pc : s.RIP = 0x406813) :
    let t := attemptState s i.bits
    pid1Stores s i = if rcx.read t = 0 then [] else writeBytes
      ⟨(Operand.mem (rdi.read t) : Operand 64), (Operand.mem (rsi.read t) : Operand 64).read t⟩ := by
  intro t
  unfold pid1Stores
  rw [pc,locate_word]
  change (repMovsStepEffect 64 0x406813 3 t).writes.flatMap writeBytes = _
  by_cases empty : rcx.read t = 0 <;> simp only [repMovsStepEffect,empty,ite_true,ite_false,repMovsIterEffect,List.flatMap_cons,List.flatMap_nil] <;> simp [writeBytes]

private theorem locate_tail : Control.locate 0x40681c = some
    ⟨⟨Img.Fn.f_4067f0.fn, Img.place_f_4067f0⟩, 5, 14, Img.Fn.f_4067f0.b5 Img.place_f_4067f0⟩ := by
  kernel_rfl

theorem memcpy_tail_stores {s : KernelState} (i : StepInputs) (pc : s.RIP = 0x40681c) :
    let t := attemptState s i.bits
    pid1Stores s i = if rcx.read t = 0 then [] else writeBytes
      ⟨(Operand.mem (rdi.read t) : Operand 8), (Operand.mem (rsi.read t) : Operand 8).read t⟩ := by
  intro t
  unfold pid1Stores
  rw [pc,locate_tail]
  change (repMovsStepEffect 8 0x40681c 2 t).writes.flatMap writeBytes = _
  by_cases empty : rcx.read t = 0 <;> simp only [repMovsStepEffect,empty,ite_true,ite_false,repMovsIterEffect,List.flatMap_cons,List.flatMap_nil] <;> simp [writeBytes]

end ProvableZdr.Gate.Contracts.Wire
