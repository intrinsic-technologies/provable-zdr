import P256.Proofs.SecretKeyWrapper.Pre
import P256.Proofs.Program.SaveRegisters
import P256.Proofs.Program.StackAllocate

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

abbrev savedMemory := Program.saveMemory

def saveComponents (s : RamState) : List Component := saveFrame s ++ [.reg 4, .flags, .rip]

structure SavedEntry [Bindings] (initial s : RamState) : Prop where
  execution : Advances (returnBoundary initial) 7 initial s
  ready : ReadyToStep s
  loaded : ProgramLoaded s
  rip : s.RIP = 0x101a01
  rsp : stackPtr s = stackPtr initial - 216
  memory : s.external = savedMemory initial
  agrees : AgreesExcept (saveComponents initial) initial s
  frame : MemoryWriteFrame initial s (wrapperRegions secretKeyFromBytes initial)

theorem save_correct [bindings : Bindings] {s : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings s)
    (hm : SupportedIntegerMachineState bindings.processor s)
    (h : ValidCallWithSlices secretKeyFromBytes s [input] slices) :
    ∃ t, SavedEntry s t := by
  obtain ⟨u, run, ready, loaded, rip, rsp, memory, ag⟩ :=
    save_registers (codeOffset := 0x19f0) h.stackAvailable.1 (call_stack_avoids h)
      (outer_boundary h hm hb) (readyToStep hm hb) h.programLoaded (by decide) h.atEntryPoint
      (by constructor <;> decide +kernel)
  obtain ⟨t, runt, readyt, loadedt, ript, rspt, memoryt, agt⟩ :=
    stack_allocate32 0x19fa 168 ready loaded (outer_boundary h hm hb) rip
      (by decide) (by decide +kernel)
  have agrees : AgreesExcept (saveComponents s) s t := ag.trans agt
  refine ⟨t, ⟨run.trans runt, readyt, loadedt, ript, ?_, memoryt.trans memory, agrees, ?_⟩⟩
  · rw [rspt, rsp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · apply agrees.memoryWriteFrame
    intro c hc a hv
    simp only [saveComponents, saveFrame, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
    all_goals try exact hv.elim
    all_goals exact ⟨callStack secretKeyFromBytes s, by simp [wrapperRegions],
      stack_component_within h.stackAvailable.1 (by decide) (by decide) hv⟩

theorem savedMemory_return (s : RamState) :
    memLoad (savedMemory s) (stackPtr s) 64 = (returnBoundary s).rip := by
  change memLoad (savedMemory s) (stackPtr s) 64 = memLoad s.external (stackPtr s) 64
  simp only [savedMemory, saveMemory, BitVec.sub_eq_add_neg]
  repeat rw [memLoad_memStore_apart_right _ (stackPtr s) _ _ 64
    (by unfold OffsetsApart; decide +kernel) (by decide) (by decide)]

end P256.Proofs.SecretKeyWrapper
