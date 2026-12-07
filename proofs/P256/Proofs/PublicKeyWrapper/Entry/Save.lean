import P256.Spec.Program.Functions
import P256.Proofs.Program.PushSequenceFrame
import P256.Proofs.Program.StackAllocate
import P256.Proofs.Program.WrapperMemory

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Entry

open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program Prelude
open X86 X86.Machine X86.UserProcess X86Proofs
def saveMemory (s : RamState) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore s.external
    (stackPtr s-8) (s.regValue .rbp)) (stackPtr s-16) (s.regValue .r15))
    (stackPtr s-24) (s.regValue .r14)) (stackPtr s-32) (s.regValue .r13))
    (stackPtr s-40) (s.regValue .r12)) (stackPtr s-48) (s.regValue .rbx)

def saveComponents (s : RamState) : List Component :=
  [.reg 4, .flags, .rip, .mem (stackPtr s-8) 8, .mem (stackPtr s-16) 8,
    .mem (stackPtr s-24) 8, .mem (stackPtr s-32) 8, .mem (stackPtr s-40) 8,
    .mem (stackPtr s-48) 8]

structure SavedEntry [Bindings] (initial s : RamState) : Prop where
  execution : Advances (returnBoundary initial) 7 initial s
  ready : ReadyToStep s
  loaded : ProgramLoaded s
  rip : s.RIP = 0x101d21
  rsp : stackPtr s = stackPtr initial - 344
  memory : s.external = saveMemory initial
  agrees : AgreesExcept (saveComponents initial) initial s
  frame : MemoryWriteFrame initial s (wrapperRegions secretKeyPublicKey initial)

theorem save_correct [bindings : Bindings] {s : RamState} {input : ByteArray}
    {slices : Array Input}
    (hb : MachineRamUnitStrideDecodable bindings s)
    (hm : SupportedIntegerMachineState bindings.processor s)
    (h : ValidCallWithSlices secretKeyPublicKey s [input] slices) :
    ∃ t, SavedEntry s t := by
  obtain ⟨u, run, ready, loaded, rip, rsp, memory, ag⟩ :=
    push_sequence (s := s) (t := s) (offset := 0) (codeOffset := 0x1d10) [5,15,14,13,12,3]
      h.stackAvailable.1 (call_stack_avoids h) (outer_boundary h hm hb)
      (readyToStep hm hb) h.programLoaded (fun _ ha => ha) (by simp) h.atEntryPoint
      (by decide) (by decide) (by decide) (fun _ _ => rfl) (by simp only [PushSequenceCode]; decide +kernel)
  obtain ⟨t, runt, readyt, loadedt, ript, rspt, memoryt, agt⟩ :=
    stack_allocate32 0x1d1a 296 ready loaded (outer_boundary h hm hb) rip
      (by decide) (by decide +kernel)
  have agrees : AgreesExcept (saveComponents s) s t := by
    apply (ag.trans agt).mono
    intro c hc
    simp only [pushSequenceFrame, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with (((rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl) |
      (rfl | rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl | rfl))) | rfl | rfl | rfl
    all_goals simp [saveComponents]
  refine ⟨t, ⟨run.trans runt, readyt, loadedt, ript, ?_, ?_, agrees, ?_⟩⟩
  · rw [rspt, rsp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · exact memoryt.trans memory
  · apply agrees.memoryWriteFrame
    intro c hc a hv
    simp only [saveComponents, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact hv.elim
    all_goals refine ⟨callStack secretKeyPublicKey s, by simp [wrapperRegions], ?_⟩
    · exact stack_component_within h.stackAvailable.1 (offset := 8) (by decide) (by decide) hv
    · exact stack_component_within h.stackAvailable.1 (offset := 16) (by decide) (by decide) hv
    · exact stack_component_within h.stackAvailable.1 (offset := 24) (by decide) (by decide) hv
    · exact stack_component_within h.stackAvailable.1 (offset := 32) (by decide) (by decide) hv
    · exact stack_component_within h.stackAvailable.1 (offset := 40) (by decide) (by decide) hv
    · exact stack_component_within h.stackAvailable.1 (offset := 48) (by decide) (by decide) hv

theorem saveMemory_words (s : RamState) :
    memLoad (saveMemory s) (stackPtr s-48) 64 = s.regValue .rbx ∧
    memLoad (saveMemory s) (stackPtr s-24) 64 = s.regValue .r14 ∧
    memLoad (saveMemory s) (stackPtr s-16) 64 = s.regValue .r15 ∧
    memLoad (saveMemory s) (stackPtr s) 64 = (returnBoundary s).rip := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact memLoad_memStore _ _ (by decide) (by decide) _
  · simp only [saveMemory, BitVec.sub_eq_add_neg]
    repeat rw [memLoad_memStore_apart _ _ _ _ _ 64
      (by unfold OffsetsApart; decide +kernel) (by decide) (by decide)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  · simp only [saveMemory, BitVec.sub_eq_add_neg]
    repeat rw [memLoad_memStore_apart _ _ _ _ _ 64
      (by unfold OffsetsApart; decide +kernel) (by decide) (by decide)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  · change memLoad (saveMemory s) (stackPtr s) 64 = memLoad s.external (stackPtr s) 64
    simp only [saveMemory, BitVec.sub_eq_add_neg]
    repeat rw [memLoad_memStore_apart_right _ (stackPtr s) _ _ 64
      (by unfold OffsetsApart; decide +kernel) (by decide) (by decide)]

theorem saveMemory_other (s : RamState) (r : Syntax.Reg) (hr : r ∈ [.rbp,.r12,.r13]) :
    memLoad (saveMemory s) (stackPtr s -
      (if r = .rbp then 8 else if r = .r12 then 40 else 32)) 64 = s.regValue r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals simp only [ite_true,ite_false,reduceCtorEq,saveMemory,BitVec.sub_eq_add_neg]
  all_goals
    repeat rw [memLoad_memStore_apart _ _ _ _ _ 64
      (by unfold OffsetsApart; decide +kernel) (by decide) (by decide)]
  all_goals exact memLoad_memStore _ _ (by decide) (by decide) _

theorem saveMemory_heapLength (s : RamState) :
    memLoad (saveMemory s) (stackPtr s+8) 64 = memLoad s.external (stackPtr s+8) 64 := by
  simp only [saveMemory, BitVec.sub_eq_add_neg]
  repeat rw [memLoad_memStore_apart _ (stackPtr s) _ _ _ 64
    (by unfold OffsetsApart; decide +kernel) (by decide) (by decide)]

end P256.Proofs.PublicKeyWrapper.Entry
