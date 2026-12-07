import ProvableZdr.Llama2c.BuildTokenizer.BuildNull
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer

/-- The vocabulary-pointer store is the first instruction to use the null
    table. Its three-instruction prefix changes neither memory nor history.
    The certificate uses R14 on the register map at the faulting PC. -/
theorem tableFaultStepsGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 14=0) (hole : (Memory.space m).mappingAt? 0=none) (current : CallsTaskEntry m tid)
    (quiet : NoArmedTimer m) (process : FaultProcess m tid) (low : VectorNull.LowPages (Memory.space m)) :
    CallsSegment L tid obs (fun acc u => acc=base ∧ Thread.pc Img.image u=some 0x4044a4 ∧
      u.stack=s ∧ u.cursor.store=m ∧ StepsN Img.image 3 (block 17 b17 v m s) u ∧ Represented.WordAt u 14 0 ∧ Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u))
      3 base (block 17 b17 v m s) := by
  obtain ⟨u,steps,pc,stack,mem,stuck,raw,page⟩ := tableOperands v m s zero hole
  have cert := tableCertificate pc raw stuck page (mem ▸ current) (mem ▸ process) (mem ▸ low)
  apply CallsInvariant.steps (b:=0) (fun loc => loc "build_tokenizer" _ 17 _ lookup rfl) steps
  refine ⟨fun _ a u => NoArmedTimer u.cursor.store ∧ a=base ∧ Thread.pc Img.image u=some 0x4044a4 ∧
    u.stack=s ∧ u.cursor.store=m ∧ StepsN Img.image 3 (block 17 b17 v m s) u ∧ Represented.WordAt u 14 0 ∧ Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u),
    fun _ _ _ h => .inl h.2,?_,mem ▸ quiet,rfl,pc,stack,mem,steps,raw,cert⟩
  intro _ _ _ t file desc state deadline _ h found target armed
  exact (h.1 file desc state deadline found target armed).elim

theorem tableFaultGame {K : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 14=0) (hole : (Memory.space m).mappingAt? 0=none) (current : CallsTaskEntry m tid)
    (quiet : NoArmedTimer m) (process : FaultProcess m tid) (low : VectorNull.LowPages (Memory.space m)) :
    CallsSegment L tid obs (fun acc u => acc=base ∧ Thread.pc Img.image u=some 0x4044a4 ∧
      u.stack=s ∧ u.cursor.store=m ∧ Represented.WordAt u 14 0 ∧ Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u))
      3 base (block 17 b17 v m s) := by
  apply Calls.mapEnd (tableFaultStepsGame (L:=L) obs base v m s zero hole current quiet process low)
  rintro acc u ⟨log,pc,stack,store,_,reg,fault⟩
  exact ⟨log,pc,stack,store,reg,fault⟩

end ProvableZdr.Llama2c.BuildTokenizer.Build
