import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorExec
import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorBranch

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Proof Spec.Gate
attribute [local instance] bodyBindings

private theorem dispatch {a : CursorInput} {r : RamState} {k : KernelState} {s : lifted.State}
    (path : (program.sem (dialect Extracted.programImage)).Reaches a.origin s)
    (frames : ∀ f ∈ s.stack, lifted.FrameOk f)
    {blockCode n map phase count pc bytes} {tail : Block Op Label signature Reg.count n}
    (proof : BlockProof Extracted.programImage lifted blockCode map phase count pc bytes tail)
    {vs mem} (suffix : BlockSuffix Extracted.programImage (program.blocks s.location.label) s.location.arguments
      s.location.store tail vs mem) (head : CursorHead phase tail) (nz : bytes ≠ [])
    (ip : r.RIP = pc) (regs : At map vs r) (ext : ExtendsStore mem r.external)
    (flags : SameFlags (mappedFlag map) r k) (outputs : CursorOutputs phase vs {r with external := mem} k)
    (m : CursorMachine a r k) (ready : ReadyToStep r) (kernel : ReadyToStepAt 0 false k) (i : StepInputs) :
    ∃ t u, LiveStep a r t k u i := by
  have accepted := head.accepted
  match proof with
  | .exec spec target _ args remap rest =>
    apply cursor_exec path spec args (remapOk_spec remap) ip regs ext
      (suffix.atOperation (.head _ _ _ _ _)) flags outputs m ready kernel i
    intro v nextMem t u eval guard eq held newRegs newMem newFlags
    have nextPC := held.rip.trans ((congrArg Effect.rip eq.symm).trans (target _ guard))
    exact Or.inr (BlockCursor.afterInstruction a.run path frames (suffix.next eval) newMem newRegs newFlags nextPC rest)
  | .ret spec target args remap mask jtBound =>
    apply cursor_exec path spec args (remapOk_spec remap) ip regs ext
      (suffix.atOperation (.head _ _ _ _ _)) flags outputs m ready kernel i
    intro v nextMem t u eval _ eq held newRegs newMem newFlags
    have done := (suffix.next eval).eval
    obtain ⟨_,bound,tag⟩ := CommonOutputs.selected outputs eq _ target
    apply BlockCursor.afterReturn a.run a.returned path frames (done.trans rfl) _ (newRegs.args mask) newFlags mask newMem
    apply congrArg some
    rw [held.rip]
    exact (Vector.getElem_push_lt bound).trans tag
  | @BlockProof.jmp _ _ _ _ _ _ _ _ _ _ inst _ _ _ addr mask branch =>
    letI := inst
    exact cursor_jump path frames branch suffix ip addr regs mask ext flags m ready kernel i
  | .jcc _ _ _ args tk fl tm fm branch =>
    exact cursor_conditional path frames branch args suffix ip tk fl regs tm fm ext flags m ready kernel i
  | @BlockProof.br .. | .call .. => exact False.elim (nz rfl)
  | .cut | .out .. | .fresh .. => exact False.elim (Bool.noConfusion accepted)
  | .ofInside sub _ =>
    match sub with
    | .exec .. | .ret .. | .out .. | .fresh .. => exact False.elim (Bool.noConfusion accepted)

theorem CursorLive.owned {a r k} (live : CursorLive a r k) (i : StepInputs) :
    ∃ t u, LiveStep a r t k u i := by
  cases live with
  | regular m ready kernel c =>
    exact dispatch c.path c.frames c.proof c.suffix c.head c.nonempty rfl c.registers c.extendsStore
      c.flags c.outputs m ready kernel i
  | repeating m c => exact c.advance m i

end ProvableZdr.Gate.CryptoBridge.AesGcm
