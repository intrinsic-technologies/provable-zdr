import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorTail
import ProvableZdr.Gate.CryptoBridge.AesGcm.Body.TraceProgram

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- A physical instruction cursor reached from the selected lifted invocation.
Its local store is the result of evaluating the preceding SSA operations. -/
structure BlockCursor (origin : lifted.State) (r : RamState) (k : KernelState) where
  state : lifted.State
  path : (program.sem (dialect Extracted.programImage)).Reaches origin state
  frames : ∀ f ∈ state.stack, lifted.FrameOk f
  n : Nat
  tail : Block Op Label signature Reg.count n
  values : Values Value n
  store : Ram
  suffix : BlockSuffix Extracted.programImage (program.blocks state.location.label)
    state.location.arguments state.location.store tail values store
  extendsStore : ExtendsStore store r.external
  map : RegMap
  registers : At map values r
  flags : SameFlags (mappedFlag map) r k
  phase : CursorPhase
  outputs : CursorOutputs phase values {r with external := store} k
  blockCode : CodeMap
  count : Nat
  bytes : List UInt8
  nonempty : bytes ≠ []
  proof : BlockProof Extracted.programImage lifted blockCode map phase count r.RIP bytes tail
  head : CursorHead phase tail

section
variable {origin state : lifted.State} {r : RamState} {k : KernelState} {o : Output Value Ram Reg.count}
variable (run : program.Exec (dialect Extracted.programImage) origin o)
variable (path : (program.sem (dialect Extracted.programImage)).Reaches origin state)
variable (frames : ∀ f ∈ state.stack, lifted.FrameOk f)
include run path frames

private theorem position_of_bytes {n map blockCode count pc bytes} {vs : Values Value n} {mem}
    {tail : Block Op Label signature Reg.count n}
    (suffix : BlockSuffix Extracted.programImage (program.blocks state.location.label)
      state.location.arguments state.location.store tail vs mem)
    (ext : ExtendsStore mem r.external) (regs : At map vs r) (flags : SameFlags (mappedFlag map) r k)
    (ip : r.RIP = pc) (proof : CursorRest Extracted.programImage lifted blockCode map count pc bytes tail)
    (nz : bytes ≠ []) : Nonempty (BlockCursor origin r k) := by
  obtain ⟨_, _, _, _, _, suffix', registers, outputs, checked, head⟩ :=
    proof.normalize suffix (success_block (exec_suffix path run)) regs flags trivial
  exact ⟨⟨state,path,frames,_,_,_,_,suffix',ext,_,registers,flags,_,outputs,_,_,bytes,nz,ip ▸ checked,head⟩⟩

theorem BlockCursor.atBlock
    (ip : r.RIP = address state.location.label)
    (regs : At (entryMap (live state.location.label)) state.location.arguments r)
    (flags : SameFlags (mappedFlag (entryMap (live state.location.label))) r k)
    (ext : ExtendsStore state.location.store r.external) : Nonempty (BlockCursor origin r k) := by
  obtain ⟨bytes, count, nz, proof⟩ := program_block_proof Extracted.programImage state.location.label
  exact position_of_bytes run path frames .start ext regs flags ip proof nz

/-- After a physical instruction, a block tail can contain a zero-byte lifted
jump or call. Evaluate that transfer and normalize its nonempty destination. -/
theorem BlockCursor.afterInstruction {n map blockCode count pc bytes} {vs : Values Value n} {mem}
    {tail : Block Op Label signature Reg.count n}
    (suffix : BlockSuffix Extracted.programImage (program.blocks state.location.label)
      state.location.arguments state.location.store tail vs mem)
    (ext : ExtendsStore mem r.external) (regs : At map vs r) (flags : SameFlags (mappedFlag map) r k)
    (ip : r.RIP = pc) (proof : CursorRest Extracted.programImage lifted blockCode map count pc bytes tail) :
    Nonempty (BlockCursor origin r k) := by
  by_cases nz : bytes ≠ []
  · exact position_of_bytes run path frames suffix ext regs flags ip proof nz
  · have empty := Classical.not_not.mp nz
    match proof with
    | BlockProof.ofInside _ h => exact False.elim (h empty)
    | BlockProof.jmp _ h _ _ _ => exact False.elim (h empty)
    | BlockProof.jcc _ h _ _ _ _ _ _ _ => exact False.elim (h empty)
    | BlockProof.cut => exact False.elim ((success_block (exec_suffix path run)) (suffix.eval.trans rfl))
    | @BlockProof.br _ _ _ _ _ _ _ target nonzero addr hlive =>
      letI := nonzero
      let dst : lifted.State := ⟨⟨target,vs.select (map.args n),mem⟩,state.stack⟩
      have edge : program.step (dialect Extracted.programImage) state = .next dst := by
        change ((program.blocks _).eval _ _ _).next _ _ = _
        rw [suffix.eval]
        rfl
      exact atBlock run (path.trans (.single edge)) frames (ip.trans addr.symm)
        (block_arguments regs hlive) (block_flags flags hlive) ext
    | @BlockProof.call _ _ _ _ _ _ _ ret callee cont addr contAddr mask hlive =>
      let args : Values Value (n+1) := vs.push (⟨64,ret⟩ : Value)
      let frame : lifted.StackFrame := ⟨cont,args.select #v[],rfl,some args[n]⟩
      let dst : lifted.State := ⟨⟨callee,args.select (map.args (n+1)),mem⟩,frame :: state.stack⟩
      have frameOK : lifted.FrameOk frame := by
        refine ⟨rfl,?_,fun i _ => maskLe_spec mask i⟩
        simp only [frame, args, Vector.getElem_push_eq, contAddr]
      have edge : program.step (dialect Extracted.programImage) state = .next dst := by
        change ((program.blocks _).eval _ _ _).next _ _ = _
        rw [suffix.eval]
        rfl
      apply atBlock run (path.trans (.single edge)) _ (ip.trans addr.symm)
        (block_arguments (regs.push _) hlive) (block_flags flags hlive) ext
      intro f mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact frameOK
      · exact frames f old

end
end ProvableZdr.Gate.CryptoBridge.AesGcm
