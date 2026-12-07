import ProvableZdr.Gate.CryptoBridge.AesGcm.CursorLive
import ProvableZdr.Gate.CryptoBridge.AesGcm.BranchStep

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.Proofs.Machine.LIR
open _root_.AesGcm.Spec.Program LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Proof Spec.Gate
attribute [local instance] bodyBindings

private theorem branch_cursor {a : CursorInput} {r t k u i} {map : RegMap} {p : BitVec 64}
    (m : CursorMachine a r k) (next : BranchSuccessor a.inside a.watch (mappedFlag map) r t k u i pid1 p)
    {s : lifted.State} (path : (program.sem (dialect Extracted.programImage)).Reaches a.origin s)
    (frames : ∀ f ∈ s.stack, lifted.FrameOk f) {label : Label} {n} [NeZero n] {vs : Values Value n} {mem}
    (jump : program.runBlock (dialect Extracted.programImage) s.location = .jump ⟨label,vs.select (map.args n),mem⟩)
    (ip : t.RIP = address label) (regs : At map vs r) (mask : maskLe (live label) map.mask = true)
    (ext : ExtendsStore mem r.external) :
    BodyTable.CursorStep AesGcmBody.table pid1 a.boundary a.inside a.watch (CursorLive a) r t k u i := by
  let dst : lifted.State := ⟨⟨label,vs.select (map.args n),mem⟩,s.stack⟩
  have edge : program.step (dialect Extracted.programImage) s = .next dst := by
    unfold Program.step
    rw [jump]
    rfl
  have regs' : At map vs t := by
    intro i j hit
    obtain ⟨bound,eq⟩ := regs i j hit
    exact ⟨bound,eq.trans (next.registers _).symm⟩
  obtain ⟨c⟩ := BlockCursor.atBlock a.run (path.trans (.single edge)) frames ip (block_arguments regs' mask)
    (block_flags next.flags mask) (next.memory ▸ ext)
  obtain ⟨row,found,held⟩ := next.kernelEffect
  exact ⟨next.bare,next.ordinary,next.cpu,fun _ _ => next.kernelReady,⟨row,found,.inl held⟩,next.frame,
    fun _ => .regular ⟨next.cpu,fun x b h => next.memory ▸ m.loaded x b h,m.context.owned next.frame.tables⟩ next.ramReady next.kernelReady c⟩

theorem cursor_jump {a : CursorInput} {state : lifted.State} {r : RamState} {k : KernelState}
    (path : (program.sem (dialect Extracted.programImage)).Reaches a.origin state)
    (frames : ∀ f ∈ state.stack, lifted.FrameOk f) {map n} [NeZero n] {vs : Values Value n} {mem}
    {label pc ib len off} (jump : CheckedBranch pc ib .jump len off)
    (suffix : BlockSuffix Extracted.programImage (program.blocks state.location.label) state.location.arguments
      state.location.store (.terminate (.br ⟨label,map.args n⟩)) vs mem)
    (ip : r.RIP = pc) (target : address label = branchTarget pc len off)
    (regs : At map vs r) (mask : maskLe (live label) map.mask = true) (ext : ExtendsStore mem r.external)
    (flags : SameFlags (mappedFlag map) r k) (m : CursorMachine a r k)
    (ready : ReadyToStep r) (kernel : ReadyToStepAt 0 false k) (i : StepInputs) :
    ∃ t u, BodyTable.CursorStep AesGcmBody.table pid1 a.boundary a.inside a.watch (CursorLive a) r t k u i := by
  obtain ⟨ref,sel⟩ := m.context.user
  obtain ⟨t,u,next⟩ := branch_step jump.linked jump.target ip m.cpu (fun _ h => False.elim (List.not_mem_nil h))
    flags ref sel ready kernel m.loaded (a.watches jump.site) m.context.executable a.inside i
  exact ⟨t,u,branch_cursor m next path frames (suffix.eval.trans rfl) (next.rip.trans target.symm) regs mask ext⟩

theorem cursor_conditional {a : CursorInput} {state : lifted.State} {r : RamState} {k : KernelState}
    (path : (program.sem (dialect Extracted.programImage)).Reaches a.origin state)
    (frames : ∀ f ∈ state.stack, lifted.FrameOk f) {map n} {vs : Values Value n} {mem}
    {taken fall pc ib len cc off} (jump : CheckedBranch pc ib (.conditional cc) len off)
    {ix : Vector (Fin n) (condReads cc).length} (reads : operandsOk map (condReads cc) ix = true)
    (suffix : BlockSuffix Extracted.programImage (program.blocks state.location.label) state.location.arguments state.location.store
      (.letOp (.pure (condOp cc)) ix (.terminate (.condBr (Fin.last n) ⟨taken,map.args (n+1)⟩ ⟨fall,map.args (n+1)⟩))) vs mem)
    (ip : r.RIP = pc) (takenPC : address taken = branchTarget pc len off) (fallPC : address fall = pc + BitVec.ofNat 64 len)
    (regs : At map vs r) (tm : maskLe (live taken) map.mask = true) (fm : maskLe (live fall) map.mask = true)
    (ext : ExtendsStore mem r.external) (flags : SameFlags (mappedFlag map) r k)
    (m : CursorMachine a r k) (ready : ReadyToStep r) (kernel : ReadyToStepAt 0 false k) (i : StepInputs) :
    ∃ t u, BodyTable.CursorStep AesGcmBody.table pid1 a.boundary a.inside a.watch (CursorLive a) r t k u i := by
  obtain ⟨ref,sel⟩ := m.context.user
  obtain ⟨t,u,next⟩ := branch_step jump.linked jump.target ip m.cpu (condition_flags reads flags)
    flags ref sel ready kernel m.loaded (a.watches jump.site) m.context.executable a.inside i
  let args : Values Value (n+1) := vs.push (condOp cc (vs.select ix))
  have evaluated :
      program.runBlock (dialect Extracted.programImage) state.location =
        if Value.truth args[Fin.last n] then .jump ⟨taken,args.select (map.args (n+1)),mem⟩
        else .jump ⟨fall,args.select (map.args (n+1)),mem⟩ := suffix.eval.trans rfl
  have test : Value.truth args[Fin.last n] = condHolds cc (StatusFlags.ofRFLAGS r.RFLAGS) := by
    rw [show args[Fin.last n] = condOp cc (vs.select ix) from Vector.getElem_push_eq]
    exact condOp_operands reads regs
  rw [test] at evaluated
  have toPC := next.rip
  simp only [DirectBranch.effect,jccEffect,branchEffect] at toPC
  by_cases yes : condHolds cc (StatusFlags.ofRFLAGS r.RFLAGS) = true
  · rw [ite_eq_left yes] at evaluated toPC
    exact ⟨_,_,branch_cursor m next path frames evaluated (toPC.trans takenPC.symm) (regs.push _) tm ext⟩
  · rw [ite_eq_right yes] at evaluated toPC
    exact ⟨_,_,branch_cursor m next path frames evaluated (toPC.trans fallPC.symm) (regs.push _) fm ext⟩

end ProvableZdr.Gate.CryptoBridge.AesGcm
