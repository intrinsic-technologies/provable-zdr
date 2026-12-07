import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNoHeapObserve

namespace ProvableZdr.Llama2c.Parts.Encode.EncodeCode

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Img Parts.Chat Parts.Chat.NativeEncode
open Mallocng.ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

-- The generator emits NOP effects as lambdas. Discharge them before the
-- general write checker looks up a component lemma by constant name.
open Lean Elab Tactic in
scoped elab_rules : tactic
  | `(tactic| check_file_write) => do
    let op := (← getMainTarget).getAppArgs.back!
    unless op.isAppOf ``X86Proofs.Lift.OpOn.exec do throwUnsupportedSyntax
    let args := op.getAppArgs
    unless args[args.size - 2]!.isLambda do throwUnsupportedSyntax
    evalTactic (← `(tactic| exact OpKeeps.noMemory (fun _ => rfl)))

/-- Check the dispatch exclusions on the same offsets used by the decoder.
    The leading zero covers the default returned by an out-of-range table lookup. -/
noncomputable def ordinaryOffsets (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 off)

/-- Evidence for the static block table and for the physical instruction table of
    one linked symbol. The two tables are indexed differently. -/
structure Row (e : Entry KernelData) : Prop where
  writes : ∀ b body, e.func.blocks b = some body → BodyKeeps body
  timers : ∀ b body, e.func.blocks b = some body → ExpiryLocal Img.code body
  decodes : Llama2c.ReadCheckpoint.CheckpointNoHeapObserve.Checked e
  ordinary : ordinaryOffsets e = true

/-- Recover the instruction offset from the representation relation for the
    currently running thread, then check the actual fetch in its address space. -/
theorem Row.observe {e : Entry KernelData} {l : Launch} {x} {u : Thread KernelData}
    (row : Row e) (linked : image.entry u.fn = some e)
    (agree : Agrees instrs.lifting x) (run : Running x l.tid u) :
    MallocReach.ordinaryPC x.machine.RIP = true ∧ ChatDecode l x := by
  obtain ⟨actual, found, rip⟩ := (running_relation agree run).boundary.rip
  cases Option.some.inj (found.symm.trans linked)
  let index := e.fn.code.firsts.get u.label + u.index
  have offset := List.mem_cons.mpr (Linux.Decode.get_mem_vals e.fn.code.offsets index)
  constructor
  · rw [rip]
    exact List.all_eq_true.mp row.ordinary _ offset
  · intro _ i _ _ _
    exact Llama2c.ReadCheckpoint.CheckpointNoHeapObserve.runObserved agree run linked row.decodes i

/-- Instantiate both fields of the native encode code contract from linked
    symbols. The row covers every block in its function. -/
theorem codeOfRows {names : List String}
    (rows : ∀ fn ∈ names, ∃ e, image.entry fn = some e ∧ Row e) : Code names := by
  constructor
  · intro fn e b body mem found _ block
    obtain ⟨actual, linked, row⟩ := rows fn mem
    cases Option.some.inj (linked.symm.trans found)
    exact ⟨row.writes b body block, row.timers b body block⟩
  · intro l x u mem _ agree run
    obtain ⟨e, found, row⟩ := rows u.fn mem
    exact row.observe found agree run

end ProvableZdr.Llama2c.Parts.Encode.EncodeCode
