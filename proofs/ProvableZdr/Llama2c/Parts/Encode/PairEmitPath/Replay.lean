import ProvableZdr.Llama2c.Musl.Fmt.Print.StringEmitCall
import ProvableZdr.Llama2c.Parts.Encode.PairEmitPath.PathTools
import ProvableZdr.Llama2c.Registry.Replay

/-! Replay the counted formatter on the emitting symbol table. These four records
carry image-specific execution or expiry evidence in the original formatter proof. -/

namespace ProvableZdr.Llama2c.Parts.Encode.PairEmitPath
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Fmt Musl.Fmt.Print Musl.Stdio Musl.Stdio.Formats

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

structure LocalStart (t : Thread KernelData) : Prop where
  empty : t.stack=[]
  expiry : ExpiryLocalImage emitImage → ExpiryLocal emitImage.code t.cursor.body

/-- A checked piece of local code from the current core block to a real
child entry. Outer caller frames can be installed after the local proof. -/
structure ReachesChild (t : Thread KernelData) (d : Call) (action : WriteAction)
    (frame : Frame KernelData) (cost : Nat) : Prop where
  start : LocalStart t
  path : ∀ stack : List (Frame KernelData), ∃ u,
    Thread.enterFn emitImage action.name d.args d.mem (frame::stack)=some u ∧
    StepsLe emitImage cost (t.withStack stack) u

/-- All input and postcondition obligations at the reached child. Its
contract can issue syscalls and may terminate at a certified store fault. -/
structure WriteVisit (s : FileSink) (writer : CallsSpec true) (limit cost : Nat) (f : BitVec 64)
    (bs : Bytes) (t : Thread KernelData) (action : WriteAction) (d : Call)
    (context : (action.spec s writer).Ctx) (frame : Frame KernelData) : Prop where
  reached : ReachesChild t d action frame cost
  args : action.bytes f bs d
  quiet : SuccessfulBytes s f [] t.cursor.store d.mem
  admitted : (action.spec s writer).pre context d.args d.mem
  size : (action.spec s writer).size context≤limit

structure LocalEnd (s : FileSink) (f : BitVec 64) (finish : Output → Prop)
    (bs : List Bytes) (t : Thread KernelData) (cost : Nat) : Prop where
  start : LocalStart t
  execution : ∃ o, ExecWithin emitImage cost t o ∧ finish o ∧ SuccessfulBytes s f bs.flatten t.cursor.store o.store ∧
    (bs=[] ∨ ¬clearFile f o.store) ∧ (NoArmedTimer o.store → NoArmedTimer t.cursor.store)

private theorem passes : Basic.Direction.ImagePasses emitImage := by
  intro f F b body found block
  obtain ⟨e,he,rfl⟩ := Image.func_eq_some found
  change (if f ∈ emitNames then Img.image.entry f else none) = some e at he
  split at he
  · exact Basic.Direction.frozen _ _ _ _ (Image.func_of_entry he) block
  · contradiction

run_cmd do
  let mut m := ({} : Lean.NameMap Lean.Name).insert ``Img.image ``emitImage
  m := m.insert ``Basic.Direction.frozen ``passes
  for (a,b,fields) in [
    (``Musl.Fmt.Print.LocalStart,``LocalStart,[`empty,`expiry]),
    (``Musl.Fmt.Print.LocalEnd,``LocalEnd,[`start,`execution]),
    (``Musl.Fmt.Print.ReachesChild,``ReachesChild,[`start,`path]),
    (``Musl.Fmt.Print.WriteVisit,``WriteVisit,[`reached,`args,`quiet,`admitted,`size])] do
    m := m.insert a b
    for field in [`mk,`rec,`recOn,`casesOn] ++ fields do
      m := m.insert (a ++ field) (b ++ field)
  let fix := fun (e : Lean.Expr) => e.replace fun
    | .proj n i x => (m.get? n).map (fun b => .proj b i x)
    | _ => none
  Registry.Replay.substitute ``snEmitWithin `ProvableZdr.Llama2c.Parts.Encode.PairEmitPath.emitWithin
    `ProvableZdr.Llama2c m fix

end ProvableZdr.Llama2c.Parts.Encode.PairEmitPath
