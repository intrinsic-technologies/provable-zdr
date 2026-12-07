import ProvableZdr.Llama2c.Musl.Fmt.Print.SprintfBodyCall
import ProvableZdr.Llama2c.Parts.Encode.PairSetupPath.Image
import ProvableZdr.Llama2c.Registry.Replay

/-! Replay the counted setup path on the formatting symbol table. -/

namespace ProvableZdr.Llama2c.Parts.Encode.PairSetupPath
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Fmt Musl.Fmt.Print Musl.Stdio Musl.Stdio.Formats

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

section
open Musl.Stdio.Vfprintf

/-- `Vfprintf.Arrived` on the setup symbol table. -/
def Arrived (c inner : Call) (index : Nat) (pc : Ptr) : Prop :=
  ∃ s t u n, Thread.enterFn setupImage "vfprintf" c.args c.mem s=some t ∧
    Thread.enterFn setupImage "printf_core" inner.args inner.mem (frame index pc::s)=some u ∧
    StepsLe setupImage n t u

/-- `Vfprintf.DryFacts` on the setup symbol table. -/
structure DryFacts (S : FnSpec KernelData) (ctx : Call → S.Ctx) (c : Call) : Prop where
  room : DryRoom c
  entry : ∀ inner, CoreChild c inner 0 → inner.mem=dryMem c → Arrived c inner 2 dryPC → S.pre (ctx inner) inner.args inner.mem
  abi : ∀ inner, CoreChild c inner 0 → inner.mem=dryMem c → Arrived c inner 2 dryPC → ∀ o, S.post (ctx inner) o → inner.Returns o

end

run_cmd do
  let mut m := ({} : Lean.NameMap Lean.Name).insert ``Img.image ``setupImage
  m := m.insert ``Basic.Direction.frozen ``passes
  m := m.insert ``Musl.Stdio.Vfprintf.Arrived ``Arrived
  for (a,b,fields) in [(``Musl.Stdio.Vfprintf.DryFacts,``DryFacts,[`room,`entry,`abi])] do
    m := m.insert a b
    for field in [`mk,`rec,`recOn,`casesOn] ++ fields do
      m := m.insert (a ++ field) (b ++ field)
  let fix := fun (e : Lean.Expr) => e.replace fun
    | .proj n i x => (m.get? n).map (fun b => .proj b i x)
    | _ => none
  Registry.Replay.substitute ``sprintfToEmitCopy `ProvableZdr.Llama2c.Parts.Encode.PairSetupPath.setupWithin
    `ProvableZdr.Llama2c m fix


end ProvableZdr.Llama2c.Parts.Encode.PairSetupPath
