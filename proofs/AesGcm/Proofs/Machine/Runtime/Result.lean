import AesGcm.Proofs.Machine.Runtime.Contracts

namespace AesGcm.Proofs.Machine.Runtime

open Prelude X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift AesGcm.CFG.Refine _root_.X86Proofs

def CallResultContract (P : Lifted) (code : CodeMap) (label : P.Label) (frame : FrameInfo)
    (footprint : Activation → List MemoryRegion)
    (pre : Activation → Ram → Prop) (post : Activation → Output Value Ram Reg.count → Prop) : Prop :=
  ∀ (fr : Activation) (loc : P.Location), loc.label = label →
    loc.store = fr.original →
    Atom.All code loc.arguments loc.store (frame.entryAtoms fr) →
    GPRsTyped loc.arguments →
    pre fr loc.store →
    ∃ output : Output Value Ram Reg.count,
      P.program.Exec (dialect code) ⟨loc, []⟩ output ∧
      output.tag = some ⟨64, fr.ret⟩ ∧
      Atom.All code output.values output.store (frame.doneAtoms fr) ∧
      GPRsTyped output.values ∧
      RamWriteFrame fr.original output.store (fr.region :: footprint fr) ∧
      post fr output

end AesGcm.Proofs.Machine.Runtime
