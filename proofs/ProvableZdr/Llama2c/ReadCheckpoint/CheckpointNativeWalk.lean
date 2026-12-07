import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNativePosition

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Mallocng.ScratchDepth.Interior Img
open CheckpointLibraryPC (certificate)

variable {α : Type} {l : Launch} {obs : KernelState → Decision → List α}
  {Q : List α → Thread KernelData → Prop} {outer : List (Frame KernelData)}

theorem locations {entry start t n acc} (locality : LocalCursors)
    (F : CallerFrame l instrs (Here carry l .weights)) (held : F.holds start)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (loc : certificate.Location l.tid outer start)
    (game : Suffix l.tid obs Q n acc t) (end_ : ∀ {a t}, Q a t → ∃ o, ReturnThread image outer o t)
    {now x} (inside : AllocatorInterior l instrs entry start outer now x) :
    F.holds x ∧ Cursor l.tid obs Q x ∧ certificate.Location l.tid outer x :=
  locationsBefore locality F held ag run only outsideWeights loc game end_ inside

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
