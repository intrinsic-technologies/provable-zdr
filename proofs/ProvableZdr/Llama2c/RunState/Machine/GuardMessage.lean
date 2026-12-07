import ProvableZdr.Llama2c.RunState.Machine.FieldStart
import ProvableZdr.Llama2c.RunState.Machine.MessageAccess

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Main Llama2c.Main.Cleanup

/-- The failed guard has already taken the public fwrite call. The native
    constructor history identifies the arguments and the physical history
    identifies the store and exact decision prefix, including timer expiries. -/
def MessageSuffix (l : Launch) (cost : Nat) : Prop :=
  ∀ {row H session v m J g w args t now} {x : LinuxUserProofs.VM.State image},
    CutState l .state row H →
    Entry (callerAt l (atPrefix l row) H session) →
    Constructor.At (callerAt l (atPrefix l row) H session) 17 v m J g →
    Constructor.Reached (callerAt l (atPrefix l row) H session) 17 v m J g →
    g.map Grant.field=Field.all → ¬ Checked (pointers g) →
    word w 4=word v 4 → w[22]=v[22] → savedControls w=savedControls v →
    Diagnostic.Message w (Guard.finalStore v m) args → word args 1=Musl.Stdio.stderr →
    Thread.enterFn image "fwrite" args (Diagnostic.pushed w (Guard.finalStore v m) 0x4017af)
      (Diagnostic.frames 23 0x4017af (LegPlans.Site.transformer.frames []))=some t →
    row <+: now → BlockPrefix l now now x → Agrees instrs.lifting x → OnlyTask x.machine l.tid →
    ∀ actual, TimersExpired t.cursor.store actual → Running x l.tid (t.withStore actual) →
      RowSuffix l .state (atPrefix l row) cost now x

end ProvableZdr.Llama2c.RunState.Machine
