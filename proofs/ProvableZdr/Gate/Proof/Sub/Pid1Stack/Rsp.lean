import ProvableZdr.Gate.Proof.Sub.Pid1Stack.PanicRsp
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Table

/-! # The combined PID-1 frames field

`Pid1Frames h s` is the record field `InvariantExtra.pid1Frames`. It has five
parts.
* `Pid1ParkedFacts`: PID 1's parked-context facts (`Parked.lean`).
* `Pid1RspBounds`: `RSP` lies inside the generated interval of the RIP (`RspBounds.lean`).
* `Pid1Chain`: the top-slot chain (`Chain.lean`). The top slot is `RSP + d` for the RIP's
  offsets, consecutive frames are linked by their CALL's offsets, and the stack is empty at
  `_start` and in `gate_stop` after its retire, which includes the panic path.
* `Pid1PanicRsp`: in the Rust panic helpers `RSP` lies in one interval per stack
  (`PanicRsp.lean`), not just in the one interval of `RspTable`.
* `Pid1Table`: the PID-1 provenance table holds at every position of PID 1 whose RIP has a row
  (`TableDef.lean`, `Table.lean`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census

namespace Sub.Pid1Stack

/-- The combined PID-1 frames field: parked-context facts, stack-pointer bounds, the top-slot
chain, the panic-helper stack pointer and the provenance table. -/
def Pid1Frames (h : List Edge) (s : KernelState) : Prop :=
  Pid1ParkedFacts s ∧ Pid1RspBounds h s ∧ Pid1Chain h s ∧ Pid1PanicRsp h s ∧ Pid1Table h s

theorem Pid1Frames.boot {b s} (ok : BootOk installed gateElf b) (loaded : sBoot installed gateElf b = some s) :
    Pid1Frames [] s :=
  ⟨Pid1ParkedFacts.boot loaded, Pid1RspBounds.boot loaded, Pid1Chain.boot loaded,
    Pid1PanicRsp.boot loaded, Pid1Table.boot ok loaded⟩

/-- The combined field across every accepted edge. In `InvariantExtra.step`:
`Pid1Frames.step inv src.machine src.prefixMachine (src.extra.prefixData src.machine) src.extra.noKvmDevice
src.extra.stack.toSS src.extra.liveFrames src.extra.pid1Frames (Pid1Prov.readReturnFrame_of_source inv src)
(Pid1Prov.killReturnBase_of_source inv src) (Pid1Prov.cleanupReturnFrame_of_source inv src)
(Pid1Prov.memsetReturnFrame_of_source inv src) (Pid1Prov.encoderReturnBase_of_source inv src)
(Pid1Prov.childWrapperExclusion_of_source inv src) (Pid1Prov.pointerTransfer_of_source inv src)
(fun split => (src.past split).1.2.pid1Frames) step`. -/
theorem Pid1Frames.step {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (pk : PrefixData s.external) (noKvm : NoKvmDevice s.external)
    (ss : StackAndSwitch h s) (live : LiveFrames h s) (old : Pid1Frames h s)
    (readFrame : Census.Prov.ReadReturnFrame h s) (killBase : Census.Prov.KillReturnBase h s)
    (cleanupFrame : Census.Prov.CleanupReturnFrame h s)
    (memsetFrame : Census.Prov.MemsetReturnFrame h s) (encoderBase : Census.Prov.EncoderReturnBase h s)
    (child : Census.Prov.ChildWrapperExclusion s)
    (pointers : Census.Prov.PointerTransferFor Census.Prov.gateTable Pid1Prov.pointerTransferPair h s)
    (arch : ∀ {pre x tail}, h = pre ++ x :: tail → Pid1Frames pre x.before)
    (step : Engine.step P s d = .next u es) :
    Pid1Frames (h ++ [⟨s, d, u, es⟩]) u :=
  ⟨pid1Parked_step inv mi old.1 step,
   pid1RspBounds_step inv mi ss live old.2.1 (fun split => (arch split).2.1) step,
   pid1Chain_step inv mi ss live old.2.2.1 old.2.1 step,
   pid1PanicRsp_step inv mi ss live old.2.2.2.1 old.2.1 (fun split => (arch split).2.1)
     (fun split => (arch split).2.2.2.1) step,
   Pid1Table.step inv mi machines pk noKvm ss live old.2.2.2.2 readFrame killBase cleanupFrame memsetFrame encoderBase child pointers
     (fun split => (arch split).2.1) (fun split => (arch split).2.2.2.2) step⟩

end Sub.Pid1Stack
end ProvableZdr.Gate.Proof
