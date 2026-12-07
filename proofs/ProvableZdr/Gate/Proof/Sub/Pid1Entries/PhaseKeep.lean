import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseRows
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.PhaseWipe

/-! # `gate_phase`'s WEIGHTS-tail stores keep the model descriptor

`Tail.PhaseStoresKeep` from the exit-wipe walks (`PhaseWipe.lean`) and the kept-since rows
(`PhaseRows.lean`): the chunk index store at `0x403216` writes through the record pointer, `rbx`
is that pointer on the exit arm, and the AES-GCM open call keeps the buffer registers. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries

theorem phaseStoresKeep (p : Premises) : Tail.PhaseStoresKeep :=
  Wipe.phaseStoresKeep_of p Phase.store403216 Phase.rbxExit Phase.atCont_of

end ProvableZdr.Gate.Proof.Pid1Entries
