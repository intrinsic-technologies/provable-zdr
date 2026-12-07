import ProvableZdr.Gate.Proof.Machine.Cut.RestTransfer
import ProvableZdr.Gate.Contracts.Receive.LoadOutcome

/-! # Source facts at the cut predecessors

`arrive` (`RestTransfer.lean`) needs `CutSource` at ten of the thirteen measured predecessors of
a cut PC. Each part is stated here as a closed proposition over every selected state at the
predecessor so it can be supplied independently. `CutSources` collects them; `cutSource_of` gives
`CutSource` from it. -/

namespace ProvableZdr.Gate.Proof.Cut
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Track boot (the initial record; `cut-arrival-split.md`'s open boot obligation): at the ACTIVE
store `0x400b56` before the first readFrame, the session tag byte `0x5510e0` is 0, the monitor is in
`.attest`, and no session byte has been emitted. `Boot.readFrame_of_boot_prefix` gives this from a
`Boot.InitialRecordEdge` witness for every earlier edge. -/
def InitialRecordAt : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
    s.RIP.toNat = 0x400b56 → Boot.InitialRecordFacts h s

/-- The reply frame and the monitor phase: before each frame write the monitor is sending a
frame whose encoding is in the record at `0x5510e1`, with its length in the register that becomes
the write's RDX: R15 at `0x400d88` (DOC, `mov rdx, r15`), RDX at `0x400e5f` (READY), `0x400f76`
(REPLY), `0x401074` and `0x401163` (FAIL), each `mov rsi, 0x5510e1`. -/
def FrameWriteSource : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
    (s.RIP.toNat = 0x400d88 → SendingAt h s (s.regValue .r15)) ∧
    (s.RIP.toNat ∈ [0x400e5f, 0x400f76, 0x401074, 0x401163] → SendingAt h s (s.regValue .rdx))

/-- The REQ walk past `record_phase`'s call at `0x400e9d`: at `0x400ec8`,
before the launch call `0x400eca`, the serving facts: the received inputs carry the keys, which
sit at `0x451060`, the cursor is ready, and its counter is at `0x5510d0`. -/
def LaunchServing : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
    s.RIP.toNat = 0x400ec8 → ServingAt h s w

/-- The serving facts at `0x403aec`, before the reply seal call `0x403af3`. -/
def SealServing : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
    s.RIP.toNat = 0x403aec → ServingAt h s w

/-- The serving facts at `0x40659c`, before the reply AES call `0x40659f`, carried from the reply
seal call `0x403af3` through `gcm_seal`'s prologue: proved, `AesPath.aesServing` (`AesServing.lean`). -/
def AesServing : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s → Control.selected s →
    s.RIP.toNat = 0x40659c → ServingAt h s w

/-- The source facts the leaf `cuts_rest_pause` holds. The creating phase at the `open_once` call `0x400fdc`
is `Receive.LoadOutcome` (LOAD's outcome); once `Receive.LoadCrypto`
has a supplier it is `Receive.load_outcome Pid1Entries.loadEntry_holds crypto`. -/
def CutSources : Prop :=
  InitialRecordAt ∧ Receive.LoadOutcome ∧ FrameWriteSource ∧ LaunchServing ∧ SealServing

/-- The creating phase at `0x400fdc` from LOAD's outcome. -/
theorem creating_of_loadOutcome (load : Receive.LoadOutcome) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x400fdc) : CreatingAt h := by
  obtain ⟨kw, keys, phase, _⟩ := load inv sel (rip_of_toNat pc)
  exact ⟨kw, keys, phase⟩

theorem cutSource_of (src : CutSources) (aes : AesServing) {h s w} (inv : Invariant installed h s w) (mi : MachineInv s)
    (sel : Control.selected s) : CutSource h s w := by
  obtain ⟨initialP, loadP, framesP, launchP, sealP⟩ := src
  refine ⟨fun pc => initialP inv mi sel pc, fun pc => ?_, fun pc => (framesP inv mi sel).1 pc,
    fun pc => (framesP inv mi sel).2 pc, fun pc => creating_of_loadOutcome loadP inv sel pc⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with pc | pc | pc
  · exact launchP inv mi sel pc
  · exact sealP inv mi sel pc
  · exact aes inv mi sel pc

end ProvableZdr.Gate.Proof.Cut
