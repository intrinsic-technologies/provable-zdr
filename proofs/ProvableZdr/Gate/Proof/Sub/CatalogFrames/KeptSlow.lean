import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Kept
import ProvableZdr.Gate.Proof.Machine.ChildTransfers

/-! # Row 230 (`clock_nanosleep`) keeps every table

Footprint `.kept`, as in `KeptProc`. A copy from user memory changes no kernel field
(`Walk.Reads.readBytes`), so it is one step of any walk (`from_reads`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

/-- A computation that changes no kernel field is a step of every walk. -/
theorem from_reads {R : KernelData → KernelData → Prop} [Pre R] {k : KernelData} {α : Type}
    {op : SysM α} (r : ProvableZdr.Gate.Proof.Walk.Reads op) : From R k op := by
  intro ctx last v prior ran
  rw [r ran]
  exact prior

macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact from_reads (ProvableZdr.Gate.Proof.Walk.Reads.readBytes _ _))

set_option maxHeartbeats 8000000 in
theorem kept_nanosleep a : Walk.Act (Kept .kept) (Time.Nanosleep.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

theorem frame_230 : HandlerFrame 230 (fun raw =>
    growingStacks (Time.Nanosleep.execute (Time.Nanosleep.Arguments.decode raw))) :=
  handlerFrame_of_kept fun _ => kept_growing (kept_nanosleep _)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
