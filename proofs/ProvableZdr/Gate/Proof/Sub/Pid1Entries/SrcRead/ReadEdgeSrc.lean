import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.MainStack
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineFrameSrc
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineSrc

/-! # One PID-1 read at the read site, from the source facts

`readEdgeAt_of_src` is `readEdgeAt_of` (`ReadEdgeCore.lean`) with every input taken at the edge's
source from its `SourceFacts`, so it stays outside `Machine.HistoryInduction` and
`Machine.PendingFork`:

* `classified`: `readCallClassified_src` (`ReadMachineHistorySrc.lean`);
* `nsm`: `ReadParts.readSite_nsm_src`; `control`: `ReadParts.readSuccessor_control_src`;
* `bss`: `ReadParts.readBssFrame_src`; `buffer`: `ReadParts.readSite_buffer_bss_on`;
* `rsp`: `rspOn_src`, from `main_rsp_src` at each prefix
  (`Sub.Pid1FdSources.src_at`). -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup

/-- PID 1's stack pointer at every issuing header read on a prefix of `h`: `main_rsp_src` at that
prefix (the source facts there are `src_at`). -/
theorem rspOn_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ReadParts.RspOn h := by
  intro pre post issued split sel pc
  obtain ⟨_, invAt⟩ := Sub.Pid1FdSources.inv_at inv split
  rw [main_rsp_src invAt (Sub.Pid1FdSources.src_at src split) sel
    (by rw [pc]; exact ⟨by decide, by decide, by decide⟩)]
  rfl

/-- `ReadEdgeAt` at one source, from its `SourceFacts` (the shape of
`Pid1Entries.ReadEdgeSrc`). -/
theorem readEdgeAt_of_src {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) : ReadEdgeAt h s d u es := by
  have rsp : ReadParts.RspOn h := rspOn_src inv src
  refine @readEdgeAt_of h s w d u es inv src.machine step ?_ ?_ ?_ ?_ ?_ ?_
  · intro c site call pid nr
    exact readCallClassified_src inv src site step call pid nr
  · intro c site call pid nr
    exact ReadParts.readSite_nsm_src rsp inv src site step call pid nr
  · intro c site call pid nr
    exact ReadParts.readSuccessor_control_src inv src site step call pid nr
  · intro c site call pid nr
    exact ReadParts.readBssFrame_src rsp inv src site step call pid nr
  · intro c site call pid nr
    exact ReadParts.readSite_buffer_bss_on rsp inv site call pid nr
  · intro pre post issued split sel pc
    exact rsp split sel pc

end ProvableZdr.Gate.Proof.Pid1Entries
