import ProvableZdr.Gate.Proof.Machine.Quiet.WaitFootprint
import ProvableZdr.Gate.Proof.Machine.Quiet.StreamWait
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveExit
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LivePipe2

namespace ProvableZdr.Gate.Proof.Extra.OpenPipe
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet Quiet.Retry Sub.HandlerWalks.Live

theorem streamFrame {k u} (edits : Streams.Edit k u) : PipeFrame k u := by
  induction edits with
  | fields _ frame => exact frame
  | stores h => exact PipeFrame.of_stores h
  | @fatal c _ pid status _ ran =>
    exact pf_of_edit (ExitEffects.fatal c.kernel pid status (ctx := c) (.tables rfl) ran)
  | trans _ _ a b => exact a.trans b

private theorem waitFrame {k u} (edits : WaitEdit k u) : PipeFrame k u := by
  have eq := edits.descriptions
  exact PipeFrame.same (congrArg Prod.fst eq)
    (congrArg (fun r => OpenFileTable.openFiles r.2.1) eq)

private theorem frames (tid t e w) (gate : GateWait w) : WaitFrames PipeFrame tid t e w := by
  cases w <;> first
    | exact (pauseFrames ..).map waitFrame
    | exact (sleepFrames ..).map waitFrame
    | exact (childFrames ..).map waitFrame
    | exact (Streams.pipeReadFrames ..).map streamFrame
    | exact (Streams.pipeWriteFrames ..).map streamFrame
    | exact (Streams.pipeReadvFrames ..).map streamFrame
    | exact (Streams.pipeWritevFrames ..).map streamFrame
    | exact (gate : False).elim
    | skip
  case socket sock =>
    cases sock <;> first | exact (Streams.vsockFrames ..).map streamFrame | exact (gate : False).elim

private theorem traceFrame {k u tid t e w} (trace : Quiet.Retry.Trace k u tid t e w)
    (ops : WaitFrames PipeFrame tid t e w) : PipeFrame k u := by
  cases trace with
  | inPlace eq before ran after =>
    have h := ops.retry
    rw [eq] at h
    rw [← before, ← after]
    exact h ran
  | selected choice before ran batch recorded released =>
    have body := ops.chosen choice ran
    cases batch
    have first : PipeFrame k _ := before.symm ▸ (PipeFrame.same (u := Resume.started k tid t e))
    apply (first.trans body).trans
    apply PipeFrame.trans _ (PipeFrame.releaseOpenFilesChecked released)
    cases recorded <;> exact PipeFrame.same

/-- Stack growth, the selected wait handler, releasing retained descriptions, and the driver
sweep preserve every pipe still named by an open description. -/
theorem resume {s u : KernelState} {tid answers es} (waits : GateWaits s.external)
    (step : Engine.step P s (.resume tid answers) = .next u es) : PipeFrame s.external u.external := by
  obtain ⟨t,e,w,g,m,found,phase,grew,trace,sweep⟩ := Quiet.Retry.edge step
  have first : PipeFrame s.external g := by
    apply grew.induct_state (A := PipeFrame s.external) (.refl _)
    intro k id start count region _ prior
    exact prior.trans (PipeFrame.grow _ _ _ _ _ _)
  have last := first.trans (traceFrame trace (frames tid t e w (waits tid _ _ _ found phase)))
  have finish {a b : KernelData} (sweep : Sweep a b) : PipeFrame a b := by
    cases sweep with
    | skip => exact .refl _
    | ran eq run => exact eq ▸ PipeFrame.driver run
  exact last.trans (finish sweep)

end ProvableZdr.Gate.Proof.Extra.OpenPipe
