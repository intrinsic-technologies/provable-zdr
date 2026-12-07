import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage
import ProvableZdr.Gate.Proof.Machine.KernelFrame.FileState
import ProvableZdr.Gate.Proof.Machine.Pid1Init
import ProvableZdr.Gate.Proof.Machine.ScheduleRows
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Proof.CrossTaskWalk

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Saving and restoring contexts, default signal delivery and fatal group exit. -/
structure Schedule (k u : KernelData) : Prop where
  switches : SwitchEnd k u
  stored : Stored k u
  rows : ScheduleRows.Kept k u
  init : InitSame k u
  tasks : ChildKept k u
  files : Files.CopyFrame k u
  pages : PageStep k u

theorem schedule {s u tid es} (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es) :
    Schedule s.external u.external := by
  obtain ⟨_, facts⟩ := mi.procs
  have old := InitSame.SwitchReady.of_fields mi.pid1.pid1Quiet mi.pid1.pid1Process mi.defaultActions facts.leaders
  exact ⟨switch_end step, schedule_storage old.ready mi.childCalls.rseq step, ScheduleRows.schedule old.ready step, InitSame.schedule old step, ChildKept.schedule old.ready step,
    Files.schedule_default_frame old.ready step, PageStep.schedule old.ready step⟩

theorem Schedule.file7 {k u} (h : Schedule k u) (old : Files.File7 k) : Files.File7 u :=
  h.stored.file7 h.rows old

theorem Schedule.gateByte {s u : KernelState} (frame : Schedule s.external u.external) (addr : Nat) :
    Control.gateByte u addr = Control.gateByte s addr :=
  frame.stored.gateByte frame.rows frame.tasks addr

theorem schedule_gateByte {s u tid es} (mi : MachineInv s) (step : Engine.step P s (.schedule tid) = .next u es)
    (addr : Nat) : Control.gateByte u addr = Control.gateByte s addr :=
  (schedule mi step).gateByte addr

end ProvableZdr.Gate.Proof.KernelFrame
