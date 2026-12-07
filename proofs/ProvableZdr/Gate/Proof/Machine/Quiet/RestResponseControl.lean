import ProvableZdr.Gate.Proof.Machine.Quiet.RestConnectLayout
import ProvableZdr.Gate.Proof.Machine.Quiet.RestDescriptorControl
import ProvableZdr.Gate.Proof.Machine.Quiet.RestIoRetry
import ProvableZdr.Gate.Proof.Machine.Quiet.RestIoctlLayout
import ProvableZdr.Gate.Proof.Machine.Quiet.RestKillControl
import ProvableZdr.Gate.Proof.Machine.Quiet.RestMmapLayout
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOpenStorage
import ProvableZdr.Gate.Proof.Machine.Quiet.RestOutputLayout
import ProvableZdr.Gate.Proof.Machine.Quiet.RestPauseControl
import ProvableZdr.Gate.Proof.Machine.Quiet.RestSleepLayout
import ProvableZdr.Gate.Proof.Machine.Quiet.RestWaitLayout

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser Sub.EmitCuts

/-- The saved PID-1 entry selects a measured handler. Its reply or retry keeps
the loaded image, and its saved return point determines processor control. -/
theorem machine_response {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (kpc : CurrentKernelPc s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  by_cases pause : c.nr = 34
  · exact machine_pause inv src step call pid pause
  obtain ⟨t,en,lookup,phase,num⟩ := BootReturn.call_entry call pid
  have measured : Coverage.MeasuredEntry en := by
    rcases phase with pending | ⟨_,blocked⟩
    · exact src.machine.pid1Ctx.pending lookup pending
    · exact src.machine.pid1Ctx.blocked lookup blocked
  obtain ⟨_,_,regs,_⟩ := measured
  have classify : ∀ n ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat),
      n ≠ 34 → n ∈ [0,1] ∨ n = 2 ∨ n ∈ [3,41,57] ∨ n = 9 ∨ n = 16 ∨
        n = 42 ∨ n = 61 ∨ n = 62 ∨ n ∈ [228,293,318] ∨ n = 230 := by decide
  have layout : ReturnLayout h ⟨s,d,u,es⟩ := by
    rcases classify c.nr (num ▸ regs.allowed) pause with io | opn | desc | mmap | ioctl |
      conn | wait | kill | output | sleep
    · exact io_layout inv src target step call pid io
    · exact open_layout inv src target step call pid opn
    · exact descriptor_layout inv src target step call pid desc
    · exact mmap_layout inv src target step call pid mmap
    · exact ioctl_layout inv src target step call pid ioctl
    · exact connect_layout inv src target step call pid conn
    · exact wait_layout inv src target step call pid wait
    · exact kill_layout inv src target step call pid kill
    · exact output_layout inv src target step call pid output
    · exact sleep_layout inv src target step call pid sleep
  exact machine_return_layout inv src target kpc step call pid pause layout.image layout.anonymous

end ProvableZdr.Gate.Proof.QuietRest
