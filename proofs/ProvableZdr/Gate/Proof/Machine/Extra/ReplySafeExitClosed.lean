import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitPacket

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs Procs.ExitGroupCall

/-- A non-engine exit_group can stop only on an inadmissible oracle packet.
Its handler never returns through the driver release sweep. -/
theorem exitGroupStopped : Stopped 231 := by
  intro h s w tid answers why inv src call pending turn number failed
  obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := src.machine.pid1Ctx.pending row phase
    have mem := regs.1.allowed
    rw [number] at mem
    exact absurd mem (by decide)
  obtain ⟨child,facts⟩ := src.machine.procs
  let raw := Engine.syscallArguments call.entry.context
  let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  let first := {ctx with failedGrowths := some []}
  let op := Exit.group (raw.arg1.setWidth 32)
  have active : Active child first.kernel := Active.of_machine src.machine facts
  have stop := src.extra.stop
  have tables : ReleaseTables first.kernel := ⟨stop.files,stop.ownership.1,stop.ownership.2,
    src.machine.sockets,src.machine.pid1.noKvm⟩
  have refused {err} (bad : op.run first = .error err) : err = .input .missing ∨ err = .input .invalid :=
    ExitGroup.packetRefused active tables off sel row phase (stop.exitWork _ _ row).1
      (fun _ _ distinct found => separate_spaces inv src.machine distinct found row) bad
  have noGrowth {err} (ran : op.run first = .error err) (id start n left) :
      err ≠ .input (.grewStack id start n left) := by
    rcases refused ran with rfl | rfl <;> intro e <;> cases e
  have which : catalog.lookup 231 = some (fun args => growingStacks (Syscalls.ExitGroup.execute (args.arg1.setWidth 32))) := rfl
  apply catalogStopped which _ _ failed
  · intro err bad
    change (growingStacks op).run ctx = .error err at bad
    cases ran : op.run first with
    | error stop =>
      rw [VM.growingStacks_run_error _ _ _ ran (noGrowth ran)] at bad
      cases bad
      rcases refused ran with rfl | rfl <;> exact .input _
    | ok pair =>
      obtain ⟨out,last⟩ := pair
      rw [VM.growingStacks_run_ok _ _ _ _ ran] at bad
      cases bad
  · intro v last accepted
    change (growingStacks op).run ctx = .ok (.returns v,last) at accepted
    cases ran : op.run first with
    | error stop =>
      rw [VM.growingStacks_run_error _ _ _ ran (noGrowth ran)] at accepted
      cases accepted
    | ok pair =>
      obtain ⟨out,mid⟩ := pair
      have exits := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitGroup
        ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup.groupExiting) active sel row phase off ran
      rw [VM.growingStacks_run_ok _ _ _ _ ran,exits.1] at accepted
      cases accepted

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
