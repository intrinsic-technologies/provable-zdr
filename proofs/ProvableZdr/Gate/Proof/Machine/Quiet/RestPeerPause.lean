import ProvableZdr.Gate.Proof.Machine.Quiet.RestMachine
import ProvableZdr.Gate.Proof.Files.ResumeSource
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPauseRetry
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentProcessor

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem machine_peer_tables {h s w tid t d es k} (inv : Invariant installed h s w)
    (child : tid ≠ pid1) (present : s.external.task? tid = some t)
    (current : k.current = s.external.current) (row : k.task? pid1 = s.external.task? pid1)
    (spaces : k.spaces = s.external.spaces) (backing : k.backing = s.external.backing)
    (files : k.fileSystem = s.external.fileSystem) (peer : ∀ i, d ≠ .run i)
    (quiet : NoEmission h s d {s with external := k} es) :
    Control.MachineControl (h ++ [⟨s,d,{s with external := k},es⟩]) {s with external := k} := by
  let u : KernelState := {s with external := k}
  have parent : ParentMemory s u := by
    refine ⟨congrArg (·.get? ⟨0⟩) spaces, congrArg (Option.map Task.space) row, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s.external.backing.nextPage ≤ k.backing.nextPage
      exact backing ▸ Nat.le_refl _
    · intro sp vm a
      change sp.readByte? k.backing .read a = _
      rw [backing]
    · intro a
      simp only [u, Control.gateByte, row, KernelData.space?, spaces, backing]
    · intro a n
      simp only [u, memory, row, KernelData.space?, spaces, backing]
    · exact fun p mem => .inl (files ▸ mem)
    · exact congrArg (fun fs : FileSystem => fs.contents.get? 7) files
  have kept : Control.scrubContext u = Control.scrubContext s := by
    simp only [u, Control.scrubContext, row, current]
    rfl
  refine machine_kept parent kept (fun i eq => (peer i eq).elim) ?_ inv.endpoint.refined.machine ?_
  · apply pause_kept parent.inode quiet _ inv.endpoint.refined.machine.scrub
    rintro (⟨ctx, shown, atPC⟩ | ⟨task, en, found, carries, nr⟩)
    · exact .inl ⟨ctx, kept ▸ shown, atPC⟩
    · exact .inr ⟨task, en, row ▸ found, carries, nr⟩
  · intro on
    have on' : Control.selected s := ⟨current ▸ on.1, row ▸ on.2⟩
    have old := (inv.endpoint.refined.machine.control on').resolve_right
      (fun live => child ((Sub.ChildExecPath.crypto_solo inv live).only _ _ present))
    have sp : k.currentSpace? = s.external.currentSpace? := by
      simp only [KernelData.currentSpace?, KernelData.currentTask?, current, on'.1,
        Option.bind_some, row, KernelData.space?, spaces]
    have f : Control.GuardFrame u s := by
      refine ⟨rfl, congrArg (·.getD {}) sp, fun a => ?_⟩
      change X86Proofs.memByte k a = X86Proofs.memByte s.external a
      simp only [X86Proofs.memByte, X86.Machine.PhysicalMemory.read, Machine.Platform.readByte,
        sp, backing]
    have setup := inv.endpoint.refined.machine.syscall on'
    refine ⟨⟨setup.lstar, setup.sce⟩, .inl ⟨old.location_of_frame f, ?_, ?_⟩⟩
    · intro i
      exact EngineProjection.ready_replaceKernel {s with Repeat_String_Operation := false}
        k i.tsc i.pageFaultPresent (old.mid i)
    · intro repeating
      obtain ⟨pc, op⟩ := old.repeated repeating
      have fetch : Attempt.fetch k = Attempt.fetch s.external := by
        funext a
        simp only [Attempt.fetch, sp, backing]
      exact ⟨pc, by change RepStringAt k s.RIP; simpa only [RepStringAt, fetch] using op⟩

/-- A child's successful pause retry interrupts its own saved syscall. The CPU
and all of PID 1's memory and file observations persist. -/
theorem machine_peer_pause {h s w tid t en answers u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (child : tid ≠ pid1) (found : s.external.task? tid = some t)
    (blocked : t.phase = .blocked en .pause) (step : Engine.step P s (.resume tid answers) = .next u es)
    (quiet : NoEmission h s (.resume tid answers) u es) :
    Control.MachineControl (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  have off := Procs.blocked_off_current mi.procs.choose_spec.tasks found blocked
  obtain ⟨_, _, kernel, _⟩ := Extra.ChildTrack.pause_retry_kernel mi.pid1.noKvm found blocked off ran
  refine machine_peer_tables inv child found ?_ ?_ ?_ ?_ ?_ (fun _ eq => nomatch eq) quiet
  all_goals rw [kernel]
  · rfl
  · exact TwoProcessFrame.afterSleepInterrupt_other_task _ _ _ _ _ child
  all_goals rfl

/-- The only child write retry is the reporter's one-byte status write. -/
def MarkerRetry (s : KernelState) (tid : Tid) : Prop :=
  ∃ task entry file, s.external.task? tid = some task ∧ entry.returnPoint.rip = 0x400170 ∧
    Engine.syscallNumber entry.context = 1 ∧
    task.phase = .blocked entry (.pipeWrite file (Engine.syscallArguments entry.context).arg2 1 0)

theorem peer_retry_cases {h s w tid answers u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (safe : Llama2c.PrefixConfined engineElf)
    (child : tid ≠ pid1) (step : Engine.step P s (.resume tid answers) = .next u es) :
    (∃ t en, s.external.task? tid = some t ∧ t.phase = .blocked en .pause) ∨ MarkerRetry s tid := by
  obtain ⟨t,en,wait,found,blocked,_⟩ := Files.resumed_blocked_task step
  by_cases engine : childExecutable s tid = some 4
  · exact (src.extra.replay.noWaiting safe child found engine en (.inl ⟨wait,blocked⟩)).elim
  obtain ⟨_,_,_,_,_,_,_,_,walk⟩ := Extra.ChildTrack.incarnation
    src.extra.childTrack inv.endpoint.refined.lifetime.domain child found
  rcases walk.last.1.2 engine _ _ _ found blocked with ⟨_,_,rfl⟩ | ⟨pc,nr,file,_,rfl⟩
  · exact .inl ⟨t, en, found, blocked⟩
  · exact .inr ⟨t,en,file,found,pc,nr,blocked⟩

theorem machine_peer_retry {h s w tid answers u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (safe : Llama2c.PrefixConfined engineElf)
    (child : tid ≠ pid1) (step : Engine.step P s (.resume tid answers) = .next u es)
    (quiet : NoEmission h s (.resume tid answers) u es)
    (marker : MarkerRetry s tid → Control.MachineControl (h ++ [⟨s,.resume tid answers,u,es⟩]) u) :
    Control.MachineControl (h ++ [⟨s,.resume tid answers,u,es⟩]) u := by
  rcases peer_retry_cases inv src safe child step with ⟨t, en, found, blocked⟩ | write
  · exact machine_peer_pause inv src.machine child found blocked step quiet
  · exact marker write

end ProvableZdr.Gate.Proof.QuietRest
