import ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterTrace

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath KernelFrame ReporterStep

/-- A successful one-byte retry records a completion, leaves the issuing entry blocked,
or records the particular errno with which the scheduler can rewind that entry. -/
def RetryPhase (e : SyscallEntry) (after : Task.Phase) : Prop :=
  (∃ value, after = .parked (e.complete value)) ∨ (∃ wait, after = .blocked e wait) ∨
  ∃ code, after = .interrupted e code ∧ code ≠ Syscalls.Errno.ERESTART_RESTARTBLOCK

/-- The retry can update the caller's phase and the pipe while restoring its processor,
private address space, and byte values. -/
theorem retryTarget {s u : KernelState} {tid p j t e wait b} (old : ReporterState s tid p)
    (held : Holds rules tid p (.reporter j) s) (was : s.external.task? tid = some t)
    (blocked : t.phase = .blocked e wait) (changed : u = {s with external := u.external})
    (spaces : u.external.spaces = s.external.spaces) (back : u.external.backing = s.external.backing)
    (space : PrivateSpace u tid) (now : u.external.task? tid = some b) (sid : b.space = t.space)
    (phase : RetryPhase e b.phase) : ReporterState u tid p := by
  obtain ⟨_,⟨frame,saved⟩,normal⟩ := old
  have source : taskResume? s tid = some (entryView e) := by simp [taskResume?,was,blocked,entryView]
  have origin {r} (hr : taskResume? u tid = some r) : ResumeOrigin s tid r := by
    rcases phase with ⟨v,ph⟩ | ⟨w,ph⟩ | ⟨code,ph,_⟩
    · have dst : taskResume? u tid = some (contextView (e.complete v)) := by simp [taskResume?,now,ph,contextView]
      exact Option.some.inj (dst.symm.trans hr) ▸ .completed e v source
    · have dst : taskResume? u tid = some (entryView e) := by simp [taskResume?,now,ph,entryView]
      exact Option.some.inj (dst.symm.trans hr) ▸ .saved source
    · have dst : taskResume? u tid = some (entryView e) := by simp [taskResume?,now,ph,entryView]
      exact Option.some.inj (dst.symm.trans hr) ▸ .saved source
  have bytes (a : Nat) : taskByte u tid a = taskByte s tid a := by
    simp only [taskByte,now,was,Option.bind_eq_bind,Option.bind_some,sid,KernelData.space?,spaces,back]
  obtain ⟨stack,session,args⟩ := context_operands held (fun _ hr => origin hr) (fun _ _ => bytes)
    normal frame.stack frame.session saved
  refine ⟨space,⟨⟨frame.memory.of_tables spaces back ?_,⟨?_,?_⟩,stack,session⟩,args⟩,?_⟩
  · intro q hit
    cases Option.some.inj (now.symm.trans hit)
    exact ⟨_,was,sid⟩
  · intro _ _
    obtain ⟨cpu,setup⟩ := frame.cpu.cpu _ was
    exact changed ▸ ⟨cpu.external _,setup.external _⟩
  · intro q hit
    cases Option.some.inj (now.symm.trans hit)
    have ready := frame.cpu.thread _ was
    rw [blocked] at ready
    rcases phase with ⟨v,ph⟩ | ⟨w,ph⟩ | ⟨code,ph,_⟩ <;> rw [ph]
    · exact ready v
    · exact ready
    · exact ready
  · intro q en hit intr
    cases Option.some.inj (now.symm.trans hit)
    rcases phase with ⟨v,ph⟩ | ⟨w,ph⟩ | ⟨code,ph,ordinary⟩
    · cases ph.symm.trans intr
    · cases ph.symm.trans intr
    · exact ordinary (Task.Phase.interrupted.inj (ph.symm.trans intr)).2

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
