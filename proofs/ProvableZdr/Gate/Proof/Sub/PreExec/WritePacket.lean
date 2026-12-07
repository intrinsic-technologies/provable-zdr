import ProvableZdr.Gate.Proof.Sub.PreExec.ActiveReporter

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack ChildExecPath KernelFrame ReporterStep

/-- The kernel leaves the original entry blocked, completes it, or records a
restart using its original syscall number. -/
inductive MarkerPhase (e : SyscallEntry) : Task.Phase → Prop
  | blocked (wait : Wait) : MarkerPhase e (.blocked e wait)
  | interrupted (code : Syscalls.Errno) : code ≠ .ERESTART_RESTARTBLOCK → MarkerPhase e (.interrupted e code)
  | parked (v : BitVec 64) : MarkerPhase e (.parked (e.complete v))

private theorem MarkerPhase.origin {s u : KernelState} {tid e q t ph}
    (saved : taskResume? s tid = some (entryView e)) (present : u.external.task? tid = some t)
    (phase : t.phase = ph) (row : MarkerPhase e ph) (shown : taskResume? u tid = some q) : ResumeOrigin s tid q := by
  cases row with
  | blocked wait | interrupted _ _ =>
    simp only [taskResume?,present,Option.bind_eq_bind,Option.bind_some,phase,Option.some.injEq] at shown
    exact .saved (shown ▸ saved)
  | parked val =>
    simp only [taskResume?,present,Option.bind_eq_bind,Option.bind_some,phase,Option.some.injEq] at shown
    cases shown
    exact .completed e val saved

private theorem MarkerPhase.ready {s : KernelState} {tid e ph} (row : MarkerPhase e ph)
    (rest : ∀ v, RestorableContext (e.complete v)) : PhaseReady s tid ph := by
  cases row with
  | blocked _ | interrupted _ _ => exact rest
  | parked val => exact rest val

/-- The raw retry reads the single mapped marker byte. Apart from exit, its
only effect on the execution frame is the resulting phase for that entry. -/
def MarkerRetryPacket : Prop :=
  ∀ {h s u tid p answers es task e file}, SourceFacts h s → tid ≠ pid1 → childExecutable s tid ≠ some 4 →
    s.external.task? tid = some task → MarkerWriteEntry s tid p e →
    task.phase = .blocked e (.pipeWrite file (Engine.syscallArguments e.context).arg2 1 0) →
    Engine.step P s (.resume tid answers) = .next u es → Outside u tid ∨
      SameMemory s.external u.external ∧ ∀ t, u.external.task? tid = some t → MarkerPhase e t.phase

theorem write_retry_of_packet (packet : MarkerRetryPacket) : WriteRetry := by
  intro h s w u tid p j n answers es task e file addr _inv src other _index inside held _next active hit blocked step
  obtain ⟨old,normal⟩ := active
  have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
  rcases held.1.2 gate task e _ hit blocked with ⟨_,_,bad⟩ | ⟨_,number,f,_,wait⟩
  · cases bad
  cases wait
  have saved : taskResume? s tid = some (entryView e) := by simp [taskResume?,entryView,hit,blocked]
  have marker := markerWriteEntry held old.operands.2 saved number
  rcases packet src other gate hit marker blocked step with out | ⟨memory,phases⟩
  · exact .inl out
  cases present : u.external.task? tid with
  | none => exact .inl (fun _ found => by rw [present] at found; contradiction)
  | some t =>
    have pages := resume_pages src.machine step src.machine.peerPages.2
    obtain ⟨r,_,eq⟩ := Resume.resume_cases step
    have source := old.operands.1
    obtain ⟨cpu,setup⟩ := source.cpu.cpu _ hit
    have ready := source.cpu.thread _ hit
    rw [blocked] at ready
    have restore {q} (shown : taskResume? u tid = some q) : ResumeOrigin s tid q := by
      exact (phases t present).origin saved present rfl shown
    have space : t.space = task.space := by
      obtain ⟨b,was,same⟩ := pages.tasks _ _ present
      cases Option.some.inj (hit.symm.trans was)
      exact same.symm
    have reads (a : Nat) : taskByte u tid a = taskByte s tid a := by
      simp only [taskByte,present,hit,Option.bind_eq_bind,Option.bind_some,space,KernelData.space?,memory.spaces,memory.backing]
    obtain ⟨stack,session,args⟩ := context_operands held (fun _ shown => restore shown) (fun _ _ => reads)
      normal source.stack source.session old.operands.2
    refine .inr ⟨⟨⟨⟨source.memory.of_tables memory.spaces memory.backing (fun b was =>
        (pages.tasks tid b was).imp fun old row => ⟨row.1,row.2.symm⟩),
      ⟨fun _ _ => eq ▸ ⟨cpu.external _,setup.external _⟩,?_⟩,stack,session⟩,args⟩,
      old.pages.of_spaces pages memory.spaces⟩,?_⟩
    · intro b found
      exact (phases b found).ready ready
    · intro b en found intr
      have pos := phases b found
      rw [intr] at pos
      cases pos with | interrupted code ne => exact ne rfl

end ProvableZdr.Gate.Proof.Sub.PreExec
