import ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkState

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

private theorem setup_context {s tid p j r} (old : PathState s tid) (held : Holds rules tid p (.setup j) s)
    (origin : ResumeOrigin s tid r) : ContextRow s tid r := by
  cases origin with
  | saved shown => exact .at_source old shown
  | completed e v shown => exact (ContextRow.at_source old shown).complete held shown
  | restarted t e code found ph =>
    have shown : taskResume? s tid = some (entryView e) := by simp [taskResume?,found,ph,entryView]
    exact (ContextRow.at_source old shown).rewind held shown _ _ _

theorem PathState.schedule_frame {s u : KernelState} {tid p j picked es} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (step : Engine.step P s (.schedule picked) = .next u es) : KernelPath s u tid := by
  have frame := KernelFrame.schedule mi step
  cases found : u.external.task? tid with
  | none => exact .absent found
  | some t =>
    obtain ⟨before,was,space,_⟩ := frame.tasks.tasks _ _ found
    have rows := SwitchContext.schedule old.cpu mi step was
    have reads (a : Nat) : taskByte u tid a = taskByte s tid a := by
      simp only [taskByte,found,was,Option.bind_eq_bind,Option.bind_some,space,
        KernelData.space?,frame.stored.spaces,frame.stored.backing]
    have atRow {r} (hr : taskResume? u tid = some r) := setup_context old held (rows.context hr)
    refine ⟨⟨old.storage.schedule mi other step,rows.processor,?_,fun _ hr => ⟨(atRow hr).config,(atRow hr).path⟩,
      fun _ hr => (atRow hr).limits,?_⟩,fun _ hr => rows.context hr,fun _ _ => reads,?_⟩
    · intro r shown
      refine ⟨(atRow shown).sp,fun inner => ?_⟩
      obtain ⟨ret,member,word⟩ := (atRow shown).slot inner
      exact ⟨ret,member,fun i hi => (reads _).trans (word i hi)⟩
    · intro r shown
      have arg := (atRow shown).args
      exact ⟨arg.slots.of_reads reads,arg.argv,arg.env⟩
    · intro t e code found ph
      have stored := rows.stored _ found
      rw [ph] at stored
      exact stored.2

theorem PathState.schedule {s u : KernelState} {tid p j picked es} (old : PathState s tid) (mi : MachineInv s)
    (other : tid ≠ pid1) (held : Holds rules tid p (.setup j) s)
    (step : Engine.step P s (.schedule picked) = .next u es) : PathState u tid :=
  (old.schedule_frame mi other held step).toPathState

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
