import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterContext
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterRunFrame
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Sub.ChildExecPath

/-- Switching tasks parks or restores the reporter, possibly rewinding its interrupted write
or pause. Its source context supplies the arguments and physical return word on both sides. -/
theorem schedule {s u tid p j pick es} (old : Frame s tid p) (saved : SavedOperands s tid p)
    (held : Holds rules tid p (.reporter j) s) (mi : MachineInv s)
    (normal : ∀ t e, s.external.task? tid = some t → t.phase ≠ .interrupted e Syscalls.Errno.ERESTART_RESTARTBLOCK)
    (step : Engine.step P s (.schedule pick) = .next u es) : Outside u tid ∨ Frame u tid p ∧ SavedOperands u tid p := by
  cases found : u.external.task? tid with
  | none => exact .inl (fun _ hit => by rw [found] at hit; contradiction)
  | some t =>
    have kernel := KernelFrame.schedule mi step
    obtain ⟨_,was,space,_⟩ := kernel.tasks.tasks _ _ found
    have contexts := SwitchContext.schedule old.cpu mi step was
    have read (a : Nat) : taskByte u tid a = taskByte s tid a := by
      simp only [taskByte,found,was,Option.bind_eq_bind,Option.bind_some,space,KernelData.space?,
        kernel.stored.spaces,kernel.stored.backing]
    obtain ⟨stack,session,args⟩ := context_operands held (fun _ hr => contexts.context hr)
      (fun _ _ => read) normal old.stack old.session saved
    exact .inr ⟨⟨old.memory.schedule mi step,contexts.processor,stack,session⟩,args⟩

/-- A network event preserves the reporter's dormant or selected processor and physical bytes. -/
theorem network {s u tid p id event es} (old : Frame s tid p) (saved : SavedOperands s tid p)
    (step : Engine.step P s (.network id event) = .next u es) : Frame u tid p ∧ SavedOperands u tid p := by
  have peer := PeerView.network step tid
  have cpu := congrArg (fun x : EngineProjection.EngineSocketView => {x.machine with external := u.external})
    (EngineProjection.network_view step)
  change u = {s with external := u.external} at cpu
  refine ⟨⟨old.memory.network step,⟨?_,?_⟩,fun r hr => old.stack r (peer.saved ▸ hr),
      old.session.transport (fun r hr => ⟨r,peer.saved ▸ hr,rfl⟩) (fun _ _ _ => peer.byte _)⟩,
    saved.of_saved peer.saved peer.byte⟩
  · intro t ht
    obtain ⟨ready,setup⟩ := old.cpu.cpu t (peer.task ▸ ht)
    exact cpu ▸ ⟨ready.external _,setup.external _⟩
  · intro t ht
    have before := old.cpu.thread t (peer.task ▸ ht)
    cases ph : t.phase <;> rw [ph] at before <;> try exact before
    intro cur
    have sel := (network_child_tables step).2.2.2.1.symm.trans cur
    exact cpu ▸ EngineProjection.ready_replaceKernel s u.external _ _ (before sel)

end ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
