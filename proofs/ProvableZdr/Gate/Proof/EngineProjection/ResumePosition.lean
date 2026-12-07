import ProvableZdr.Gate.Proof.EngineProjection.PositionRetryBody
import ProvableZdr.Gate.Proof.Machine.Quiet.WaitFootprint

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk

private def Stream : Wait → Prop
  | .pipeRead .. | .pipeReadv .. | .pipeWrite .. | .pipeWritev .. | .socket _ => True
  | _ => False

private theorem streamResult {g m : KernelData} {tid t e wait}
    (start : Retry.State g) (gate : GateWait wait) (stream : Stream wait)
    (row : g.task? tid = some t) (trace : Resume.RetryTrace g m tid t e wait) :
    ReleaseState m := by
  obtain @⟨body,c,last,out,committed,events,pick,source,ran,rec,release⟩ := trace
  have selected : Retry.State {g with current := some tid} :=
    ⟨⟨start.1.bounded⟩,⟨start.2.1.root,start.2.1.init,start.2.1.actions⟩,
      ⟨start.2.2.1.files,start.2.2.1.vms⟩,start.2.2.2⟩
  have st : Retry.State c.kernel := by
    rw [source]
    exact Retry.setTask selected row {t with phase := .syscall e}
  have kept := Retry.chosenStream gate pick (by cases wait <;> exact stream) st ran
  have recorded : ReleaseState committed := by
    cases rec <;> exact ⟨kept.1.bounded,⟨kept.2.2.1.files,kept.2.2.1.vms⟩,kept.2.2.2⟩
  let final := {committed with current := Resume.restoredSelection g committed out}
  exact releaseList (k := final)
    ⟨recorded.bounded,⟨recorded.free.files,recorded.free.vms⟩,recorded.sockets⟩ release

private theorem completedStream {tid c last v} (start : Retry.State c.kernel)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w ∧ Stream w)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (v,last)) :
    ReleaseState last.kernel := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨_,mid,act,tail⟩ := run_bind_ok tail
  obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace start.2.1 start.2.2.2
    (fun t e w found phase => (waits t e w found phase).1) act
  obtain ⟨gate,stream⟩ := waits _ _ _ found phase
  have post := streamResult start gate stream found trace
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_,next,sweep,fin⟩ := run_bind_ok tail
    cases fin
    change Kvm.releaseUnheld _ mid = .ok (_,_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ post.free.allKvmReferenced] at sweep
    cases sweep
    exact post
  · cases tail
    exact post

/-- A retry of a pipe or socket wait can update epoll and release references.
Pause, sleep and child waits preserve the entire open-file table. -/
theorem resume {s u tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es)
    (old : Bounded s.external.openFiles) : Bounded u.external.openFiles := by
  intro key file inode hit target
  let edge : Edge := ⟨s,.resume tid answers,u,es⟩
  by_cases same : (Quiet.edgeFootprint edge).openFiles = false
  · rw [(Quiet.Retry.keptDescriptions step mi.pid1.noKvm (.inr same)).2] at hit
    exact old hit target
  have streams {t e w} (row : s.external.task? tid = some t) (phase : t.phase = .blocked e w)
      (gate : GateWait w) : Stream w := by
    simp only [edge,Quiet.edgeFootprint,row,Option.bind_some,Task.heldWait,phase] at same
    cases w <;> first | exact True.intro | exact False.elim gate | exact False.elim (same rfl)
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,eq⟩ := Resume.run_value ran
  suffices h : ReleaseState r.kernel from h.bounded hit target
  rw [eq]
  unfold Syscalls.resume at body
  apply stack_retries (Q := fun _ k => ReleaseState k) _ body
  intro c last v grows action
  obtain ⟨_,facts⟩ := mi.procs
  have start := grows.induct_state (A := Retry.State)
    ⟨⟨old⟩,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,mi.pid1.noKvm,mi.sockets⟩ (by
      intro k i a n reg bound prev
      unfold StackGrowth.grow
      split <;> exact ⟨⟨prev.1.bounded⟩,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,
        ⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩)
  apply completedStream start _ action
  intro t e w row phase
  have before : s.external.task? tid = some t := by simpa only [KernelData.task?,grows.quiet.tasks] using row
  have gate := facts.waits tid t e w before phase
  exact ⟨gate,streams before phase gate⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases.FilePosition
