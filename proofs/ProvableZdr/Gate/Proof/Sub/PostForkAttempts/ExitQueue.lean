import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeExit
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkRun

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open Quiet.Handlers

private theorem exitEdits {k u} (edits : Quiet.ExitEffects.Edit k u) : PipesSub k u := by
  induction edits with
  | tables eq => exact PipesSub.of_eq (PipeExit.resources_pipes eq)
  | stores frame => exact PipesSub.of_eq ((privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWalk
      ProvableZdr.Gate.Proof.Quiet.Handlers.stores_pipes) frame)
  | release ran => exact PipesSub.releaseDeparted ran
  | install _ _ _ _ _ _ _ _ _ _ _ eq => exact PipesSub.of_eq eq
  | trans _ _ a b => exact a.trans b

/-- A cleanup or notification stage preserves every pipe. Release may remove
a pipe, but any pipe still present keeps its complete queue. -/
theorem exitQueue {s u : KernelState} {work : Task.ExitWork} {answers r id}
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (stored : KernelFrame.Stored r.kernel u.external) (present : (u.external.pipe? id).isSome = true) :
    Llama2c.pipeBytes u id = Llama2c.pipeBytes s id := by
  obtain ⟨last,body,kernel⟩ := ProvableZdr.Gate.Proof.Walk.runOutcome_ok ran
  let ctx : Context := {kernel := s.external,answers,cpu := Engine.cpuInfo P}
  have keep : PipesSub s.external last.kernel := by
    refine Contracts.Sink.growing_stacks_post (Exit.advance work none) (PipesSub s.external)
      (fun _ => PipesSub s.external) ?_ ?_ (PipesSub.refl s.external) (ctx := ctx) body
    · intro c v next prior ok
      exact prior.trans (exitEdits (Quiet.ExitEffects.advance c.kernel work none (.tables rfl) ok))
    · intro k sid start count perm kind prior
      unfold StackGrowth.grow
      split <;> exact prior.trans (PipesSub.of_eq rfl)
  have st := congrArg KernelData.pipes stored.fields
  change u.external.pipes = r.kernel.pipes at st
  have eq := st.trans (congrArg KernelData.pipes kernel)
  obtain ⟨p,atP⟩ := Option.isSome_iff_exists.mp present
  have pre : s.external.pipe? id = some p := keep id p (by
    simpa only [KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,eq] using atP)
  simp [Llama2c.pipeBytes,atP,pre]

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
