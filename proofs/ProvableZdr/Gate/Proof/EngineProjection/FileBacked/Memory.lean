import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Driver
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Protect
import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidMemory

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Memory

private theorem modify {k} (h : KernelLayout k) (id) (f : AddressSpace → AddressSpace)
    (keep : ∀ sp, LayoutFacts sp → LayoutFacts (f sp) := by
      intro sp held
      first | exact held.splitRange _ _ | exact held.unmap _ _ | exact held.protect _ _ _
            | exact held.lock _ _ _ | exact held.same rfl rfl) :
    KernelLayout (k.modifySpace id f) := h.modify id f (fun sp _ => keep sp)

private theorem protect {k} (h : KernelLayout k) (slot sp args choice) :
    KernelLayout (Mprotect.effect k slot sp args choice).kernel := by
  unfold Mprotect.effect Mprotect.protect
  repeat' first | exact h | exact modify h _ _ | exact modify (modify h _ _) _ _ | split

private theorem unmap {k sp} (h : KernelLayout k) (slot args) (choice : Munmap.Choice sp args) :
    KernelLayout (Munmap.effect k slot args choice).kernel := by
  cases choice <;> cases valid : Munmap.valid args <;>
    simp only [Munmap.effect,valid,Bool.false_eq_true,ite_false,ite_true,Syscalls.Effect.returning] <;>
    first | exact h | exact modify h _ _

open Files.WriteActions.KernelKeeps in
set_option maxHeartbeats 2000000 in
private theorem programBreak {c last : Context} {args v} (h : KernelLayout c.kernel)
    (ran : (Brk.execute args).run c = .ok (v,last)) : KernelLayout last.kernel := by
  unfold Brk.execute at ran
  obtain ⟨t,mid,first,rest⟩ := run_bind_ok ran
  obtain ⟨rfl,_⟩ := run_getCurrentTask first
  have update (f : KernelData → KernelData) (keep : ∀ k, KernelLayout k → KernelLayout (f k)) :
      Files.WriteActions.KernelKeeps KernelLayout (modifyKernel f) := by
    rintro _ _ _ held ⟨⟩; exact keep _ held
  suffices p : Files.WriteActions.KernelKeeps KernelLayout _ from p h rest
  repeat' first
    | (apply update; intro k held; first | exact modify held _ _ | exact held.unmap _ _ _ | exact held.fresh _ _ _ _ _ _ rfl)
    | with_reducible exact Procs.action_read Walk.Reads.space
    -- lean-x86: brk reads its outcome through `Memory.Brk.Choice.read`.
    | with_reducible exact Procs.action_read ((privconst% ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidMemory
        ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid.ValidBrk.brk_choice) _ _)
    | with_reducible exact getState
    | with_reducible exact task
    | with_reducible exact process
    | with_reducible exact answer
    | with_reducible apply ret
    | with_reducible apply stop
    | with_reducible apply branch
    | with_reducible refine seq ?_ (fun _ => ?_)
    | dsimp only
    | split

/-- The protection, unmap and program-break catalog calls, including their driver sweep. -/
theorem memoryReply {k : KernelData} {nr raw answers cpu r} (h : KernelLayout k)
    (number : nr = 10 ∨ nr = 11 ∨ nr = 12)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : KernelLayout r.kernel := by
  rcases number with rfl | rfl | rfl
  · apply returning (f := fun raw => Mprotect.execute (.decode raw)) rfl _ ran
    intro last v body
    exact mprotect_result_at (fun _ _ _ _ => protect h _ _ _ _) body
  · apply returning (f := fun raw => Munmap.execute (.decode raw)) rfl _ ran
    intro last v body
    exact munmap_result_at (fun _ _ _ _ => unmap h _ _ _) body
  · exact returning (f := fun raw => Brk.execute (.decode raw)) rfl (programBreak h) ran

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
