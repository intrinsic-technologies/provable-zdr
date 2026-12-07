import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeExec
import ProvableZdr.Gate.Proof.Sub.KfFields.SinkDispatch
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.Pipes
import ProvableZdr.Gate.Proof.Machine.Child

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Quiet.Handlers Sub.KfFields Sub.CatalogFrames

private instance : Pre Quiet.Handlers.PipesSub := ⟨PipesSub.refl, fun ab bc => ab.trans bc⟩

private theorem keep_rows {k : KernelData} {nr raw answers cpu r handler} (id : PipeId)
    (lookup : catalog.lookup nr = some handler) (body : Walk.Act Quiet.Handlers.PipesSub (handler raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SinkDispatch.KeepB id k r.kernel := by
  apply SinkDispatch.dispatch_keep lookup _ ran
  intro last out evaluated
  apply SinkDispatch.KeepB.of_sub
  intro j p present
  exact body evaluated j p present

/-- Apart from a scalar write, a gate-child handler can leave the stdout queue
unchanged or release it. This also covers failed exec and a complete exit_group. -/
theorem nonwrite_keeps_queue {k : KernelData} {nr : BitVec 64} {raw answers cpu r} (id : PipeId)
    (allowed : nr.toNat ∈ childGateNumbers) (nonwrite : nr.toNat ≠ 1)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SinkDispatch.KeepB id k r.kernel := by
  have code : nr = 1 ∨ nr = 33 ∨ nr = 34 ∨ nr = 59 ∨ nr = 117 ∨ nr = 119 ∨ nr = 231 ∨ nr = 302 := by
    simpa [childGateNumbers, ← BitVec.toNat_inj] using allowed
  rcases code with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (nonwrite rfl).elim
  all_goals first | exact SinkDispatch.kept_row (by decide) (by decide) ran | skip
  · apply keep_rows id rfl _ ran
    apply act_returning
    intro ctx last val op
    rcases Installs.dup2_run _ op with eq | ⟨_,_,_,_,_,_, eq | ⟨_,_,released⟩⟩
    · exact PipesSub.of_eq (congrArg KernelData.pipes eq)
    · rw [eq]; exact PipesSub.refl _
    · have sub := PipesSub.releaseOpenFileChecked released
      exact sub
  · apply keep_rows id rfl _ ran
    exact act_growing (R := Quiet.Handlers.PipesSub) (fun _ _ _ _ _ _ => PipesSub.of_eq (PipesEq.grow ..)) (ExecRows.execveExecute raw)
  · apply keep_rows id rfl _ ran
    exact act_growing (R := Quiet.Handlers.PipesSub) (fun _ _ _ _ _ _ => PipesSub.of_eq (PipesEq.grow ..))
      (fun {c _ _} body => PipeExit.Rows.group c.kernel _ (PipesSub.refl _) body)

end ProvableZdr.Gate.Proof.Sub.ChildExec
