import ProvableZdr.Llama2c.RunState.Machine.ProperFront

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Composition Composition.CallLegs

/-- A proper front instruction leads to calloc or its nested malloc. A
    matching calloc RET would instead restore a malloc_run_state block. -/
theorem ProperCursor.beforeOuterRet {l : Launch} {target x n d} (h : ProperCursor l.tid target x (n+1))
    (fn : target.fn="malloc") (f : Field) (outer : Frames) :
    ¬ AllocatorRetDecision l (f.frames outer) x d := by
  obtain ⟨_,⟨u,k,active,path⟩⟩ := h
  cases path with
  | @next n u v z _ loc next tail =>
    have nextFn : v.fn="calloc" ∨ v.fn="malloc" := by
      cases tail with
      | end_ => exact .inr fn
      | next name _ _ _ => exact .inl name
    rintro ⟨_,t,o,rfl,run,ret⟩
    obtain rfl := active.thread_eq run
    have returned := next.symm.trans ret.step
    rw [Field.frames,Thread.ret_call] at returned
    split at returned
    · rename_i accepted
      cases enter : Thread.enter image "malloc_run_state" (f.label+1) o.values o.store outer with
      | none => rw [enter] at returned;contradiction
      | some caller =>
        rw [enter] at returned
        cases returned
        obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some enter
        exact nextFn.elim (by decide : "malloc_run_state" ≠ "calloc") (by decide : "malloc_run_state" ≠ "malloc")
    · contradiction

end ProvableZdr.Llama2c.RunState.Machine
