import ProvableZdr.Llama2c.RunState.Machine.FieldWalk
import ProvableZdr.Llama2c.RunState.Machine.WrapperSites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.RunState.Machine.PhysicalPrefix

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Composition Composition.CallLegs Llama2c.Main Mallocng.ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
certify_file_blocks malloc_run_state 25 as bodyWrites

/-- Instructions remaining until a run-state block transfers control.
    Each instruction retains both its file-write guard and expiry proof. -/
inductive WrapperWalk : Nat → Thread KernelData → Thread KernelData → Prop where
  | endAt (u) : WrapperWalk 0 u u
  | more {u v w n} (fn : u.fn="malloc_run_state") (body : BuildTokenizerSampler.BodyKeeps u.cursor.body)
      (local_ : ExpiryLocal Img.code u.cursor.body) (step : u.step Img.image=.next v)
      (rest : WrapperWalk n v w) : WrapperWalk (n+1) u w

private theorem withinBlock {n t u} (path : StepsN Img.image n t u) (symbol : t.fn="malloc_run_state")
    (within : t.index+n≤((Fn.malloc_run_state.ir π).counts t.label).length) (keeps : BuildTokenizerSampler.BodyKeeps t.cursor.body)
    (local_ : ExpiryLocal Img.code t.cursor.body) (apart : Basic.Space.FilesApart t.cursor.store) : WrapperWalk n t u := by
  induction path with
  | zero => exact .endAt _
  | @succ j t v u step rest ih =>
    refine .more symbol keeps local_ step ?_
    cases j with
    | zero => cases rest; exact .endAt _
    | succ j =>
      have func : Img.image.func t.fn=some (Fn.malloc_run_state.ir π) := symbol ▸ RunState.lookup
      have inside : t.index+1<((Fn.malloc_run_state.ir π).counts t.label).length := by omega
      rw [Thread.step_inside func inside] at step
      split at step
      · rename_i cursor moved
        cases step
        have files : BuildTokenizerSampler.Files t.cursor.store t.cursor.store := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
        have kept := keeps.advance moved files
        exact ih symbol (by change t.index+1+(j+1)≤((Fn.malloc_run_state.ir π).counts t.label).length; omega)
          kept.1 (local_.advance moved 0 {} ⟨.monotonic,0⟩ default).2.1 kept.2.1
      · cases step

theorem WrapperWalk.expire {n t u} (path : WrapperWalk n t u) (file st dl tm) :
    WrapperWalk n (t.withStore (expiredKernel t.cursor.store file st dl tm))
      (u.withStore (expiredKernel u.cursor.store file st dl tm)) := by
  induction path with
  | endAt => exact .endAt _
  | more fn keeps loc step _ ih => exact .more fn keeps loc (BuildTokenizerSampler.stepExpiredOfLocal loc step file st dl tm) ih


/-- Package the actual instructions of a physical wrapper block, including
    its final push or jump, with their memory and timer facts. -/
theorem WrapperWalk.ofBlock {b body v m stack target n} (found : (Fn.malloc_run_state.ir π).blocks b=some body)
    (path : StepsN image n (block b body v m stack) target)
    (room : n≤((Fn.malloc_run_state.ir π).counts b).length) (apart : Basic.Space.FilesApart m) :
    WrapperWalk n (block b body v m stack) target :=
  withinBlock path rfl (by simpa only [block,Nat.zero_add] using room) (bodyWrites b _ found) (wrapperLocal code π b body found) apart

end ProvableZdr.Llama2c.RunState.Machine
