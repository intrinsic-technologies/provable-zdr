import ProvableZdr.Llama2c.Main.Cleanup.TransformerBlocks
import ProvableZdr.Llama2c.Main.Cleanup.TransformerObserve
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck
import ProvableZdr.Llama2c.Free.Call
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Interior

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs ProvableZdr.Llama2c.Free Mallocng.ScratchDepth.Interior

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
certify_file_blocks free_transformer 16 as transformerWrites
certify_file_blocks free_run_state 16 as runStateWrites

/-- Instructions remaining until one destructor block transfers control.
    Each instruction retains both its file-write guard and expiry proof. -/
inductive BlockWalk (k : Owner) : Nat → Thread KernelData → Thread KernelData → Prop where
  | endAt (u) : BlockWalk k 0 u u
  | more {u v w n} (fn : u.fn=k.symbol) (body : BuildTokenizerSampler.BodyKeeps u.cursor.body)
      (local_ : ExpiryLocal Img.code u.cursor.body) (step : u.step Img.image=.next v)
      (rest : BlockWalk k n v w) : BlockWalk k (n+1) u w

private theorem withinBlock {k n t u} (path : StepsN Img.image n t u) (symbol : t.fn=k.symbol)
    (within : t.index+n≤(k.func.counts t.label).length) (keeps : BuildTokenizerSampler.BodyKeeps t.cursor.body)
    (local_ : ExpiryLocal Img.code t.cursor.body) (apart : Basic.Space.FilesApart t.cursor.store) : BlockWalk k n t u := by
  induction path with
  | zero => exact .endAt _
  | @succ j t v u step rest ih =>
    refine .more symbol keeps local_ step ?_
    cases j with
    | zero => cases rest; exact .endAt _
    | succ j =>
      have func : Img.image.func t.fn=some k.func := symbol ▸ k.lookup
      have inside : t.index+1<(k.func.counts t.label).length := by omega
      rw [Thread.step_inside func inside] at step
      split at step
      · rename_i cursor moved
        cases step
        have files : BuildTokenizerSampler.Files t.cursor.store t.cursor.store := ⟨apart,rfl,fun _ _ _ _ => rfl⟩
        have kept := keeps.advance moved files
        exact ih symbol (by change t.index+1+(j+1)≤(k.func.counts t.label).length; omega)
          kept.1 (local_.advance moved 0 {} ⟨.monotonic,0⟩ default).2.1 kept.2.1
      · cases step

theorem BlockWalk.ofBlock {k i v m stack t} (small : i<16)
    (jump : (k.block i v m stack).blockStep Img.image=.next t) (apart : Basic.Space.FilesApart m) :
    BlockWalk k (k.func.counts i).length (k.block i v m stack) t := by
  have path := StepsN.of_blockStep (F:=k.func) k.lookup jump
  have nonempty : ∀ j : Fin 16, 1≤(k.func.counts j.val).length := by cases k <;> decide +kernel
  change StepsN Img.image (max 1 ((k.func.counts i).length-0)) _ _ at path
  rw [Nat.sub_zero,Nat.max_eq_right (nonempty ⟨i,small⟩)] at path
  apply withinBlock path rfl (by change 0+(k.func.counts i).length≤(k.func.counts i).length; omega)
    _ (localBlock k small) apart
  cases k with
  | state => exact runStateWrites i _ (Owner.state.present i small)
  | transformer => exact transformerWrites i _ (Owner.transformer.present i small)

theorem BlockWalk.expire {k n t u} (path : BlockWalk k n t u) (file st dl tm) :
    BlockWalk k n (t.withStore (expiredKernel t.cursor.store file st dl tm))
      (u.withStore (expiredKernel u.cursor.store file st dl tm)) := by
  induction path with
  | endAt => exact .endAt _
  | more fn keeps loc step _ ih => exact .more fn keeps loc (BuildTokenizerSampler.stepExpiredOfLocal loc step file st dl tm) ih

/-- The guarded writes include each nested CALL's pushed return word. -/
theorem afterInstruction {l x y t u} (before : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) (back : Agrees Img.instrs.lifting y)
    (go : Running y l.tid u) (keeps : BuildTokenizerSampler.BodyKeeps t.cursor.body) (step : t.step Img.image=.next u) :
    Calls.AllocatorReplies.PhysicalFacts l y.machine := by
  have m := (running_relation ag run).store
  have z := (running_relation back go).store
  have start : BuildTokenizerSampler.Files x.machine.external t.cursor.store := by rw [m]; exact ⟨before.apart,rfl,fun _ _ _ _ => rfl⟩
  have files := keeps.next start step
  rw [z] at files
  have store := thread_step_store step
  have pages := BuildTokenizerSampler.threadNextPage step
  rw [m,z] at store pages
  have sp : y.machine.external.currentSpace?=x.machine.external.currentSpace? := by rw [store]; rfl
  exact before.backing store files.2
    ⟨by simpa only [files.2.1,pages] using before.space.allocated.files,
     by simpa only [Memory.space,sp,pages] using before.space.allocated.mapped⟩ files.1

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
