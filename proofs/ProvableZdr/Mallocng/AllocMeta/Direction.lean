import ProvableZdr.Mallocng.AllocMeta.Paths
import ProvableZdr.Llama2c.Musl.Mman.Direction
import ProvableZdr.Llama2c.Basic.Direction.Frozen

namespace ProvableZdr.Mallocng.AM

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (ExecWithin Regs)

/-- On a pure tail the lifted return carries the direction flag at the starting block. -/
theorem returnFlag {b body v z o n}
    (found : (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).blocks b = some (body place___malloc_alloc_meta))
    (run : ExecWithin image n (blk b body v z []) o) : o.values[22] = v[22] := by
  apply ProvableZdr.Llama2c.Musl.Stdio.Direction.within (f := "__malloc_alloc_meta") (b := b) (m := z) (v := v) (by decide) ?_ run
  rw [Thread.enter_of_func func_am, found]
  rfl

/-- A pure path between two metadata allocator blocks transports DF with arbitrary caller frames. -/
theorem pathFlag {b body v z s b' body' w z' s' n}
    (found : (Fn.__malloc_alloc_meta.ir place___malloc_alloc_meta).blocks b = some (body place___malloc_alloc_meta))
    (path : StepsN image n (blk b body v z s) (blk b' body' w z' s')) : w[22] = v[22] :=
  ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen func_am found
    (show ProvableZdr.Llama2c.StepsLe image n _ _ from ⟨n, Nat.le_refl _, path⟩)

end ProvableZdr.Mallocng.AM
