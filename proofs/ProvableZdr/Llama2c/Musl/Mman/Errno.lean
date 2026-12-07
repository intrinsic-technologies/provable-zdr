import ProvableZdr.Llama2c.Img.Image
import ProvableZdr.Llama2c.Musl.Stdio.RegistryBounds

/-!
# `__errno_location` for the `Mman` wrappers

`__mmap`'s user-space refusals set `errno` through `__errno_location` (pure, three instructions):
`errno_within`, as `alloc_meta`'s (`ProvableZdr.Mallocng.AM.errno_within`), at this layer.
-/

namespace ProvableZdr.Llama2c.Musl.Mman

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

set_option Elab.async false in
run_cmd do
  ProvableZdr.Llama2c.Registry.Replay.contract
    `LinuxUserProofs.Musl.errnoLocation_bounded `ProvableZdr.Llama2c.Musl.Mman.ErrnoProof.bound
    [(`LinuxUserProofs.Musl.ErrnoLocation.Generated.Fn.__errno_location, `ProvableZdr.Llama2c.Img.Fn.__errno_location)]

set_option maxRecDepth 8192 in
/-- `__errno_location` returns within three instructions. -/
theorem errno_within : ProvableZdr.Llama2c.SatisfiesWithin image "__errno_location" Musl.errnoLocationSpec (fun _ => 3) :=
  ProvableZdr.Llama2c.Musl.Stdio.within_of_registry ProvableZdr.Llama2c.Registry.__errno_location_satisfies
    (ErrnoProof.bound image place___errno_location (Image.ofList_entry namesNodup (i := 111) rfl))

end ProvableZdr.Llama2c.Musl.Mman
