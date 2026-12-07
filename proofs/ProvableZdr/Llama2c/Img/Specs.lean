/- Generated Lean; do not edit by hand. -/

import LinuxUserProofs.Musl
import ProvableZdr.Llama2c.Img.Image
import X86Proofs.VM.Contract

namespace ProvableZdr.Llama2c.Img

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUserProofs

/-!
# The library's contracts at this image

Each registered contract of a library function of the image, instantiated at it after the instances
of its callees' sources (`registry.plan_specs`): its fragment linked by `M.Image`'s `linked_<F>`,
and holding by those instances. A callee this image does not recall, or whose fragment names no
source, is a residual obligation, a hypothesis of the instance; there is none here.
-/

theorem __aio_close_satisfies :
    type_of% (LinuxUserProofs.Musl.aioClose_satisfies image place___aio_close (Image.ofList_entry namesNodup (i := 107) rfl)) :=
  LinuxUserProofs.Musl.aioClose_satisfies image place___aio_close (Image.ofList_entry namesNodup (i := 107) rfl)

theorem _Exit_underscoreExit_satisfies :
    type_of% (LinuxUserProofs.Musl.underscoreExit_satisfies image place__Exit (Image.ofList_entry namesNodup (i := 114) rfl)) :=
  LinuxUserProofs.Musl.underscoreExit_satisfies image place__Exit (Image.ofList_entry namesNodup (i := 114) rfl)

theorem __set_thread_area_satisfies :
    type_of% (LinuxUserProofs.Musl.setThreadArea_satisfies image place___set_thread_area (Image.ofList_entry namesNodup (i := 162) rfl)) :=
  LinuxUserProofs.Musl.setThreadArea_satisfies image place___set_thread_area (Image.ofList_entry namesNodup (i := 162) rfl)

end ProvableZdr.Llama2c.Img
