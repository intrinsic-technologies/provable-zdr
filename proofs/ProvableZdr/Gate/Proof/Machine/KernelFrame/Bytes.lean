import ProvableZdr.Gate.Proof.Machine.Defs

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser

/-- A gate-byte lookup reads PID 1's selected space, the mapping there, and its backing. -/
theorem gateByte_of_view {s u : KernelState}
    (same : (u.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space)
    (spaces : u.external.spaces = s.external.spaces) (backing : u.external.backing = s.external.backing)
    (addr : Nat) : Control.gateByte u addr = Control.gateByte s addr := by
  let read (id : AddressSpaceId) := (s.external.space? id).bind fun sp =>
    if AddressSpace.isUserAddress addr then sp.readByte? s.external.backing .read addr else none
  have applyRead := congrArg (fun ids : Option AddressSpaceId => ids.bind read) same
  simpa only [Control.gateByte, KernelData.space?, backing, spaces, read,
    Option.bind_eq_bind, Option.bind_map, Function.comp_def] using applyRead

end ProvableZdr.Gate.Proof.KernelFrame
