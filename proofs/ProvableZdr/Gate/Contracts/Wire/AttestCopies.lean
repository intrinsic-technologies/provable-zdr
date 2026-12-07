import LinuxUserProofs.VM.DescriptorAccess
import LinuxUser.Nsm

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Either NSM input copy reads the mapped bytes of the selected process.
A successful nonempty copy consumes one success answer and preserves the
kernel, including any stack-growth accounting established by the runner. -/
theorem ioctl_copy_input {k : KernelData} {sp : AddressSpace} {address : BitVec 64}
    {count : Nat} {bytes : List UInt8} {rest : List Answer} {growths cpu}
    (selected : k.currentSpace? = some sp) (positive : 0 < count)
    (range : AddressSpace.isUserRange address.toNat count = true)
    (full : sp.accessiblePrefix k.backing .read address.toNat count = count)
    (stored : sp.readBytes k.backing address.toNat count = some bytes) :
    (readUserBytes address count).run ⟨k,.ok :: rest,[],growths,cpu⟩ =
      .ok (some bytes, ⟨k,rest,[],growths,cpu⟩) := by
  let ctx : Context := ⟨k,.ok :: rest,[],growths,cpu⟩
  have access : (checkUserAccess .read address.toNat count).run ctx = .ok ((),ctx) :=
    VM.checkUserAccess_run k sp .read address.toNat count _ selected full
  have space : getAddressSpace.run ctx = .ok (sp,ctx) := by
    simp [getAddressSpace, ctx, StateT.run_bind, selected]; rfl
  have okBind {α β : Type} (x : α) (f : α → Except Stop β) : (Except.ok x >>= f) = f x := rfl
  change (readUserBytes address count).run ctx = _
  simp only [readUserBytes, StateT.run_bind, access, okBind, show (count == 0) = false by
    simp [Nat.ne_of_gt positive], Bool.false_eq_true, ↓reduceIte, StateT.run_get, pure_bind,
    space, range, show ctx.kernel = k from rfl, stored]
  rfl

end ProvableZdr.Gate.Contracts.Wire
