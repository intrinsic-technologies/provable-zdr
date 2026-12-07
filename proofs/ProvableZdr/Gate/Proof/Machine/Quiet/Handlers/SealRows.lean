import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealWrite
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealOpen
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.SealMmap

/-! # `SealedFileRows`

The catalog's `write` (1), `open` (2), `mmap` (9, anonymous or private) and `writev` (20) keep
`SealInv`: each handler is a `Walk.Act SealKept`, through `growingStacks` and
`Handler.returning`. -/

set_option linter.ambiguousOpen false

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem act_growing {α : Type} {body : SysM α} (h : Walk.Act SealKept body) :
    Walk.Act SealKept (growingStacks body) :=
  Walk.Act.of_from (R := SealKept) fun _ => From.growingSeal (Walk.From.of_act @h)

theorem act_returning {body : RawArguments → SysM (BitVec 64)} (raw : RawArguments)
    (h : Walk.Act SealKept (body raw)) : Walk.Act SealKept (Handler.returning body raw) := by
  unfold Handler.returning
  exact Walk.Act.of_from (R := SealKept) fun _ => Walk.From.map _ (Walk.From.of_act @h)

/-- **`SealedFileRows`.** -/
theorem sealedFileRows : SealedFileRows := by
  intro number handler found mem raw ctx last out priv ran sealed free dev
  have finish : Walk.Act SealKept (handler raw) →
      FilePagesSealed last.kernel ∧ VM.NoKvm last.kernel := fun act =>
    have inv := act ran ⟨sealed, free, dev⟩
    ⟨inv.sealed, inv.noKvm⟩
  apply finish
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h
  · have same : number = 1 := BitVec.eq_of_toNat_eq h
    subst same
    have site : catalog.lookup 1 = some (fun raw =>
        growingStacks (Files.Write.execute (Files.Write.Arguments.decode raw))) := rfl
    rw [site, Option.some.injEq] at found
    subst found
    apply act_growing
    apply sk_writeExecute
  · have same : number = 2 := BitVec.eq_of_toNat_eq h
    subst same
    have site : catalog.lookup 2 = some (Handler.returning fun raw =>
        growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))) := rfl
    rw [site, Option.some.injEq] at found
    subst found
    apply act_returning
    apply act_growing
    apply sk_openExecute
  · have same : number = 9 := BitVec.eq_of_toNat_eq h
    subst same
    have site : catalog.lookup 9 = some (Handler.returning fun raw =>
        Memory.Mmap.execute (Memory.Mmap.Arguments.decode raw)) := rfl
    rw [site, Option.some.injEq] at found
    subst found
    apply act_returning
    apply sk_mmapExecute
    exact priv rfl
  · have same : number = 20 := BitVec.eq_of_toNat_eq h
    subst same
    have site : catalog.lookup 20 = some (fun raw =>
        growingStacks (Files.Writev.execute (Files.Writev.Arguments.decode raw))) := rfl
    rw [site, Option.some.injEq] at found
    subst found
    apply act_growing
    apply sk_writevExecute

end ProvableZdr.Gate.Proof.Quiet.Handlers
