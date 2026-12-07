import ProvableZdr.Gate.Proof.Sub.GenModel.StoreRun
import ProvableZdr.Gate.Proof.Files.Attempts

/-!
# The store frame of the generated CPU operations

The two CPU operations of the engine and of signal-frame creation, the generated step and the
generated `FXSAVE` of a signal frame's FP area, change the kernel data only by trapping the current
user task and by stores through the record of a write translation. So a relation `R` of the kernel
data holds across both when it

* is reflexive and transitive,
* holds across the trap of the current user task (the step only), and
* holds from before a write translation of the platform to after a store through the record it
  returned, of the byte count of the translated linear record (`TranslatedStore R`).

The proofs walk the generated definitions in the store mode of the walker (`StoreStep`): the four
definitions that store (`Linear_Mem_Write`, `Logical_Mem_Write`, `Push_Stack`, `IN_STRING`) are
proved from the store law, and every other definition has no law for a physical store at all. The
kernel checks every generated proof term.
-/

namespace ProvableZdr.Gate.Proof.Sub.GenModel

open LinuxUser LinuxUser.Machine ProvableZdr.Spec
open LinuxUserProofs.Generated.Store (TranslatedStore)

variable {R : KernelData → KernelData → Prop}

/-- A successful generated step relates its kernel data by `R`. -/
theorem generatedStepRelation (refl : ∀ k, R k k) (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (trap : ∀ (k : KernelData) (tid : Tid) (t : Task) (trap : Trap), k.current = some tid →
      k.task? tid = some t → t.phase = .user → R k (k.setTask tid {t with phase := .trapped trap}))
    (store : TranslatedStore R) : Files.GeneratedStepRelation R :=
  fun s u tsc fault step =>
    LinuxUserProofs.Generated.Store.generated_step_relation refl trans trap store s u tsc fault step

/-- A successful save of a signal frame's FP area relates its kernel data by `R`. -/
theorem saveFpAreaRelation (refl : ∀ k, R k k) (trans : ∀ ⦃a b c⦄, R a b → R b c → R a c)
    (store : TranslatedStore R) {s u : KernelState} {addr : BitVec 64}
    (saved : Signal.Frame.saveFpArea P s addr = .ok u) : R s.external u.external :=
  LinuxUserProofs.Generated.Store.saveFpArea_relation refl trans store saved

end ProvableZdr.Gate.Proof.Sub.GenModel
