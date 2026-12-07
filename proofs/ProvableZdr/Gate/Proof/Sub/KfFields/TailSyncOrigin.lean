import ProvableZdr.Gate.Proof.Machine.PrefixCore
import ProvableZdr.Gate.Proof.Sub.KfFields.TailRetry

namespace ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A private mapping still showing its file must take a CoW fault before a write. -/
def privateCache (_ : Tid) (m : AddressSpace.Mapping) : Prop :=
  (TailGrowth.privateFile m.kind).isSome ∧ m.fileState = .file

instance : Compatible privateCache :=
  ⟨fun _ _ _ _ state _ kind h => ⟨kind ▸ h.1,state ▸ h.2⟩⟩

theorem excluded_privateCache {k} (origins : AtTail privateCache k) : Excluded k := by
  intro sz ps fs q pb ge ref tid t sp task vm addr m hit offset physical wr
  obtain ⟨kind,state⟩ := origins sz ps fs ge ref task vm hit offset physical
  cases tag : m.kind <;> simp_all [TailGrowth.privateFile,AddressSpace.Mapping.pagePermissions]

end ProvableZdr.Gate.Proof.Sub.KfFields.TailAliases
