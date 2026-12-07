import ProvableZdr.Gate.Contracts.CallSetup.StackWordRule
import ProvableZdr.Gate.Contracts.CallSetup.ExtractRegisterCallers
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part09
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part12
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part13
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part14

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser X86
set_option maxRecDepth 8192

/-- The four pointer stores followed by the four length stores. Distances
are measured backwards in instruction indices from the CALL in the same block. -/
noncomputable def ExtractSite.wordStores : ExtractSite → Vector (Nat × StackWordRule) 8
  | .eae => #v[
    (16,stack_word (storeEffects09[37]'(by decide +kernel)), 0x20, .immediate 0x407267),
    (15,stack_word (storeEffects09[38]'(by decide +kernel)), 0x28, .immediate 0x407275),
    (14,stack_word (storeEffects09[39]'(by decide +kernel)), 0x30, .immediate 0x40726e),
    (12,stack_word (storeEffects09[40]'(by decide +kernel)), 0x38, .copy .rax),
    (11,stack_word (storeEffects09[41]'(by decide +kernel)), 0x160, .immediate 0x7),
    (10,stack_word (storeEffects09[42]'(by decide +kernel)), 0x168, .immediate 0x5),
    (9,stack_word (storeEffects09[43]'(by decide +kernel)), 0x170, .immediate 0x7),
    (8,stack_word (storeEffects09[44]'(by decide +kernel)), 0x178, .immediate 0x20)]
  | .pskId => #v[
    (14,stack_word (storeEffects12[49]'(by decide +kernel)), 0x20, .immediate 0x407267),
    (13,stack_word (storeEffects12[50]'(by decide +kernel)), 0x28, .immediate 0x407292),
    (12,stack_word (storeEffects12[51]'(by decide +kernel)), 0x30, .immediate 0x407287),
    (11,stack_word (storeEffects12[52]'(by decide +kernel)), 0x38, .immediate 0x1),
    (10,stack_word (storeEffects12[53]'(by decide +kernel)), 0x1e0, .immediate 0x7),
    (9,stack_word (storeEffects12[54]'(by decide +kernel)), 0x1e8, .immediate 0xa),
    (8,stack_word (storeEffects12[55]'(by decide +kernel)), 0x1f0, .immediate 0xb),
    (7,stack_word (storeEffects12[56]'(by decide +kernel)), 0x1f8, .immediate 0x0)]
  | .infoHash => #v[
    (14,stack_word (storeEffects13[33]'(by decide +kernel)), 0x20, .immediate 0x407267),
    (13,stack_word (storeEffects13[34]'(by decide +kernel)), 0x28, .immediate 0x407292),
    (12,stack_word (storeEffects13[35]'(by decide +kernel)), 0x30, .immediate 0x40729c),
    (11,stack_word (storeEffects13[36]'(by decide +kernel)), 0x38, .immediate 0x4072bb),
    (10,stack_word (storeEffects13[37]'(by decide +kernel)), 0x1e0, .immediate 0x7),
    (9,stack_word (storeEffects13[38]'(by decide +kernel)), 0x1e8, .immediate 0xa),
    (8,stack_word (storeEffects13[39]'(by decide +kernel)), 0x1f0, .immediate 0x9),
    (7,stack_word (storeEffects13[40]'(by decide +kernel)), 0x1f8, .immediate 0xb)]
  | .secret => #v[
    (15,stack_word (storeEffects14[17]'(by decide +kernel)), 0x20, .immediate 0x407267),
    (14,stack_word (storeEffects14[18]'(by decide +kernel)), 0x28, .immediate 0x407292),
    (13,stack_word (storeEffects14[19]'(by decide +kernel)), 0x30, .immediate 0x4072a5),
    (12,stack_word (storeEffects14[20]'(by decide +kernel)), 0x38, .immediate 0x1),
    (11,stack_word (storeEffects14[21]'(by decide +kernel)), 0x1e0, .immediate 0x7),
    (10,stack_word (storeEffects14[22]'(by decide +kernel)), 0x1e8, .immediate 0xa),
    (9,stack_word (storeEffects14[23]'(by decide +kernel)), 0x1f0, .immediate 0x6),
    (8,stack_word (storeEffects14[24]'(by decide +kernel)), 0x1f8, .immediate 0x0)]

noncomputable def ExtractSite.localWords : ExtractSite → List DispatcherStore
  | .eae => localStores09
  | .pskId => localStores12
  | .infoHash => localStores13
  | .secret => localStores14

theorem ExtractSite.localWords_listed (k : ExtractSite) : ∀ r ∈ k.localWords, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc := by
  intro r mem
  apply List.mem_map_of_mem
  cases k <;> simp only [localWords] at mem <;> simp [dispatcherLocalStores,mem]

end ProvableZdr.Gate.Proof.CallSetup
