import ProvableZdr.Gate.Contracts.CallSetup.StackWordRule
import ProvableZdr.Gate.Contracts.CallSetup.ForwardSites
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part09
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part14
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part15
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part16
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part18
import ProvableZdr.Gate.Contracts.CallSetup.LocalEffects.Part19

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser X86
set_option maxRecDepth 8192

/-- Ten interleaved pointer/length words in each expand descriptor table.
The first coordinate counts instruction indices up to the measured CALL. -/
noncomputable def ExpandSite.wordStores : ExpandSite → Vector (Nat × StackWordRule) 10
  | .sharedSecret => #v[
    (20,stack_word (storeEffects09[50]'(by decide +kernel)), 0x160, .copy .r14),
    (19,stack_word (storeEffects09[51]'(by decide +kernel)), 0x168, .immediate 0x2),
    (18,stack_word (storeEffects09[52]'(by decide +kernel)), 0x170, .immediate 0x407267),
    (17,stack_word (storeEffects09[53]'(by decide +kernel)), 0x178, .immediate 0x7),
    (16,stack_word (storeEffects09[54]'(by decide +kernel)), 0x180, .immediate 0x407275),
    (15,stack_word (storeEffects09[55]'(by decide +kernel)), 0x188, .immediate 0x5),
    (14,stack_word (storeEffects09[56]'(by decide +kernel)), 0x190, .immediate 0x40727a),
    (13,stack_word (storeEffects09[57]'(by decide +kernel)), 0x198, .immediate 0xd),
    (12,stack_word (storeEffects09[58]'(by decide +kernel)), 0x1a0, .copy .r15),
    (11,stack_word (storeEffects09[59]'(by decide +kernel)), 0x1a8, .immediate 0x82)]
  | .key => #v[
    (20,stack_word (storeEffects14[30]'(by decide +kernel)), 0x1e0, .copy .r14),
    (19,stack_word (storeEffects14[31]'(by decide +kernel)), 0x1e8, .immediate 0x2),
    (18,stack_word (storeEffects14[32]'(by decide +kernel)), 0x1f0, .immediate 0x407267),
    (17,stack_word (storeEffects14[33]'(by decide +kernel)), 0x1f8, .immediate 0x7),
    (16,stack_word (storeEffects14[34]'(by decide +kernel)), 0x200, .immediate 0x407292),
    (15,stack_word (storeEffects14[35]'(by decide +kernel)), 0x208, .immediate 0xa),
    (14,stack_word (storeEffects14[36]'(by decide +kernel)), 0x210, .immediate 0x4072ab),
    (13,stack_word (storeEffects14[37]'(by decide +kernel)), 0x218, .immediate 0x3),
    (11,stack_word (storeEffects14[38]'(by decide +kernel)), 0x220, .copy .rax),
    (10,stack_word (storeEffects14[39]'(by decide +kernel)), 0x228, .immediate 0x41)]
  | .baseNonce => #v[
    (18,stack_word (storeEffects15[38]'(by decide +kernel)), 0x1e0, .copy .r15),
    (17,stack_word (storeEffects15[39]'(by decide +kernel)), 0x1e8, .immediate 0x2),
    (16,stack_word (storeEffects15[40]'(by decide +kernel)), 0x1f0, .immediate 0x407267),
    (15,stack_word (storeEffects15[41]'(by decide +kernel)), 0x1f8, .immediate 0x7),
    (14,stack_word (storeEffects15[42]'(by decide +kernel)), 0x200, .immediate 0x407292),
    (13,stack_word (storeEffects15[43]'(by decide +kernel)), 0x208, .immediate 0xa),
    (12,stack_word (storeEffects15[44]'(by decide +kernel)), 0x210, .immediate 0x4072ae),
    (11,stack_word (storeEffects15[45]'(by decide +kernel)), 0x218, .immediate 0xa),
    (10,stack_word (storeEffects15[46]'(by decide +kernel)), 0x220, .copy .r12),
    (9,stack_word (storeEffects15[47]'(by decide +kernel)), 0x228, .immediate 0x41)]
  | .exporter => #v[
    (20,stack_word (storeEffects16[20]'(by decide +kernel)), 0x1e0, .copy .rax),
    (19,stack_word (storeEffects16[21]'(by decide +kernel)), 0x1e8, .immediate 0x2),
    (18,stack_word (storeEffects16[22]'(by decide +kernel)), 0x1f0, .immediate 0x407267),
    (17,stack_word (storeEffects16[23]'(by decide +kernel)), 0x1f8, .immediate 0x7),
    (16,stack_word (storeEffects16[24]'(by decide +kernel)), 0x200, .immediate 0x407292),
    (15,stack_word (storeEffects16[25]'(by decide +kernel)), 0x208, .immediate 0xa),
    (14,stack_word (storeEffects16[26]'(by decide +kernel)), 0x210, .immediate 0x4072b8),
    (13,stack_word (storeEffects16[27]'(by decide +kernel)), 0x218, .immediate 0x3),
    (12,stack_word (storeEffects16[28]'(by decide +kernel)), 0x220, .copy .r12),
    (11,stack_word (storeEffects16[29]'(by decide +kernel)), 0x228, .immediate 0x41)]
  | .request => #v[
    (18,stack_word (storeEffects18[44]'(by decide +kernel)), 0x1e0, .copy .r14),
    (17,stack_word (storeEffects18[45]'(by decide +kernel)), 0x1e8, .immediate 0x2),
    (16,stack_word (storeEffects18[46]'(by decide +kernel)), 0x1f0, .immediate 0x407267),
    (15,stack_word (storeEffects18[47]'(by decide +kernel)), 0x1f8, .immediate 0x7),
    (14,stack_word (storeEffects18[48]'(by decide +kernel)), 0x200, .immediate 0x407292),
    (13,stack_word (storeEffects18[49]'(by decide +kernel)), 0x208, .immediate 0xa),
    (12,stack_word (storeEffects18[50]'(by decide +kernel)), 0x210, .immediate 0x4072d5),
    (11,stack_word (storeEffects18[51]'(by decide +kernel)), 0x218, .immediate 0x3),
    (10,stack_word (storeEffects18[52]'(by decide +kernel)), 0x220, .immediate 0x4072c6),
    (9,stack_word (storeEffects18[53]'(by decide +kernel)), 0x228, .immediate 0xf)]
  | .reply => #v[
    (18,stack_word (storeEffects19[39]'(by decide +kernel)), 0x1e0, .copy .r14),
    (17,stack_word (storeEffects19[40]'(by decide +kernel)), 0x1e8, .immediate 0x2),
    (16,stack_word (storeEffects19[41]'(by decide +kernel)), 0x1f0, .immediate 0x407267),
    (15,stack_word (storeEffects19[42]'(by decide +kernel)), 0x1f8, .immediate 0x7),
    (14,stack_word (storeEffects19[43]'(by decide +kernel)), 0x200, .immediate 0x407292),
    (13,stack_word (storeEffects19[44]'(by decide +kernel)), 0x208, .immediate 0xa),
    (12,stack_word (storeEffects19[45]'(by decide +kernel)), 0x210, .immediate 0x4072d5),
    (11,stack_word (storeEffects19[46]'(by decide +kernel)), 0x218, .immediate 0x3),
    (10,stack_word (storeEffects19[47]'(by decide +kernel)), 0x220, .immediate 0x4072d8),
    (9,stack_word (storeEffects19[48]'(by decide +kernel)), 0x228, .immediate 0xf)]

noncomputable def ExpandSite.localWords : ExpandSite → List DispatcherStore
  | .sharedSecret => localStores09
  | .key => localStores14
  | .baseNonce => localStores15
  | .exporter => localStores16
  | .request => localStores18
  | .reply => localStores19

theorem ExpandSite.localWords_listed (k : ExpandSite) : ∀ r ∈ k.localWords, r.pc ∈ dispatcherLocalStores.map DispatcherStore.pc := by
  intro r mem
  apply List.mem_map_of_mem
  cases k <;> simp only [localWords] at mem <;> simp [dispatcherLocalStores,mem]

end ProvableZdr.Gate.Proof.CallSetup
