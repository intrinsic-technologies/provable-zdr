import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadSetups

/-! # The LOAD arm of the first scrub from the wrapper setups at each source

`first_scrub_rest` meets the LOAD arm's jump (`0x401000`). Its suppliers are
`load_scrub_of_stores` (from `KeyStores`, the crypto output at the creating CALL) and
`load_scrub_of_calls` (from `LoadCallsOn h`, the six wrapper contracts on the prefixes of `h`).
`KeyStores` itself is `keyStores_at_call` on `LoadCallsOn`, and `CryptoReturnStores` would need
the same walk through the same six wrappers up to an earlier point (the `gate_phase` return), so
the cheaper route is `LoadCallsOn`.

`calls_of_site_setups` builds `LoadCallsOn h` from the primitive contracts and the caller setups
at each prefix (`LoadSiteSetups h`). Those setups are, per wrapper, a setup at every source from
its invariant and carried facts: the form of `Crypto.LateCalls.*At` (`Crypto/LateCallOfInv`), which
stays outside `HistoryInduction`. `LoadSetupsSrc` names the six,
and this module derives `LoadSiteSetups`, `LoadCallsOn`, `KeyStores` and the scrub step at
`0x401000` from them. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser ProvableZdr.Gate.Proof.Crypto Sub.Kept Receive CallSetup

/-- A wrapper's caller-side setup at every source, from the source's invariant and its carried
facts: the form of `Crypto.LateCalls.*At`. -/
def SetupSrc {α} (op : Operation α) : Prop :=
  ∀ {h s w}, Invariant installed h s w → SourceFacts h s → SetupAt op h

/-- Premise (`Crypto.LateCalls`: `sec1DecodeAt`, `ecdhAt`, `publicKeyAt`, `labeledExtractAt`,
`labeledExpandAt`, `gcmOpenAt`): the caller setups of the six LOAD wrappers at every source. -/
structure LoadSetupsSrc : Prop where
  sec1 : SetupSrc sec1Op
  ecdh : SetupSrc ecdhOp
  publicKey : SetupSrc publicOp
  extract : SetupSrc extractOp
  expand : SetupSrc expandOp
  openGcm : SetupSrc openOp

/-- The setups along one archive, from the setups at every source. -/
theorem siteSetups_of_src (setups : LoadSetupsSrc) (h : List Edge) : LoadSiteSetups h := by
  intro wr used pre tail cut e ret w sf iv site call pc
  have pick : SetupSrc (operation wr).2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    · exact setups.sec1
    · exact setups.ecdh
    · exact setups.publicKey
    · exact setups.extract
    · exact setups.expand
    · exact setups.openGcm
  exact pick iv sf iv.reached iv site call pc

theorem loadCalls_of_src (setups : LoadSetupsSrc) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : LoadCallsOn h :=
  calls_of_site_setups inv src (siteSetups_of_src setups h)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
