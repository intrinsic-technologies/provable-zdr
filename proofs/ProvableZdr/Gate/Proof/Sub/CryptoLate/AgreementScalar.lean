import ProvableZdr.Gate.Proof.Sub.CryptoLate.LoadCallerTrace
import ProvableZdr.Gate.Proof.Sub.CryptoLate.LateSetupOn
import ProvableZdr.Gate.Contracts.Receive.MainStackLoad
import ProvableZdr.Gate.Census.OnlyStartMain
import ProvableZdr.Gate.Proof.Skeleton.Pid1Frames
import ProvableZdr.Gate.Contracts.CallSetup.LoadDispatchCensus
import ProvableZdr.Gate.Contracts.CallSetup.PointWordCallers
import ProvableZdr.Gate.Contracts.CallSetup.PublicPointer

/-! # A valid session scalar at the ECDH call

`agreement_scalar`: at the ECDH CALL 0x402288 the 32 bytes at 0x451040 are a
valid P-256 secret key. They are LOAD's entry key (`sk` of the received draws),
carried along LOAD's caller and arm (`load_arm_scalar`, `band_scalar`).

The `_of_valid` caller lemmas are `ecdh_callers_at_of_copies` and
`public_callers_at_of_copies` with the scalar stated directly. -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser CallSetup ProvableZdr.Gate.Proof.Crypto

/-- RSP at LOAD's caller CALL 0x400fce is the main frame's. -/
theorem load_call_rsp {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400fce) : s.regValue .rsp = 0x44bfa0 :=
  Receive.gateMain_body_rsp Coverage.gateTransferCoverage_local
    (Census.pid1OnlyStartEntersMain_of_coverage Coverage.gateTransferCoverage_local
      Receive.pid1VisibleKept_closed reached_machineInv)
    Pid1Phase.reply Pid1Phase.resume ZdrInstance.pid1LiveFramesOwn ZdrInstance.pid1RetAlignedOwn
    Receive.pid1VisibleKept_closed reached_machineInv inv sel
    (by rw [pc]; unfold Receive.MainRows.InMainBody; decide)

theorem agreement_scalar (transfers : GateTransferCoverage) (sb : Census.SwitchBounds)
    (handlers : Census.Pid1HandlerPremises)
    (frames : ∀ {h s w}, Invariant installed h s w → Census.FramesAt h)
    (keyAt : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400fb8 →
      ∃ key, key.size = 32 ∧ bytesAt s 0x451040 key ∧ sk (rxAt installed h) = some key)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x402288) :
    ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk := by
  have copy {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
      (pc : s.RIP = 0x400fb8) : ScalarValid s := by
    obtain ⟨key,size,bytes,found⟩ := keyAt inv sel pc
    exact ⟨key,(sk_valid found).1,size,bytes⟩
  have entry {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
      (pc : s.RIP = 0x401dcc) : ScalarValid s :=
    load_arm_scalar transfers reached_machineInv Receive.pid1VisibleKept_closed sb
      (Receive.loadArrivalBounded_of_switch reached_machineInv sb) load_call_rsp copy inv sel pc
  exact (band_scalar reached_machineInv transfers sb handlers frames entry h.length (Nat.le_refl _) inv _
    (Control.activeContext sel.1 sel.2) (by change loadBand s.RIP; rw [pc]; decide)).2

/-! ### Caller lemmas with the scalar stated directly -/

theorem ecdh_callers_at_of_valid {h} (coverage : GateTransferCoverage) (session : AgreementSessionOn h)
    (decoder : AtCall sec1Op) (image : ImageCertificate .p256)
    (copies : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402288 →
      s.RFLAGS.DF = 0 ∧ (∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk) ∧
        CopiedPeer h s) : EcdhCallersAt h := by
  intro s w inv sel pc
  exact ecdh_callers_at_on (coverage.prior inv) session (decoder.onHistory h) image copies inv sel pc

theorem public_callers_at_of_valid {h} (coverage : GateTransferCoverage) (session : PublicSessionScalarOn h)
    (scalar : AtCall secretOp) (image : ImageCertificate .p256)
    (first : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40191a →
      s.RFLAGS.DF = 0 ∧ Control.frameWord s 0x447aa0 0x447a50 ∧ CopiedScalar h s 0x447a50)
    (second : ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402647 →
      s.RFLAGS.DF = 0 ∧ ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk) :
    PublicKeyCallersAt h := by
  intro s w inv sel sites
  exact public_callers_at_on (coverage.prior inv) session scalar image first second inv sel sites

/-- `GateContract.callSetup_publicKey_of` with the second scalar stated directly. -/
theorem callSetup_publicKey_of_valid (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (scalar : AtCall secretOp) (image : ImageCertificate .p256)
    (session : PublicSessionScalar)
    (first : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40191a →
      CopiedScalar h s 0x447a50)
    (second : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402647 →
      ∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk) : Setup publicOp :=
  callSetup_publicKey_of_callers (fun {_} => public_callers_at_of_valid cover (fun _ => session)
    scalar image
    (fun inv selected pc => ⟨(rmi inv).pid1Ctx.df selected, first_public_pointer cover inv selected pc,
      first inv selected pc⟩)
    (fun inv selected pc => ⟨(rmi inv).pid1Ctx.df selected, second inv selected pc⟩))

/-- `GateContract.callSetup_ecdh_of` with the scalar stated directly. -/
theorem callSetup_ecdh_of_valid (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (image : ImageCertificate .p256) (session : AgreementSession)
    (decoder : AtCall sec1Op)
    (copies : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402288 →
      (∃ sk, (Hpke.publicKey sk).isSome ∧ sk.size = 32 ∧ bytesAt s 0x451040 sk) ∧ CopiedPeer h s) :
    Setup ecdhOp :=
  callSetup_ecdh_of_callers (fun {_} => ecdh_callers_at_of_valid cover (fun _ => session) decoder image
    (fun inv selected pc => ⟨(rmi inv).pid1Ctx.df selected, copies inv selected pc⟩))

end ProvableZdr.Gate.Proof.Sub.CryptoLate
