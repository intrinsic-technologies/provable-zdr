import ProvableZdr.Gate.Contracts.CallSetup.PointFrame
import ProvableZdr.Gate.Proof.Crypto.P256Model
import P256.Proofs.EcdhWrapper.Model

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser Crypto X86 Prelude P256.Spec.Program.Routines Standards.SECG.ECC
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- These are the saved session scalar and the point accepted by the previous
SEC 1 call, at the two addresses in the LOAD agreement descriptors. -/
def EcdhCallersAt (h : List Edge) : Prop := ∀ {s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x402288 →
    PointPrefix .agreement h s ∧ PointDescriptors .agreement s ∧
      ∃ sk enc, sk.size = 32 ∧ enc.size = 65 ∧ bytesAt s 0x451040 sk ∧ bytesAt s 0x447a50 enc ∧
        (Hpke.publicKey sk).isSome ∧ (Points.decodePublicKey Hpke.domain (fun _ => none) enc).isSome

def EcdhCallers : Prop := ∀ {h}, EcdhCallersAt h

private theorem ecdh_arguments {sk enc : ByteArray} (good : (Hpke.dh sk enc).isSome) :
    ecdhDiffieHellman.arguments #[sk,enc] = true := by
  obtain ⟨data,result⟩ := Option.isSome_iff_exists.mp good
  have guardOk : (enc.size == 65 && enc.data[0]? == some 4) = true := by
    by_cases h : (enc.size == 65 && enc.data[0]? == some 4) = true
    · exact h
    · simp [Hpke.dh,h,guard,failure] at result
  obtain ⟨sz,tag⟩ := Bool.and_eq_true_iff.mp guardOk
  have size : enc.size = 65 := beq_iff_eq.mp sz
  have dh : (Points.decodePublicKey Hpke.domain (fun _ => none) enc).bind
      (Keys.sharedSecret Hpke.domain sk) = some data := by
    simpa only [Hpke.dh,guardOk,guard,↓reduceIte,pure,bind,Option.bind,Pure.pure] using result
  obtain ⟨point,decoded,shared⟩ := Option.bind_eq_some_iff.mp dh
  have secret : P256.Spec.Arith.isNonZeroScalar sk = true := by
    change (Keys.decodeSecret Hpke.domain sk).isSome = true
    cases hd : Keys.decodeSecret Hpke.domain sk with
    | none => simp [Keys.sharedSecret,hd] at shared
    | some _ => rfl
  have ok : (P256.Spec.Keys.publicKeyFromSec1 #[enc]).isSome := by rw [sec1Model enc size,decoded]; rfl
  have affine : P256.Spec.Points.isAffineEncoding enc = true := by
    rw [P256.Proofs.Sec1.publicKeyFromSec1_eq] at ok
    cases d : P256.Spec.Points.decodePoint enc with
    | none => simp [P256.Spec.Points.decodePublicKey,d] at ok
    | some pt => simp [P256.Spec.Points.isAffineEncoding,d]
  simpa [ecdhDiffieHellman,P256.Spec.Functions.ecdhDiffieHellmanArguments,P256.Spec.Arith.slices,secret,affine]

theorem callSetup_ecdh_at_of_callers {h} (callers : EcdhCallersAt h) : SetupAt ecdhOp h := by
  intro e ret w _ inv sites call ip
  have pc : e.before.RIP.toNat = PointSite.agreement.pc := by simpa [ecdhOp,PointSite.pc] using sites
  obtain ⟨history,desc,sk,enc,skSize,encSize,skRead,encRead,pk,accepted⟩ :=
    callers inv (active call) (BitVec.toNat_inj.mp pc)
  have m := inv.endpoint.refined.machine
  have regs := history.registers inv call
  have heap := (desc.after m call pc).1
  refine ⟨trivial,⟨(sk,enc),ecdh_observed (point_slice m call pc desc regs ⟨0,by decide⟩ skSize skRead)
    (point_slice m call pc desc regs ⟨1,by decide⟩ encSize encRead) regs.count regs.capacity heap pk accepted⟩,?_⟩
  intro a obs
  obtain ⟨⟨count,seen,_,_⟩,valid⟩ := obs
  have n := P256.Proofs.EcdhWrapper.diffieHellman_size #[a.1,a.2]
  exact point_valid m call pc ip desc regs [a.1,a.2] count seen (ecdh_arguments valid)
    (by change 8+(P256.Spec.Ecdh.diffieHellman #[a.1,a.2]).size ≤ 73; omega)
    (fun _ => by change 8+(P256.Spec.Ecdh.diffieHellman #[a.1,a.2]).size = 40; omega)

theorem callSetup_ecdh_of_callers (callers : EcdhCallers) : Setup ecdhOp :=
  fun {_} => callSetup_ecdh_at_of_callers callers

end ProvableZdr.Gate.Proof.CallSetup
