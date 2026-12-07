import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser CallSetup Sub.Kept

/-- Information read by the crypto register rows, at the current state and at their anchors. -/
class CryptoHistory (F : List Edge → KernelState → Prop) : Prop where
  parts : ∀ {h s}, F h s → Parts h s
  earlier : ∀ {h s pre x tail}, F h s → h = pre ++ x :: tail → F pre x.before
  transfers : ∀ {h s}, F h s → PriorTransfers h

structure CryptoParts (h : List Edge) (s : KernelState) : Prop where
  current : Parts h s
  past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before
  transfers : PriorTransfers h

instance : CryptoHistory CryptoParts where
  parts := CryptoParts.current
  earlier {h s h0 edge suffix} src eq := by
    refine ⟨src.past eq, ?_, ?_⟩
    · intro pre x tail cut
      exact src.past (pre := pre) (x := x) (tail := tail ++ edge :: suffix)
        (by rw [eq, cut]; simp)
    · intro pre x tail cut
      exact src.transfers (pre := pre) (e := x) (post := tail ++ edge :: suffix)
        (by rw [eq, cut]; simp)
  transfers := CryptoParts.transfers

variable {F : List Edge → KernelState → Prop} [CryptoHistory F]

theorem CryptoHistory.past {h s} (src : F h s) {pre x tail} (cut : h = pre ++ x :: tail) :
    Parts pre x.before := CryptoHistory.parts (CryptoHistory.earlier src cut)

theorem CryptoHistory.machines {h s} (src : F h s) : ∀ e ∈ h, MachineInv e.before := by
  intro e member
  obtain ⟨pre, tail, cut⟩ := List.append_of_mem member
  exact (CryptoHistory.past src cut).machine

end ProvableZdr.Gate.Proof.KfSigkill
