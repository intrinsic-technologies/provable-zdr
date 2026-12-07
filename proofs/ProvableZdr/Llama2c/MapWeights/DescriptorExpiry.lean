import ProvableZdr.Llama2c.MapWeights.EmbeddingExpiry
import ProvableZdr.Llama2c.MapWeights.ClassifierSite

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- A timer expiry retains every byte read by a carried content predicate. -/
theorem Built.afterTimers {p g sealed offsets C m k} (h : Built p g sealed offsets C m)
    (times : TimersExpired m k) : Built p g sealed offsets C k := by
  obtain ⟨sub,F,facts,old⟩ := h
  refine ⟨sub,F,facts.keep ?_,old⟩
  intro x _ i _
  have same := congrArg (fun store => memByte store (x.1+BitVec.ofNat 64 i)) (timers_rest times)
  exact same

theorem AtQuery.afterTimers {p tok emb H v m k} (h : AtQuery p tok emb H v m)
    (times : TimersExpired m k) : AtQuery p tok emb H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one}

theorem AtKey.afterTimers {p g C qd H v m k} (h : AtKey p g C qd H v m)
    (times : TimersExpired m k) : AtKey p g C qd H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one, built := h.built.afterTimers one}

theorem AtValue.afterTimers {p g C kd H v m k} (h : AtValue p g C kd H v m)
    (times : TimersExpired m k) : AtValue p g C kd H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one, built := h.built.afterTimers one}

theorem AtAttn.afterTimers {p g C vd H v m k} (h : AtAttn p g C vd H v m)
    (times : TimersExpired m k) : AtAttn p g C vd H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one, built := h.built.afterTimers one}

theorem AtGate.afterTimers {p g C ad H v m k} (h : AtGate p g C ad H v m)
    (times : TimersExpired m k) : AtGate p g C ad H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one, built := h.built.afterTimers one}

theorem AtDown.afterTimers {p g C gd H v m k} (h : AtDown p g C gd H v m)
    (times : TimersExpired m k) : AtDown p g C gd H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one, built := h.built.afterTimers one}

theorem AtUp.afterTimers {p g C dd H v m k} (h : AtUp p g C dd H v m)
    (times : TimersExpired m k) : AtUp p g C dd H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one, built := h.built.afterTimers one}

theorem AtCls.afterTimers {p g C ud H v m k} (h : AtCls p g C ud H v m)
    (times : TimersExpired m k) : AtCls p g C ud H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one, built := h.built.afterTimers one}

theorem AtClassifier.afterTimers {p g C ud H v m k} (h : AtClassifier p g C ud H v m)
    (times : TimersExpired m k) : AtClassifier p g C ud H v k := by
  induction times with
  | refl => exact h
  | expire tm found target armed _ ih =>
    apply ih
    have one := (TimersExpired.refl _).appendExpiry tm found target armed
    exact {h with live := h.live.afterTimers one, built := h.built.afterTimers one}

theorem FinalAt.afterTimers {p g C o J k} (h : FinalAt p g C o J) (times : TimersExpired o.store k) :
    FinalAt p g C {o with store := k} J :=
  ⟨h.live.afterTimers times,h.built.afterTimers times,h.grants,h.abi,h.df⟩

end ProvableZdr.Llama2c.MapWeights
