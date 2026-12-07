import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.TakeSteps

/-! # `Dec::take` (`0x406010`): the function contract

`takeLegF`: `TakeLeg` (`Contracts.lean`) with the statement fixes, from `leg_core`.

* The arguments (`TOk`, `TakeSteps.lean`) are exact (`rdi.toNat = o`, `rsi.toNat = d`), with
  `pos ≤ raw.size`, `n ≤ 8`, the output `[o, o+0x10)` and `Dec` `[d, d+0x20)` inside PID 1's BSS
  (`0x408000 ≤ o, d`, `… ≤ 0x554728`), `rsp ≤ d, b`, and the output, `Dec` and the reply
  pairwise apart.
* The frame (`TFrame … 8`) is the contract's `Frame` with the stack window `[rsp - 8, rsp)`, the
  CALL's return slot (`TFrame.frame` gives `Frame`, window `0x1000`).
* The conclusion is the contract's: the slice and `Dec.pos = pos + n`, or `None` (word `0` at `o`).

The CALL edge is `take_enter`, the RET `take_exit`, one body step `take_step` (`TakeSteps.lean`). -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Take
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess X86.Helpers CallSetup
open ProvableZdr.Gate.Proof.AttestEnc CryptoBridge

/-- `Frame` with the stack window `[rsp - k, rsp)`. -/
def TFrame (s u : KernelState) (o n d k : Nat) : Prop :=
  ∀ a, ¬ (o ≤ a ∧ a < o + n) → ¬ (d + 0x10 ≤ a ∧ a < d + 0x18) →
    ¬ ((s.regValue .rsp).toNat - k ≤ a ∧ a < (s.regValue .rsp).toNat) →
    Control.gateByte u a = Control.gateByte s a

/-- What `take` gives at its RET, for every argument tuple of the CALL. -/
def TakeR (s u : KernelState) : Prop :=
  ∀ o d b raw pos n, TOk s o d b raw pos n →
    TFrame s u o 0x10 d 8 ∧
    ((pos + n ≤ raw.size ∧ wordAt u o (b + pos) ∧ wordAt u (o + 8) n ∧
        DecAt u d b raw (pos + n)) ∨ wordAt u o 0)

/-- **The CALL edge** into `take`: the body fact at `0x406010`. -/
theorem take_enter {h c j} {e : Edge} (inv : Invariant installed h e.before c)
    (sel : Control.selected e.before) (site : e.before.RIP.toNat ∈ [0x405f35, 0x405f6f, 0x405fa8])
    (st : Engine.step P e.before (.run j) = .next e.after e.events) :
    Control.selected e.after ∧ TBody e.before (snap e.after) := by
  have m := inv.endpoint.refined.machine
  have common : ∀ pc : BitVec 64, e.before.RIP = pc → gateCallLength pc.toNat = some 5 →
      relativeBranchAt pc.toNat = some 0x406010 →
      (∀ r, r ∉ [X86.Syntax.Reg.rsp] → e.after.regValue r = e.before.regValue r) →
      (∀ a, ¬ Slot e.before a → Control.gateByte e.after a = Control.gateByte e.before a) →
      Control.selected e.after ∧ TBody e.before (snap e.after) := by
    intro pc ip direct target regs wr
    obtain ⟨_, _, selU, rip, _⟩ := Receive.direct_call_exec m sel (by rw [ip]; exact direct)
      (by rw [ip]; exact target) st
    exact ⟨selU, .p10, rip, keepRegs regs (by decide) (fun _ _ => rfl),
      fun _ => keep3 regs (by decide) (by decide) (by decide) ⟨rfl, rfl, rfl⟩,
      fun _ _ _ _ _ _ _ a ns => wr a ns⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with pc | pc | pc
  · have ip : e.before.RIP = 0x405f35 := BitVec.eq_of_toNat_eq pc
    exact common _ ip (by decide +kernel) (by decide +kernel)
      (Sub.Kept.regSpec_call (pc := 0x405f35) (by decide +kernel) inv sel pc st)
      (WriteCensus.W405e70.write405f35 inv sel ip st).1
  · have ip : e.before.RIP = 0x405f6f := BitVec.eq_of_toNat_eq pc
    exact common _ ip (by decide +kernel) (by decide +kernel)
      (Sub.Kept.regSpec_call (pc := 0x405f6f) (by decide +kernel) inv sel pc st)
      (WriteCensus.W405e70.write405f6f inv sel ip st).1
  · have ip : e.before.RIP = 0x405fa8 := BitVec.eq_of_toNat_eq pc
    exact common _ ip (by decide +kernel) (by decide +kernel)
      (Sub.Kept.regSpec_call (pc := 0x405fa8) (by decide +kernel) inv sel pc st)
      (WriteCensus.W405e70.write405fa8 inv sel ip st).1

/-- **The RET** of `take`: the contract, from the body fact at `0x40602e` or `0x40604a`. The RET
changes no byte (`u.external = t.external`). -/
theorem take_exit {s : KernelState} {h t w u} (inv : Invariant installed h t w)
    (sel : Control.selected t) (body : TBody s (snap t)) (ret : t.RIP.toNat ∈ takeRets)
    (ext : u.external = t.external) : TakeR s u := by
  have m := inv.endpoint.refined.machine
  obtain ⟨p, rip, _, _, hold⟩ := body
  intro o d b raw pos n ok
  have tu : ∀ a, Control.gateByte u a = Control.gateByte t a := gateByte_of_ext ext
  have frame : (∀ a, ¬ Slot s a → ¬ InO o a → ¬ InP d a →
      Control.gateByte t a = Control.gateByte s a) → TFrame s u o 0x10 d 8 := by
    intro mem a no np nw
    rw [tu]
    by_cases sl : Slot s a
    · rcases slot_window (k := 8) (by decide) sl with win | high
      · exact (nw win).elim
      · rw [gateByte_high t high, gateByte_high s high]
    · exact mem a sl no np
  cases p
  case p2e =>
    obtain ⟨mo, w0⟩ := hold o d b raw pos n ok
    exact ⟨frame fun a sl no _ => mo a sl no,
      .inr (bytesAt_of_ext ext (word_of_attest m sel (n := 0) (by decide) w0))⟩
  case p4a =>
    obtain ⟨m2, wPos, wO, wN, le⟩ := hold o d b raw pos n ok
    have oHi := ok.oHi
    have dHi := ok.dHi
    have bHi := ok.bHi
    have spD := ok.spD
    have spB := ok.spB
    have od := ok.od
    have bo := ok.bo
    have bd := ok.bd
    have small := ok.small
    obtain ⟨wb, wl, _, z, raw0⟩ := ok.dec
    refine ⟨frame m2, .inl ⟨le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact bytesAt_of_ext ext (word_of_attest m sel (by omega) wO)
    · exact bytesAt_of_ext ext (word_of_attest m sel (by omega) wN)
    · exact bytesAt_of_ext ext (word_of_same m sel wb fun j hj =>
        m2 _ (not_slot (by omega) (by omega)) (by unfold InO; omega) (by unfold InP; omega))
    · exact bytesAt_of_ext ext (word_of_same m sel wl fun j hj =>
        m2 _ (not_slot (by omega) (by omega)) (by unfold InO; omega) (by unfold InP; omega))
    · exact bytesAt_of_ext ext (word_of_attest m sel (by omega) wPos)
    · rw [tu]
      exact (m2 _ (not_slot (by omega) (by omega)) (by unfold InO; omega) (by unfold InP; omega)).trans z
    · exact bytesAt_of_ext ext (bytesAt_of_same m sel raw0 fun j hj =>
        m2 _ (not_slot (by omega) (by omega)) (by unfold InO; omega) (by unfold InP; omega))
  all_goals
    have e : t.RIP = _ := rip
    rw [e] at ret
    exact absurd ret (by decide)

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.Take
