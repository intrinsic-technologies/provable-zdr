import ProvableZdr.Gate.Proof.Sub.KfSigkill.CryptoRegsParts

/-! # `r8` at `gcm_seal`'s CALL

`CryptoRegs.SealR8For` takes the value of `r15` at `0x403aaa` as its premise.
The short path enters `cleanup` with the reply buffer pointer `0x5510f1` and restores
`r15` with the pop at `0x400506`. The long path reloads the pointer from `rsp + 0x1c8`
at `0x405d70`. The paths meet at `0x403a69`. The register table covers the earlier
branches at `0x40379f` and `0x4037ad`; the spill table covers the long-path reload.

From `0x403aaa`:
* `r15_403ae9` keeps `r15` up to `mov %r15,%r8` at `0x403ae9`;
* `r8_40659f` keeps `r8` across the CALL `0x403af3` into `gcm_seal` (its only caller) up to
  `0x40659c`, the predecessor of `gcm_seal`'s CALL `0x40659f`;
* the last step is taken by hand (`CryptoSteps.ctx_of_pred`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill.CryptoSeal
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86Proofs CallSetup Census Sub.Kept CryptoSteps CryptoRegs

variable {F : List Edge → KernelState → Prop} [CryptoHistory F]

/-- The reply buffer pointer in `r15` after the two restore paths meet. -/
def SealR15For (F : List Edge → KernelState → Prop) : Prop :=
  ∀ {h s w}, Invariant installed h s w → F h s → Control.selected s →
    s.RIP = 0x403aaa → s.regValue .r15 = 0x5510f1

def r15_403ae9 : Row where
  anchors := [Span.at 0x403aaa]
  live := [⟨0x403ab1, 0x403ae9, []⟩]
  regs := [.r15]

def r8_40659f : Row where
  anchors := [Span.at 0x403ae9]
  live := [⟨0x403aec, 0x403af3, []⟩, ⟨0x406580, 0x40659c, []⟩]
  regs := [.r8]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r15_403ae9_closed : r15_403ae9.closed = true := by decide +kernel
theorem r8_40659f_closed : r8_40659f.closed = true := by decide +kernel

theorem keep_403aaa_r15 {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (ip : s.RIP = 0x403aaa) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r15 = s.regValue .r15 :=
  (F4011a0P10.row403aaa.step m sel ip run).1.agrees.agree (.reg 15)
    (by simp [F4011a0P10.row403aaa, FastEffectSite.ofLocated]) rfl

theorem v_r15_403ae9 (r15 : SealR15For F) {h s w} (inv : Invariant installed h s w)
    (src : F h s) (sel : Control.selected s)
    (on : ∃ p ∈ r15_403ae9.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r15 = 0x5510f1 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r15_403ae9 0x403aaa .r15 r15_403ae9_closed rfl rfl rfl rfl rfl
      (by simp [r15_403ae9]) inv src sel on
  have ip0 : e0.before.RIP = 0x403aaa := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, keep_403aaa_r15 m0 sel0 ip0 st]
  exact r15 inv0 src0 sel0 ip0

theorem v_r8_40659f (r15 : SealR15For F) {h s w} (inv : Invariant installed h s w)
    (src : F h s) (sel : Control.selected s)
    (on : ∃ p ∈ r8_40659f.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .r8 = 0x5510f1 := by
  obtain ⟨h0, e0, rest, c, i, hEq, inv0, src0, st, sel0, ipN, hv, -⟩ :=
    since_anchor r8_40659f 0x403ae9 .r8 r8_40659f_closed rfl rfl rfl rfl rfl
      (by simp [r8_40659f]) inv src sel on
  have ip0 : e0.before.RIP = 0x403ae9 := BitVec.eq_of_toNat_eq ipN
  have m0 := inv0.endpoint.refined.machine
  rw [hv, val_403ae9 m0 sel0 ip0 st]
  exact v_r15_403ae9 r15 inv0 src0 sel0
    (on_of_ip (lo := 0x403ab1) (hi := 0x403ae9) (by simp [r15_403ae9]) ip0 (by decide) (by decide))

/-- `CryptoRegs.SealR8For` from `r15` at `0x403aaa`. -/
theorem sealR8_of (r15 : SealR15For F) : SealR8For F := by
  intro h s w inv src sel ip
  obtain ⟨h1, e1, mid, c1, i1, hEq1, inv1, src1, dec1, st1, sel1, ip1, cap⟩ :=
    ctx_of_pred inv src sel ip path_40659f (by decide +kernel) (by decide)
  have m1 := inv1.endpoint.refined.machine
  have capE := cap (sel_40659c m1 sel1 ip1 st1)
  have e_r8 : s.regValue .r8 = e1.after.regValue .r8 := congrArg (fun c => c.get .r8) capE
  rw [keep_40659c_r8 m1 sel1 ip1 st1] at e_r8
  have f_r8 := v_r8_40659f r15 inv1 src1 sel1
    (on_of_ip (lo := 0x406580) (hi := 0x40659c) (by simp [r8_40659f]) ip1 (by decide) (by decide))
  rw [e_r8, f_r8]
  rfl

end ProvableZdr.Gate.Proof.KfSigkill.CryptoSeal
