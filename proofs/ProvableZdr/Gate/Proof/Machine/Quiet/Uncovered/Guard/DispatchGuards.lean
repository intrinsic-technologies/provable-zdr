import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.Writable
import ProvableZdr.Gate.Proof.Sub.Kept.Engine
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Census.Rows.F4011a0P08

/-! # The two `call r12` sites of `gate_phase`

`gate_phase` loads `r12 = f_4067f0` (memcpy) with `lea` at `0x40341a` and calls it through `r12`
at `0x40342c` and, after that call returns, at `0x403444`. `r12Row` is a kept-since row: anchor
the `lea`, live `0x403421`–`0x40342c`, memcpy under the first CALL, and `0x40342f`–`0x403444`;
no live instruction assigns `r12`. It is carried to the successor `u` by the engine's own step
(`Sub.Kept.track_step` from `RunAfter.inv` and the source facts), and the anchor's census effect
gives the value. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs Census Census.Prov
open Sub.Kept

/-- `r12` from the `lea` at `0x40341a` to the second `call r12`. -/
def r12Row : Row where
  anchors := [Span.at 0x40341a]
  live := [⟨0x403421, 0x40342c, []⟩, ⟨0x4067f0, 0x40681e, [0x40342c]⟩, ⟨0x40342f, 0x403444, []⟩]
  regs := [.r12]

set_option maxRecDepth 65536 in
theorem r12_closed : r12Row.closed = true := by decide +kernel

/-- The `lea` at `0x40341a` sets `r12` to memcpy. -/
theorem r12_anchor {h s i u es} (m : Control.MachineControl h s) (sel : Control.selected s)
    (at_ : s.RIP = 0x40341a) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = 0x4067f0 := by
  have eff := (Census.F4011a0P08.row40341a.step m sel at_ step).1
  have w : (Operand.reg 12 : Operand 64).read u =
      (AddrMode.rip (Img.place_f_4011a0.rel32 Img.Fn.f_4011a0.code 40)).addr (attemptState s i.bits)
        (0x40341a + BitVec.ofNat 64 (leaLen (.rip (Img.place_f_4011a0.rel32 Img.Fn.f_4011a0.code 40)))) :=
    eff.writes
  simp only [AddrMode.addr] at w
  change (Operand.reg 12 : Operand 64).read u = _
  rw [w]
  decide +kernel

private theorem capture_r12 (s : KernelState) :
    (ThreadContext.capture s).get .r12 = s.regValue .r12 := rfl

private theorem r12_checked : Checked r12Row (fun _ _ => True) :=
  ⟨r12_closed, fun _ m => by simp [r12Row] at m, .inl rfl, fun _ m => by simp [r12Row] at m,
    fun _ _ => trivial⟩

namespace RunAfter

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}

/-- `r12 = f_4067f0` at a successor on a live span of `r12Row`. -/
theorem r12Memcpy (r : RunAfter h s w i u) {p : Span} (pmem : p ∈ r12Row.live)
    (on : onSpan (h ++ [⟨s, .run i, u, []⟩]) (ThreadContext.capture u) p) :
    u.regValue .r12 = 0x4067f0 := by
  have ck := r12_checked
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := past_of_src r.src
  have old := track_of_parts ck h.length (Nat.le_refl _) trivial r.inv past
  have new := track_step ck trivial r.inv (parts_of_src r.src) past old r.step
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec0, sel0, anch0, regs0, _⟩ :=
    new.holds _ (here_capture r.after) ⟨p, pmem, on⟩
  rw [← capture_r12, regs0 .r12 (by simp [r12Row])]
  have at_ : e0.before.RIP = 0x40341a := by
    rcases anch0 with ⟨_, a, amem, lo, hi, _⟩ | ⟨a, amem, _⟩
    · simp only [r12Row, List.mem_cons, List.mem_nil_iff, or_false] at amem
      subst amem
      exact PhaseSrc.pc_of_at rfl rfl lo hi
    · simp [r12Row] at amem
  have step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events := by
    rcases List.eq_nil_or_concat rest with rfl | ⟨pre, x, hr⟩
    · obtain ⟨_, last⟩ := List.append_inj' eq rfl
      simp only [List.cons.injEq, and_true] at last
      subst last
      simp only [Decision.run.injEq] at dec0
      subst dec0
      exact r.step
    · rw [List.concat_eq_append] at hr
      subst hr
      have eq' : h ++ [⟨s, .run i, u, []⟩] = (h0 ++ e0 :: pre) ++ [x] := by rw [eq]; simp
      obtain ⟨hEq, _⟩ := List.append_inj' eq' rfl
      exact PhaseSrc.anchor_step r.inv hEq dec0
  exact r12_anchor inv0.endpoint.refined.machine sel0 at_ step0

end RunAfter

/-- `call r12` with `r12 = tgt` below the user limit, the push into the gate BSS. -/
theorem callR12_guard {p ret tgt : BitVec 64} {st : KernelState} (hrip : st.RIP = p)
    (val : (Operand.reg 12 : Operand 64).read st = tgt)
    (low : tgt.toNat < LinuxUserProofs.Memory.userLimit)
    (W : Writable Img.code st.external (pushAddr st) 8) :
    X86Proofs.Lift.Guard Img.code
      (X86Proofs.Lift.GoesTo
        (ForAllInputs (DataCallPre p (fun s => (Operand.reg 12 : Operand 64).read s)))
        (callEffect (fun s => (Operand.reg 12 : Operand 64).read s) ret) tgt)
      (callEffect (fun s => (Operand.reg 12 : Operand 64).read s) ret) st st.external := by
  refine ⟨⟨(forAllInputs_dataCallPre hrip).2 ⟨⟨W.1, W.2.1⟩, val ▸ low⟩, val⟩, ?_⟩
  exact (writesOk_store_iff (by simp only [callEffect, pushEffect_components]; rfl)).2 W.2.2

/-- The eight bytes below the stack pointer of a CALL lie in the gate BSS (as
`IndirectDispatch.push_writable`). -/
private theorem push_bss {pc : BitVec 64} {st : KernelState} (f : Facts pc st)
    (fits : decide (0x408008 ≤ (Sub.Pid1Stack.rspIn pc.toNat).1 ∧
      (Sub.Pid1Stack.rspIn pc.toNat).2 ≤ 0x554728) = true) :
    Writable Img.code st.external (pushAddr st) 8 := by
  have b := f.rsp
  have ok := of_decide_eq_true fits
  have e : (pushAddr st).toNat = (st.regValue .rsp).toNat - 8 := by
    change (st.regValue .rsp - 8).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  exact f.write (pushAddr st) 8 (by omega) (by omega)

/-- `call r12` at `p`, on the live span `[lo, hi]` of `r12Row`. -/
private theorem callR12At {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {ret tgt : BitVec 64}
    {lo hi : Nat} (span : (⟨lo, hi, []⟩ : Span) ∈ r12Row.live)
    (at_ : decide (lo ≤ p.toNat ∧ p.toNat ≤ hi) = true)
    (tgtEq : (0x4067f0 : BitVec 64) = tgt)
    (fits : decide (0x408008 ≤ (Sub.Pid1Stack.rspIn p.toNat).1 ∧
      (Sub.Pid1Stack.rspIn p.toNat).2 ≤ 0x554728) = true) :
    X86Proofs.Lift.Guard Img.code
      (X86Proofs.Lift.GoesTo
        (ForAllInputs (DataCallPre p (fun s => (Operand.reg 12 : Operand 64).read s)))
        (callEffect (fun s => (Operand.reg 12 : Operand 64).read s) ret) tgt)
      (callEffect (fun s => (Operand.reg 12 : Operand 64).read s) ret) (attemptState t k.bits)
      (attemptState t k.bits).external := by
  have ok := of_decide_eq_true at_
  have pn : u.RIP.toNat = p.toNat := by rw [rip]
  have v := r.r12Memcpy span
    ⟨by change lo ≤ u.RIP.toNat; omega, by change u.RIP.toNat ≤ hi; omega, List.nil_prefix⟩
  have facts := r.facts frame k
  rw [rip] at facts
  have same : (Operand.reg 12 : Operand 64).read (attemptState t k.bits) = u.regValue .r12 :=
    frame.regValue .r12
  refine callR12_guard facts.rip (same.trans (v.trans tgtEq)) ?_ (push_bss facts fits)
  rw [← tgtEq]
  decide

private theorem loc_40342c : Control.locate 0x40342c = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 155, 1325, Img.Fn.f_4011a0.b155 Img.place_f_4011a0⟩ := by
  kernel_rfl

private theorem loc_403444 : Control.locate 0x403444 = some
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 156, 1329, Img.Fn.f_4011a0.b156 Img.place_f_4011a0⟩ := by
  kernel_rfl

/-- `call r12` at `0x40342c`: `r12 = f_4067f0` from the `lea` at `0x40341a`. -/
theorem callR12Guard_40342c : ResidueGuard 0x40342c :=
  residue_at (p := 0x40342c) rfl loc_40342c fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b155
    exact callR12At r rip frame k (lo := 0x403421) (hi := 0x40342c) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

/-- `call r12` at `0x403444`: `r12 = f_4067f0`, kept across the memcpy call at `0x40342c`. -/
theorem callR12Guard_403444 : ResidueGuard 0x403444 :=
  residue_at (p := 0x403444) rfl loc_403444 fun r rip t frame k => by
    residue_block Img.Fn.f_4011a0.b156
    exact callR12At r rip frame k (lo := 0x40342f) (hi := 0x403444) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel)

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
