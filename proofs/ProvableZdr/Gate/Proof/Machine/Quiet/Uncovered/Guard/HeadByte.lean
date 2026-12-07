import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.HeadLoads
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.IndexLoop
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.DecodedProvenance
import ProvableZdr.Gate.Proof.Sub.Port.AttestEncoderHead
import ProvableZdr.Gate.Proof.Sub.Port.JumpExact

/-! # The header-byte loads of `Dec::head`

`Dec::head` (`0x405e70`) reads the byte `buf[pos]` at `0x405e8d` and, for a one-byte
argument, `buf[pos + 1]` at `0x405eff`. `buf = 0x44e040` and `len ≤ 0x3000` come from
`DecProv.decStruct`; `pos < len` (and `pos + 1 < len`) from the `cmp`/`jae` before
each load.
* `pos_lt_e8a`: at `0x405e8a`, `rcx < rax ≤ 0x3000` (the `jae` at `0x405e84` fell through).
* `after_e8a`: after `mov (%rsi),%rdx`, `rdx = 0x44e040`.
* `headR92`: from `lea 0x1(%rcx),%r9` (`0x405e92`), `rax`, `rcx`, `rdx`, `r9` are kept to
  the `jae` at `0x405efd`.
* `RunAfter.decByteLoad`: the guard of a byte load at `[rdx + rcx + d]`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Sub.Kept
/-! ## `pos < len ≤ 0x3000` at the header byte -/

theorem flags_of_scrub {a b : KernelState} (sa : Control.selected a) (sb : Control.selected b)
    (same : Control.scrubContext a = Control.scrubContext b) : a.RFLAGS = b.RFLAGS := by
  rw [Control.activeContext sa.1 sa.2, Control.activeContext sb.1 sb.2] at same
  exact congrArg ThreadContext.RFLAGS (Option.some.inj same)

theorem rip_of_scrub {a b : KernelState} (sa : Control.selected a) (sb : Control.selected b)
    (same : Control.scrubContext a = Control.scrubContext b) : a.RIP = b.RIP := by
  rw [Control.activeContext sa.1 sa.2, Control.activeContext sb.1 sb.2] at same
  exact congrArg ThreadContext.RIP (Option.some.inj same)

theorem jcc405e84 : (CallSetup.JumpForm.jcc32 3 0x94).check 0x405e84 = true := by decide +kernel
theorem jcc405efd : (CallSetup.JumpForm.jcc8 3 0x1f).check 0x405efd = true := by decide +kernel

def headRax : Row where
  anchors := [Span.at 0x405e79 []]
  live := [⟨0x405e7d, 0x405e81, []⟩]
  regs := [.rax]

set_option maxRecDepth 65536 in
theorem headRax_closed : headRax.closed = true := by kept_closed headRax

/-- `len ≤ 0x3000` in `rax` from `mov 0x8(%rsi),%rax` (`0x405e79`) to the `cmp`. -/
theorem rax_e81 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ headRax.live)
    (on : onSpan h (ThreadContext.capture st) p) : (st.regValue .rax).toNat ≤ 0x3000 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel headRax headRax_closed rfl rfl rfl rfl pmem on
  rw [regs .rax (by simp [headRax])]
  simp only [headRax, List.mem_singleton] at amem
  subst amem
  have pc0 : e0.before.RIP.toNat = 0x405e79 := anchor_pc rfl aon
  have ld : e0.after.regValue .rax =
      memLoad e0.before.external (e0.before.regValue .rsi + BitVec.ofNat 64 8) 64 :=
    (PhaseSrc.effectAt F405e70.row405e79 inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
  have rsi := rsi_dec_at inv0 src0 sel0 (p := ⟨0x405e70, 0x405ffd, []⟩) (by simp [decRsi])
    (onSpan_of (by omega) (by omega))
  have ds : _ ∧ _ := DecProv.decStruct inv0 src0 sel0 (by rw [pc0]; decide)
  have e8 : (0x447a50 : BitVec 64) + BitVec.ofNat 64 8 = 0x447a58 := by decide
  rw [ld, rsi, e8]
  exact ds.2

/-- At `mov (%rsi),%rdx` (`0x405e8a`): the `jae` at `0x405e84` fell through, so `pos < len`. -/
theorem pos_lt_e8a {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x405e8a) :
    (st.regValue .rcx).toNat < (st.regValue .rax).toNat ∧ (st.regValue .rax).toNat ≤ 0x3000 := by
  obtain ⟨preX, x, postX, wX, jX, eqX, invX, srcX, selX, ipX, stepX, sameX⟩ :=
    prev_one inv src sel (p := 0x405e84) ip
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext, gpr, dest⟩ := CallSetup.JumpForm.step_exact (.jcc32 3 0x94) invX.endpoint.refined.machine
    selX (by rw [ipX]; decide) (by rw [ipX]; decide) (by rw [ipX]; exact jcc405e84) stepX
  have selXA : Control.selected x.after := ⟨by rw [ext]; exact selX.1, by rw [ext]; exact selX.2⟩
  have ripA : x.after.RIP = 0x405e8a := (rip_of_scrub sel selXA sameX).symm.trans ip
  dsimp only at dest
  rw [ipX, ripA, AttestEnc.condHolds_3] at dest
  have cfX : (StatusFlags.ofRFLAGS x.before.RFLAGS).CF = true := by
    cases hc : (StatusFlags.ofRFLAGS x.before.RFLAGS).CF
    · rw [hc] at dest
      exact absurd dest (by decide)
    · rfl
  obtain ⟨preY, y, postY, wY, jY, eqY, invY, srcY, selY, ipY, stepY, sameY⟩ :=
    prev_one invX srcX selX (p := 0x405e81) ipX
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have selYA := PhaseSrc.selected_after F405e70.row405e81 invY selY stepY ipY
  have cf : (StatusFlags.ofRFLAGS y.after.RFLAGS).CF =
      (cmpSpec (y.before.regValue .rcx) (y.before.regValue .rax)).CF :=
    (PhaseSrc.effectAt F405e70.row405e81 invY selY stepY ipY).flags.1
  rw [← flags_of_scrub selX selYA sameY, cfX, AttestEnc.cmp_cf_eq] at cf
  have reg (r : X86.Syntax.Reg) (k : keepsAt r 0x405e81 = true) :
      st.regValue r = y.before.regValue r := by
    rw [regs_of_scrub sel selXA sameX r, AttestEnc.reg_of_gpr gpr r,
      regs_of_scrub selX selYA sameY r, keeps_step invY selY stepY (by rw [ipY]; exact k)]
  rw [reg .rcx (by decide +kernel), reg .rax (by decide +kernel)]
  exact ⟨of_decide_eq_true cf.symm, rax_e81 invY srcY selY (p := ⟨0x405e7d, 0x405e81, []⟩)
    (by simp [headRax]) (onSpan_of (by rw [ipY]; decide) (by rw [ipY]; decide))⟩

/-! ## `rdx = buf` after `0x405e8a` -/

/-- After `mov (%rsi),%rdx` (`0x405e8a`): `rdx = 0x44e040`, `rcx < rax ≤ 0x3000`. -/
theorem after_e8a {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP = 0x405e8a)
    (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = 0x44e040 ∧ (u.regValue .rcx).toNat < (u.regValue .rax).toNat ∧
      (u.regValue .rax).toNat ≤ 0x3000 := by
  have ld : u.regValue .rdx = memLoad s.external (s.regValue .rsi + BitVec.ofNat 64 0) 64 :=
    (PhaseSrc.effectAt F405e70.row405e8a inv sel step ip).writes
  have rsi := rsi_dec_at inv src sel (p := ⟨0x405e70, 0x405ffd, []⟩) (by simp [decRsi])
    (onSpan_of (by rw [ip]; decide) (by rw [ip]; decide))
  have ds : _ ∧ _ := DecProv.decStruct inv src sel (by rw [ip]; decide)
  have z : (0x447a50 : BitVec 64) + BitVec.ofNat 64 0 = 0x447a50 := by decide
  rw [ld, rsi, z, keeps_step inv sel step (reg := .rcx) (by rw [ip]; decide +kernel),
    keeps_step inv sel step (reg := .rax) (by rw [ip]; decide +kernel)]
  exact ⟨ds.1, pos_lt_e8a inv src sel ip⟩

/-- At `lea 0x1(%rcx),%r9` (`0x405e92`). -/
theorem at_e92 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x405e92) :
    st.regValue .rdx = 0x44e040 ∧ (st.regValue .rcx).toNat < (st.regValue .rax).toNat ∧
      (st.regValue .rax).toNat ≤ 0x3000 := by
  obtain ⟨preX, x, postX, wX, jX, eqX, invX, srcX, selX, ipX, stepX, sameX⟩ :=
    prev_one inv src sel (p := 0x405e8d) ip
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have selXA := PhaseSrc.selected_after F405e70.row405e8d invX selX stepX ipX
  obtain ⟨preY, y, postY, wY, jY, eqY, invY, srcY, selY, ipY, stepY, sameY⟩ :=
    prev_one invX srcX selX (p := 0x405e8a) ipX
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have selYA := PhaseSrc.selected_after F405e70.row405e8a invY selY stepY ipY
  obtain ⟨d, lt, le⟩ := after_e8a invY srcY selY ipY stepY
  have reg (r : X86.Syntax.Reg) (k : keepsAt r 0x405e8d = true) :
      st.regValue r = y.after.regValue r := by
    rw [regs_of_scrub sel selXA sameX r, keeps_step invX selX stepX (by rw [ipX]; exact k),
      regs_of_scrub selX selYA sameY r]
  rw [reg .rdx (by decide +kernel), reg .rcx (by decide +kernel), reg .rax (by decide +kernel)]
  exact ⟨d, lt, le⟩

/-! ## `rax`, `rcx`, `rdx`, `r9` from `0x405e92` to the `jae` at `0x405efd` -/

def headR92 : Row where
  anchors := [Span.at 0x405e92 []]
  live := [⟨0x405e96, 0x405eb6, []⟩, ⟨0x405ee0, 0x405efd, []⟩]
  regs := [.rax, .rcx, .rdx, .r9]

set_option maxRecDepth 65536 in
theorem headR92_closed : headR92.closed = true := by kept_closed headR92

/-- On `headR92`: `rdx = buf`, `r9 = pos + 1`, `pos < len ≤ 0x3000`. -/
theorem r92_at {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ headR92.live)
    (on : onSpan h (ThreadContext.capture st) p) :
    st.regValue .rdx = 0x44e040 ∧ (st.regValue .r9).toNat = (st.regValue .rcx).toNat + 1 ∧
      (st.regValue .rcx).toNat < (st.regValue .rax).toNat ∧ (st.regValue .rax).toNat ≤ 0x3000 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel headR92 headR92_closed rfl rfl rfl rfl pmem on
  simp only [headR92, List.mem_singleton] at amem
  subst amem
  have pc0 : e0.before.RIP.toNat = 0x405e92 := anchor_pc rfl aon
  have ip0 : e0.before.RIP = 0x405e92 := BitVec.eq_of_toNat_eq pc0
  have lea : e0.after.regValue .r9 = e0.before.regValue .rcx + BitVec.ofNat 64 1 :=
    (PhaseSrc.effectAt F405e70.row405e92 inv0 sel0 step0 ip0).writes
  have kp (r : X86.Syntax.Reg) (m : r ∈ headR92.regs) (k : keepsAt r 0x405e92 = true) :
      st.regValue r = e0.before.regValue r := by
    rw [regs r m]; exact keeps_step inv0 sel0 step0 (by rw [pc0]; exact k)
  obtain ⟨d, lt, le⟩ := at_e92 inv0 src0 sel0 ip0
  rw [regs .r9 (by simp [headR92]), lea, kp .rdx (by simp [headR92]) (by decide +kernel),
    kp .rcx (by simp [headR92]) (by decide +kernel), kp .rax (by simp [headR92]) (by decide +kernel),
    BitVec.toNat_add]
  have one : (BitVec.ofNat 64 1).toNat = 1 := rfl
  rw [one, Nat.mod_eq_of_lt (by omega)]
  exact ⟨d, rfl, lt, le⟩

/-! ## The loads -/

set_option maxRecDepth 65536 in
private theorem rows_e8d : All.allEntries.all (notInto [0x405e8a] [0x405e8d]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_e8d : All.allEntries.all (contNotInto [0x405e8d]) = true := by
  decide +kernel

/-- At `movzbl (%rdx,%rcx),%r8d` (`0x405e8d`). -/
theorem RunAfter.byte_e8d {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x405e8d) :
    u.regValue .rdx = 0x44e040 ∧ (u.regValue .rcx).toNat + 0 < 0x3000 := by
  have atS := r.prev_at rows_e8d conts_e8d (by decide) at_
  obtain ⟨d, lt, le⟩ := after_e8a r.inv r.src r.on atS r.step
  exact ⟨d, by omega⟩

set_option maxRecDepth 65536 in
private theorem rows_eff : All.allEntries.all (notInto [0x405efd] [0x405eff]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_eff : All.allEntries.all (contNotInto [0x405eff]) = true := by
  decide +kernel

/-- At `movzbl 0x1(%rdx,%rcx),%eax` (`0x405eff`): the `jae` at `0x405efd` fell through, so
`pos + 1 < len`. -/
theorem RunAfter.byte_eff {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x405eff) :
    u.regValue .rdx = 0x44e040 ∧ (u.regValue .rcx).toNat + 1 < 0x3000 := by
  have atS := r.prev_at rows_eff conts_eff (by decide) at_
  obtain ⟨_, _, gpr, dest⟩ := CallSetup.JumpForm.step_exact (.jcc8 3 0x1f)
    r.inv.endpoint.refined.machine r.on (by rw [atS]; decide) (by rw [atS]; decide)
    (by rw [atS]; exact jcc405efd) r.step
  have ripU : u.RIP = 0x405eff := BitVec.eq_of_toNat_eq at_
  dsimp only at dest
  rw [atS, ripU, AttestEnc.condHolds_3] at dest
  have cfS : (StatusFlags.ofRFLAGS s.RFLAGS).CF = true := by
    cases hc : (StatusFlags.ofRFLAGS s.RFLAGS).CF
    · rw [hc] at dest
      exact absurd dest (by decide)
    · rfl
  obtain ⟨preY, y, postY, wY, jY, eqY, invY, srcY, selY, ipY, stepY, sameY⟩ :=
    prev_one r.inv r.src r.on (p := 0x405efa) atS
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have selYA := PhaseSrc.selected_after F405e70.row405efa invY selY stepY ipY
  have cf : (StatusFlags.ofRFLAGS y.after.RFLAGS).CF =
      (cmpSpec (y.before.regValue .r9) (y.before.regValue .rax)).CF :=
    (PhaseSrc.effectAt F405e70.row405efa invY selY stepY ipY).flags.1
  rw [← flags_of_scrub r.on selYA sameY, cfS, AttestEnc.cmp_cf_eq] at cf
  have lt9 := of_decide_eq_true cf.symm
  obtain ⟨d, r9, lt, le⟩ := r92_at invY srcY selY (p := ⟨0x405ee0, 0x405efd, []⟩)
    (by simp [headR92]) (onSpan_of (by rw [ipY]; decide) (by rw [ipY]; decide))
  have reg (q : X86.Syntax.Reg) (k : keepsAt q 0x405efa = true) :
      u.regValue q = y.before.regValue q := by
    rw [AttestEnc.reg_of_gpr gpr q, regs_of_scrub r.on selYA sameY q,
      keeps_step invY selY stepY (by rw [ipY]; exact k)]
  rw [reg .rdx (by decide +kernel), reg .rcx (by decide +kernel)]
  exact ⟨d, by omega⟩

/-- `[rdx + rcx + d]` at a residue successor with `rdx = 0x44e040`, `rcx + d < 0x3000`. -/
theorem RunAfter.decByteLoad {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {L c : Nat} {d : Disp}
    {eff : KernelState → X86Proofs.Effect} (dv : d.value.toNat = c)
    (rdx : u.regValue .rdx = 0x44e040) (rcx : (u.regValue .rcx).toNat + c < 0x3000)
    (noMem : ∀ st : KernelState, ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p
        (fun s => AddrMode.addr (.sib 2 (some 1) 0 d) s (p + BitVec.ofNat 64 L)) 1))
      eff (attemptState t k.bits) (attemptState t k.bits).external := by
  have facts := r.facts frame k
  rw [rip] at facts
  have sameD : (attemptState t k.bits).regValue .rdx = u.regValue .rdx := frame.regValue .rdx
  have sameC : (attemptState t k.bits).regValue .rcx = u.regValue .rcx := frame.regValue .rcx
  have e : (AddrMode.addr (.sib 2 (some 1) 0 d) (attemptState t k.bits)
      (p + BitVec.ofNat 64 L)).toNat = 0x44e040 + (u.regValue .rcx).toNat + c := by
    change ((attemptState t k.bits).regValue .rdx +
      ((attemptState t k.bits).regValue .rcx <<< (0 : Nat)) + d.value).toNat = _
    rw [sameD, sameC, rdx, BitVec.shiftLeft_zero, BitVec.toNat_add, BitVec.toNat_add, dv]
    have b : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
    rw [b, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact load_guard_of_read facts.rip (facts.read _ 1 (by rw [e]; omega) (by rw [e]; omega))
    (noMem _)

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
