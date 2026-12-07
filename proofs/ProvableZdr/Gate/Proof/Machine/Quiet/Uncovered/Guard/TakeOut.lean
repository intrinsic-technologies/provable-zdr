import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.HeadByte
import ProvableZdr.Gate.Census.Rows.F406010

/-! # `Dec::take`'s output in `Dec::head`

`head` calls `take(&mut out, dec, n)` at `0x405f35`/`0x405f6f`/`0x405fa8` with `rdi = rsp`, reads
`ptr = [rsp]` (`0x405f3a`/`0x405f74`/`0x405fad`), fails on `ptr = 0` (`test`/`je`), and loads
`n` bytes at `ptr` (`0x405f56`, `0x405f88`, `0x405fc1`).
* `head_chain`: `head`'s top frame is one of its three CALLs (`fn_of_top`).
* `take_rax_43`: at `take`'s `mov %rax,(%rdi)` (`0x406043`), `rax = buf + pos` with
  `pos ≤ len ≤ 0x3000` (the `add`/`jb`/`cmp`/`ja` before it, `takeRcx`, `DecProv.decStruct`).
* `outT` / `outMB`: `take`'s output word at `head`'s `rsp` (`0x447960` under `tstr`,
  `0x447970` under `map_max`/`bstr_max`), kept from `take`'s store to `head`'s load.
* `RunAfter.outBound`: at the three loads, `buf ≤ rax ≤ buf + 0x3000`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Sub.Kept

/-! ## `head`'s caller -/

private def callsHeadOk (p : Nat × Census.Prov.Flow) : Bool :=
  match p.2 with
  | .call t _ => t != 0x405e70 || [0x406073, 0x4062bd, 0x406320].contains p.1
  | _ => true

set_option maxRecDepth 65536 in
private theorem callsHead_all : Census.Prov.successors.all callsHeadOk = true := by decide +kernel

/-- The CALLs of `Dec::head`. -/
theorem head_callers {c : Nat} (e : Sub.Kept.callTarget c = some 0x405e70) :
    c = 0x406073 ∨ c = 0x4062bd ∨ c = 0x406320 := by
  unfold Sub.Kept.callTarget Sub.Kept.flowAt at e
  cases hf : Census.Prov.successors.find? (fun x => x.1 == c) with
  | none => rw [hf] at e; simp at e
  | some p =>
    have mem := List.mem_of_find?_eq_some hf
    have key := List.find?_some hf
    have ok := List.all_eq_true.mp callsHead_all p mem
    rw [hf] at e
    obtain ⟨pc, fl⟩ := p
    simp only [beq_iff_eq] at key
    subst key
    cases fl
    case call t k =>
      simp at e
      subst e
      simpa [callsHeadOk] using ok
    all_goals simp at e

/-- In `head`'s body, the innermost CALL is one of `head`'s three call sites. -/
theorem head_chain {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) (fn : fnOf st.RIP.toNat = 0x405e70)
    (rch : ReleasePC.reached st.RIP.toNat = true)
    (top : Sub.Pid1Stack.topSpec st.RIP.toNat = .offs [40]) :
    [0x406073] <+: callSites h ∨ [0x4062bd] <+: callSites h ∨ [0x406320] <+: callSites h := by
  have vis := parts.frames.2.2.1.visible _ (Control.activeContext sel.1 sel.2)
  unfold Sub.Pid1Stack.TopOk at vis
  change Sub.Pid1Stack.TopAt (Sub.Pid1Stack.topSpec st.RIP.toNat) _ _ at vis
  rw [top] at vis
  obtain ⟨f, tail, cs, _⟩ := vis
  have tgt : Sub.Kept.callTarget (Sub.Pid1Stack.callPC f) = some 0x405e70 :=
    (fn_of_top inv parts past (here_capture sel) rch cs).trans (congrArg some fn)
  have site : callSites h =
      Sub.Pid1Stack.callPC f :: tail.map (fun g => g.edge.before.RIP.toNat) := by
    unfold callSites; rw [cs]; rfl
  rcases head_callers tgt with e | e | e
  · exact .inl ⟨tail.map (fun g => g.edge.before.RIP.toNat), by rw [site, e]; try rfl⟩
  · exact .inr (.inl ⟨tail.map (fun g => g.edge.before.RIP.toNat), by rw [site, e]; try rfl⟩)
  · exact .inr (.inr ⟨tail.map (fun g => g.edge.before.RIP.toNat), by rw [site, e]; try rfl⟩)

/-! ## `rax` at `take`'s store -/

theorem jcc406035 : (CallSetup.JumpForm.jcc8 2 0x14).check 0x406035 = true := by decide +kernel
theorem jcc40603a : (CallSetup.JumpForm.jcc8 7 0x0f).check 0x40603a = true := by decide +kernel

def takeRcx : Row where
  anchors := [Span.at 0x406010 []]
  live := [⟨0x406014, 0x40604a, []⟩]
  regs := [.rcx]

set_option maxRecDepth 65536 in
theorem takeRcx_closed : takeRcx.closed = true := by kept_closed takeRcx

/-- `rcx = len ≤ 0x3000` in `take` after `mov 0x8(%rsi),%rcx`. -/
theorem take_rcx {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ takeRcx.live)
    (on : onSpan h (ThreadContext.capture st) p) : (st.regValue .rcx).toNat ≤ 0x3000 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel takeRcx takeRcx_closed rfl rfl rfl rfl pmem on
  rw [regs .rcx (by simp [takeRcx])]
  simp only [takeRcx, List.mem_singleton] at amem
  subst amem
  have pc0 : e0.before.RIP.toNat = 0x406010 := anchor_pc rfl aon
  have ld : e0.after.regValue .rcx =
      memLoad e0.before.external (e0.before.regValue .rsi + BitVec.ofNat 64 8) 64 :=
    (PhaseSrc.effectAt F406010.row406010 inv0 sel0 step0 (BitVec.eq_of_toNat_eq pc0)).writes
  have rsi := rsi_dec_at inv0 src0 sel0 (p := ⟨0x406010, 0x40604b, []⟩) (by simp [decRsi])
    (onSpan_of (by omega) (by omega))
  have ds : _ ∧ _ := DecProv.decStruct inv0 src0 sel0 (by rw [pc0]; decide)
  have e8 : (0x447a50 : BitVec 64) + BitVec.ofNat 64 8 = 0x447a58 := by decide
  rw [ld, rsi, e8]
  exact ds.2

/-- At `add (%rsi),%rax` (`0x40603c`): `pos ≤ len ≤ 0x3000`, from `ja`/`cmp`/`jb`/`add`. -/
theorem take_rax_3c {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x40603c) : (st.regValue .rax).toNat ≤ 0x3000 := by
  obtain ⟨_, y1, _, _, _, _, inv1, src1, sel1, ip1, step1, same1⟩ :=
    prev_one inv src sel (p := 0x40603a) ip
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext1, gpr1, dest1⟩ := CallSetup.JumpForm.step_exact (.jcc8 7 0x0f)
    inv1.endpoint.refined.machine sel1 (by rw [ip1]; decide) (by rw [ip1]; decide)
    (by rw [ip1]; exact jcc40603a) step1
  have sel1A : Control.selected y1.after := ⟨by rw [ext1]; exact sel1.1, by rw [ext1]; exact sel1.2⟩
  have rip1A : y1.after.RIP = 0x40603c := (rip_of_scrub sel sel1A same1).symm.trans ip
  dsimp only at dest1
  rw [ip1, rip1A, AttestEnc.condHolds_7] at dest1
  have cz : ((StatusFlags.ofRFLAGS y1.before.RFLAGS).CF ||
      (StatusFlags.ofRFLAGS y1.before.RFLAGS).ZF) = true := by
    cases hc : ((StatusFlags.ofRFLAGS y1.before.RFLAGS).CF ||
        (StatusFlags.ofRFLAGS y1.before.RFLAGS).ZF)
    · rw [hc] at dest1
      exact absurd dest1 (by decide)
    · rfl
  obtain ⟨_, y2, _, _, _, _, inv2, src2, sel2, ip2, step2, same2⟩ :=
    prev_one inv1 src1 sel1 (p := 0x406037) ip1
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel2A := PhaseSrc.selected_after F406010.row406037 inv2 sel2 step2 ip2
  have eff2 := PhaseSrc.effectAt F406010.row406037 inv2 sel2 step2 ip2
  have cf2 : (StatusFlags.ofRFLAGS y2.after.RFLAGS).CF =
      (cmpSpec (y2.before.regValue .r8) (y2.before.regValue .rcx)).CF := eff2.flags.1
  have zf2 : (StatusFlags.ofRFLAGS y2.after.RFLAGS).ZF =
      (cmpSpec (y2.before.regValue .r8) (y2.before.regValue .rcx)).ZF := eff2.flags.2.2.2.1
  rw [← flags_of_scrub sel1 sel2A same2, AttestEnc.cmp_cf_eq] at cf2
  rw [← flags_of_scrub sel1 sel2A same2, AttestEnc.cmp_zf_eq] at zf2
  rw [cf2, zf2] at cz
  have le2 : (y2.before.regValue .r8).toNat ≤ (y2.before.regValue .rcx).toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq] at cz
    omega
  obtain ⟨_, y3, _, _, _, _, inv3, src3, sel3, ip3, step3, same3⟩ :=
    prev_one inv2 src2 sel2 (p := 0x406035) ip2
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext3, gpr3, dest3⟩ := CallSetup.JumpForm.step_exact (.jcc8 2 0x14)
    inv3.endpoint.refined.machine sel3 (by rw [ip3]; decide) (by rw [ip3]; decide)
    (by rw [ip3]; exact jcc406035) step3
  have sel3A : Control.selected y3.after := ⟨by rw [ext3]; exact sel3.1, by rw [ext3]; exact sel3.2⟩
  have rip3A : y3.after.RIP = 0x406037 := (rip_of_scrub sel2 sel3A same3).symm.trans ip2
  dsimp only at dest3
  rw [ip3, rip3A, AttestEnc.condHolds_2] at dest3
  have cf3 : (StatusFlags.ofRFLAGS y3.before.RFLAGS).CF = false := by
    cases hc : (StatusFlags.ofRFLAGS y3.before.RFLAGS).CF
    · rfl
    · rw [hc] at dest3
      exact absurd dest3 (by decide)
  obtain ⟨_, y4, _, _, _, _, inv4, src4, sel4, ip4, step4, same4⟩ :=
    prev_one inv3 src3 sel3 (p := 0x406032) ip3
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel4A := PhaseSrc.selected_after F406010.row406032 inv4 sel4 step4 ip4
  have eff4 := PhaseSrc.effectAt F406010.row406032 inv4 sel4 step4 ip4
  have w4 : y4.after.regValue .r8 = y4.before.regValue .r8 + y4.before.regValue .rdx := eff4.writes
  have cf4 : (StatusFlags.ofRFLAGS y4.after.RFLAGS).CF =
      (addSpec (y4.before.regValue .r8) (y4.before.regValue .rdx)).2.CF := eff4.flags.1
  rw [← flags_of_scrub sel3 sel4A same4, cf3] at cf4
  have nc : (y4.before.regValue .r8 + y4.before.regValue .rdx).toNat =
      (y4.before.regValue .r8).toNat + (y4.before.regValue .rdx).toNat := by
    have e : (addSpec (y4.before.regValue .r8) (y4.before.regValue .rdx)).2.CF =
        decide ((y4.before.regValue .r8 + y4.before.regValue .rdx).toNat ≠
          (y4.before.regValue .r8).toNat + (y4.before.regValue .rdx).toNat) := rfl
    rw [e] at cf4
    have := of_decide_eq_false cf4.symm
    omega
  obtain ⟨_, y5, _, _, _, _, inv5, src5, sel5, ip5, step5, same5⟩ :=
    prev_one inv4 src4 sel4 (p := 0x40602f) ip4
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel5A := PhaseSrc.selected_after F406010.row40602f inv5 sel5 step5 ip5
  have w5 : y5.after.regValue .r8 = y5.before.regValue .rax :=
    (PhaseSrc.effectAt F406010.row40602f inv5 sel5 step5 ip5).writes
  have rc := take_rcx inv2 src2 sel2 (p := ⟨0x406014, 0x40604a, []⟩) (by simp [takeRcx])
    (onSpan_of (by rw [ip2]; decide) (by rw [ip2]; decide))
  have r8a : y4.before.regValue .r8 = y5.before.regValue .rax := by
    rw [regs_of_scrub sel4 sel5A same5 .r8, w5]
  have r8 : y2.before.regValue .r8 = y4.before.regValue .r8 + y4.before.regValue .rdx := by
    rw [regs_of_scrub sel2 sel3A same3 .r8, AttestEnc.reg_of_gpr gpr3 .r8,
      regs_of_scrub sel3 sel4A same4 .r8, w4]
  have rax : st.regValue .rax = y5.before.regValue .rax := by
    rw [regs_of_scrub sel sel1A same1 .rax, AttestEnc.reg_of_gpr gpr1 .rax,
      regs_of_scrub sel1 sel2A same2 .rax,
      keeps_step inv2 sel2 step2 (reg := .rax) (by rw [ip2]; decide +kernel),
      regs_of_scrub sel2 sel3A same3 .rax, AttestEnc.reg_of_gpr gpr3 .rax,
      regs_of_scrub sel3 sel4A same4 .rax,
      keeps_step inv4 sel4 step4 (reg := .rax) (by rw [ip4]; decide +kernel),
      regs_of_scrub sel4 sel5A same5 .rax,
      keeps_step inv5 sel5 step5 (reg := .rax) (by rw [ip5]; decide +kernel)]
  rw [rax]
  rw [r8, r8a] at le2
  rw [r8a] at nc
  rw [nc] at le2
  omega

/-- At `mov %rax,(%rdi)` (`0x406043`): `buf ≤ rax ≤ buf + 0x3000`. -/
theorem take_rax_43 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x406043) :
    0x44e040 ≤ (st.regValue .rax).toNat ∧ (st.regValue .rax).toNat ≤ 0x44e040 + 0x3000 := by
  obtain ⟨_, x, _, _, _, _, invX, srcX, selX, ipX, stepX, sameX⟩ :=
    prev_one inv src sel (p := 0x40603f) ip
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have selXA := PhaseSrc.selected_after F406010.row40603f invX selX stepX ipX
  obtain ⟨_, y, _, _, _, _, invY, srcY, selY, ipY, stepY, sameY⟩ :=
    prev_one invX srcX selX (p := 0x40603c) ipX
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have selYA := PhaseSrc.selected_after F406010.row40603c invY selY stepY ipY
  have w : y.after.regValue .rax = y.before.regValue .rax +
      memLoad y.before.external (y.before.regValue .rsi + BitVec.ofNat 64 0) 64 :=
    (PhaseSrc.effectAt F406010.row40603c invY selY stepY ipY).writes
  have rsi := rsi_dec_at invY srcY selY (p := ⟨0x406010, 0x40604b, []⟩) (by simp [decRsi])
    (onSpan_of (by rw [ipY]; decide) (by rw [ipY]; decide))
  have ds : _ ∧ _ := DecProv.decStruct invY srcY selY (by rw [ipY]; decide)
  have m : memLoad y.before.external (0x447a50 : BitVec 64) 64 = 0x44e040 := ds.1
  have z : (0x447a50 : BitVec 64) + BitVec.ofNat 64 0 = 0x447a50 := by decide
  have le := take_rax_3c invY srcY selY ipY
  have rax : st.regValue .rax = y.after.regValue .rax := by
    rw [regs_of_scrub sel selXA sameX .rax,
      keeps_step invX selX stepX (reg := .rax) (by rw [ipX]; decide +kernel),
      regs_of_scrub selX selYA sameY .rax]
  rw [rax, w, rsi, z, m, BitVec.toNat_add]
  have b : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
  rw [b, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## `take`'s output pointer under `map_max` / `bstr_max` -/

def takeRdiMB : Row where
  anchors := [Span.at 0x405f2a [0x4062bd], Span.at 0x405f64 [0x4062bd],
    Span.at 0x405f9d [0x4062bd], Span.at 0x405f2a [0x406320], Span.at 0x405f64 [0x406320],
    Span.at 0x405f9d [0x406320]]
  live := [⟨0x405f2d, 0x405f35, [0x4062bd]⟩, ⟨0x405f67, 0x405f6f, [0x4062bd]⟩,
    ⟨0x405fa0, 0x405fa8, [0x4062bd]⟩, ⟨0x406010, 0x40604a, [0x405f35, 0x4062bd]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x4062bd]⟩, ⟨0x406010, 0x40604a, [0x405fa8, 0x4062bd]⟩,
    ⟨0x405f2d, 0x405f35, [0x406320]⟩, ⟨0x405f67, 0x405f6f, [0x406320]⟩,
    ⟨0x405fa0, 0x405fa8, [0x406320]⟩, ⟨0x406010, 0x40604a, [0x405f35, 0x406320]⟩,
    ⟨0x406010, 0x40604a, [0x405f6f, 0x406320]⟩, ⟨0x406010, 0x40604a, [0x405fa8, 0x406320]⟩]
  regs := [.rdi]

set_option maxRecDepth 65536 in
theorem takeRdiMB_closed : takeRdiMB.closed = true := by kept_closed takeRdiMB

/-- `head`'s `rsp` under `map_max`/`bstr_max`: `0x447970` in its body. -/
theorem head_rsp_mb {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {c : Nat} (rc : Sub.Pid1Stack.rspIn c = (0x4479a0, 0x4479a0))
    (chain : [c] <+: callSites h) (top : Sub.Pid1Stack.topSpec st.RIP.toNat = .offs [40]) :
    st.regValue .rsp = 0x447970 := by
  have r := rsp_under inv parts past sel (c := c) (rest := []) (v := 0x4479a0) (d := 40)
    chain rc (by decide) top
  exact BitVec.eq_of_toNat_eq (by show (st.regValue .rsp).toNat = 0x447970; omega)

theorem mov_rdi_rsp {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = 0x405f2a ∨ s.RIP.toNat = 0x405f64 ∨ s.RIP.toNat = 0x405f9d) :
    u.regValue .rdi = s.regValue .rsp := by
  rcases pc with pc | pc | pc
  · exact (PhaseSrc.effectAt F405e70.row405f2a inv sel step (BitVec.eq_of_toNat_eq pc)).writes
  · exact (PhaseSrc.effectAt F405e70.row405f64 inv sel step (BitVec.eq_of_toNat_eq pc)).writes
  · exact (PhaseSrc.effectAt F405e70.row405f9d inv sel step (BitVec.eq_of_toNat_eq pc)).writes

private theorem takeRdiMB_anchors : ∀ a ∈ takeRdiMB.anchors, a.lo = a.hi ∧
    (a.lo = 0x405f2a ∨ a.lo = 0x405f64 ∨ a.lo = 0x405f9d) ∧
    (a.chain = [0x4062bd] ∨ a.chain = [0x406320]) := by decide +kernel

/-- `rdi = 0x447970` on `takeRdiMB`. -/
theorem take_rdi_mb {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ takeRdiMB.live)
    (on : onSpan h (ThreadContext.capture st) p) : st.regValue .rdi = 0x447970 := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtP inv parts past sel takeRdiMB takeRdiMB_closed rfl rfl rfl rfl pmem on
  rw [regs .rdi (by simp [takeRdiMB])]
  obtain ⟨single, pcs, chs⟩ := takeRdiMB_anchors a amem
  have pc0 : e0.before.RIP.toNat = a.lo := anchor_pc single aon
  have top : Sub.Pid1Stack.topSpec e0.before.RIP.toNat = .offs [40] := by
    rw [pc0]; rcases pcs with e | e | e <;> rw [e] <;> decide +kernel
  rw [mov_rdi_rsp inv0 sel0 step0 (by rw [pc0]; exact pcs)]
  rcases chs with ch | ch
  · exact head_rsp_mb inv0 parts0 past0 sel0 (c := 0x4062bd) (by decide +kernel)
      (by rw [← ch]; exact aon.2.2) top
  · exact head_rsp_mb inv0 parts0 past0 sel0 (c := 0x406320) (by decide +kernel)
      (by rw [← ch]; exact aon.2.2) top

/-! ## `take`'s output word -/

/-- A pointer `take` returns: null, or into the request buffer. -/
abbrev OutOk (v : BitVec 64) : Prop := v = 0 ∨ (0x44e040 ≤ v.toNat ∧ v.toNat ≤ 0x44e040 + 0x3000)

def outT : Row where
  anchors := [Span.at 0x406027 [0x405f35, 0x406073], Span.at 0x406043 [0x405f35, 0x406073],
    Span.at 0x406027 [0x405f6f, 0x406073], Span.at 0x406043 [0x405f6f, 0x406073],
    Span.at 0x406027 [0x405fa8, 0x406073], Span.at 0x406043 [0x405fa8, 0x406073]]
  live := [Span.at 0x40602e [0x405f35, 0x406073], ⟨0x406046, 0x40604a, [0x405f35, 0x406073]⟩,
    Span.at 0x40602e [0x405f6f, 0x406073], ⟨0x406046, 0x40604a, [0x405f6f, 0x406073]⟩,
    Span.at 0x40602e [0x405fa8, 0x406073], ⟨0x406046, 0x40604a, [0x405fa8, 0x406073]⟩,
    Span.at 0x405f3a [0x406073], Span.at 0x405f74 [0x406073], Span.at 0x405fad [0x406073]]
  bytes := [(0x447960, 0x447968)]
  byHand := [0x406046]

def outMB : Row where
  anchors := [Span.at 0x406027 [0x405f35, 0x4062bd], Span.at 0x406043 [0x405f35, 0x4062bd],
    Span.at 0x406027 [0x405f6f, 0x4062bd], Span.at 0x406043 [0x405f6f, 0x4062bd],
    Span.at 0x406027 [0x405fa8, 0x4062bd], Span.at 0x406043 [0x405fa8, 0x4062bd],
    Span.at 0x406027 [0x405f35, 0x406320], Span.at 0x406043 [0x405f35, 0x406320],
    Span.at 0x406027 [0x405f6f, 0x406320], Span.at 0x406043 [0x405f6f, 0x406320],
    Span.at 0x406027 [0x405fa8, 0x406320], Span.at 0x406043 [0x405fa8, 0x406320]]
  live := [Span.at 0x40602e [0x405f35, 0x4062bd], ⟨0x406046, 0x40604a, [0x405f35, 0x4062bd]⟩,
    Span.at 0x40602e [0x405f6f, 0x4062bd], ⟨0x406046, 0x40604a, [0x405f6f, 0x4062bd]⟩,
    Span.at 0x40602e [0x405fa8, 0x4062bd], ⟨0x406046, 0x40604a, [0x405fa8, 0x4062bd]⟩,
    Span.at 0x405f3a [0x4062bd], Span.at 0x405f74 [0x4062bd], Span.at 0x405fad [0x4062bd],
    Span.at 0x40602e [0x405f35, 0x406320], ⟨0x406046, 0x40604a, [0x405f35, 0x406320]⟩,
    Span.at 0x40602e [0x405f6f, 0x406320], ⟨0x406046, 0x40604a, [0x405f6f, 0x406320]⟩,
    Span.at 0x40602e [0x405fa8, 0x406320], ⟨0x406046, 0x40604a, [0x405fa8, 0x406320]⟩,
    Span.at 0x405f3a [0x406320], Span.at 0x405f74 [0x406320], Span.at 0x405fad [0x406320]]
  bytes := [(0x447970, 0x447978)]
  byHand := [0x406046]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem outT_closed : outT.closed = true := by kept_closed outT

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem outMB_closed : outMB.closed = true := by kept_closed outMB

/-- A store of `take` through `rdi` at a known `rdi` that misses the row's bytes. -/
theorem take_keeps_at {r : Row} {pc : BitVec 64} {disp : BitVec 64} {wd base dn : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp 7 disp wd)) (dv : disp.toNat = dn)
    (rdiAt : ∀ {h st w}, Invariant installed h st w → Parts h st →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → Control.selected st →
      ∀ p ∈ r.live, onSpan h (ThreadContext.capture st) p → st.RIP.toNat = pc.toNat →
      st.regValue .rdi = BitVec.ofNat 64 base)
    (miss : ∀ a, r.Q a → a < base + dn ∨ base + dn + wd ≤ a) (small : base + dn + wd < 2 ^ 64) :
    OwnStepKeeps r pc.toNat := by
  intro h s w i u es inv parts past sel at_ live step a q
  obtain ⟨p, pmem, on⟩ := live
  have rdi := rdiAt inv parts past sel p pmem on at_
  refine (spec inv sel (BitVec.eq_of_toNat_eq at_) step).1 a ?_
  rintro ⟨j, jl, ha⟩
  have mm := miss a q
  have eq : (WriteCensus.gpr64 s 7 + disp + BitVec.ofNat 64 j).toNat = base + dn + j := by
    change (s.regValue .rdi + disp + BitVec.ofNat 64 j).toNat = _
    rw [rdi, BitVec.toNat_add, BitVec.toNat_add, dv]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (a := base) (by omega),
      Nat.mod_eq_of_lt (a := base + dn) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem outT_take : ∀ p ∈ outT.live, p.lo ≤ 0x406046 → 0x406046 ≤ p.hi →
    (⟨0x406010, 0x40604a, p.chain⟩ : Span) ∈ takeRdiT.live := by decide +kernel

private theorem outMB_take : ∀ p ∈ outMB.live, p.lo ≤ 0x406046 → 0x406046 ≤ p.hi →
    (⟨0x406010, 0x40604a, p.chain⟩ : Span) ∈ takeRdiMB.live := by decide +kernel

private theorem outT_rdi {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (sel : Control.selected st)
    (p : Span) (pmem : p ∈ outT.live) (on : onSpan h (ThreadContext.capture st) p)
    (at_ : st.RIP.toNat = (0x406046 : BitVec 64).toNat) :
    st.regValue .rdi = BitVec.ofNat 64 0x447960 := by
  have at' : st.RIP.toNat = 0x406046 := at_
  have l : p.lo ≤ st.RIP.toNat := on.1
  have hh : st.RIP.toNat ≤ p.hi := on.2.1
  exact take_rdi inv parts past sel (outT_take p pmem (by omega) (by omega))
    ⟨by show 0x406010 ≤ st.RIP.toNat; omega, by show st.RIP.toNat ≤ 0x40604a; omega, on.2.2⟩

private theorem outMB_rdi {h st w} (inv : Invariant installed h st w) (parts : Parts h st)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) (sel : Control.selected st)
    (p : Span) (pmem : p ∈ outMB.live) (on : onSpan h (ThreadContext.capture st) p)
    (at_ : st.RIP.toNat = (0x406046 : BitVec 64).toNat) :
    st.regValue .rdi = BitVec.ofNat 64 0x447970 := by
  have at' : st.RIP.toNat = 0x406046 := at_
  have l : p.lo ≤ st.RIP.toNat := on.1
  have hh : st.RIP.toNat ≤ p.hi := on.2.1
  exact take_rdi_mb inv parts past sel (outMB_take p pmem (by omega) (by omega))
    ⟨by show 0x406010 ≤ st.RIP.toNat; omega, by show st.RIP.toNat ≤ 0x40604a; omega, on.2.2⟩

theorem outT_hand : ∀ pc ∈ outT.byHand, OwnStepKeeps outT pc := by
  intro pc mem
  simp only [outT, List.mem_singleton] at mem
  subst mem
  exact take_keeps_at (base := 0x447960) (dn := 8) WriteCensus.W406010.write406046 (by decide)
    (fun inv parts past sel p pmem on at_ => outT_rdi inv parts past sel p pmem on at_)
    (fun a ⟨b, bm, _, bh⟩ => by
      simp only [outT, List.mem_singleton] at bm
      subst bm
      exact .inl (by simpa using bh))
    (by decide)

theorem outMB_hand : ∀ pc ∈ outMB.byHand, OwnStepKeeps outMB pc := by
  intro pc mem
  simp only [outMB, List.mem_singleton] at mem
  subst mem
  exact take_keeps_at (base := 0x447970) (dn := 8) WriteCensus.W406010.write406046 (by decide)
    (fun inv parts past sel p pmem on at_ => outMB_rdi inv parts past sel p pmem on at_)
    (fun a ⟨b, bm, _, bh⟩ => by
      simp only [outMB, List.mem_singleton] at bm
      subst bm
      exact .inl (by simpa using bh))
    (by decide)

set_option maxRecDepth 65536 in
theorem outT_holds {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
    outT.Holds h s :=
  Row.holds_of_parts outT outT_closed outT_hand (quiet (by decide +kernel))
    (fun _ m => by simp [outT] at m) inv parts past

set_option maxRecDepth 65536 in
theorem outMB_holds {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) :
    outMB.Holds h s :=
  Row.holds_of_parts outMB outMB_closed outMB_hand (quiet (by decide +kernel))
    (fun _ m => by simp [outMB] at m) inv parts past

/-- `take`'s store of its output pointer: `0` (`0x406027`) or `buf + pos` (`0x406043`). -/
theorem out_store {h0 : List Edge} {e0 : Edge} {w0 : Cursor} {i0 : StepInputs}
    (inv0 : Invariant installed h0 e0.before w0) (src0 : SourceFacts h0 e0.before)
    (sel0 : Control.selected e0.before)
    (step0 : Engine.step P e0.before (.run i0) = .next e0.after e0.events)
    {slot : Nat} (rdi : e0.before.regValue .rdi = BitVec.ofNat 64 slot)
    (pc : e0.before.RIP.toNat = 0x406027 ∨ e0.before.RIP.toNat = 0x406043) :
    OutOk (memLoad e0.after.external (BitVec.ofNat 64 slot) 64) ∧ Control.selected e0.after := by
  have z : BitVec.ofNat 64 slot + BitVec.ofNat 64 0 = BitVec.ofNat 64 slot := by simp
  rcases pc with pc | pc
  · have ip : e0.before.RIP = 0x406027 := BitVec.eq_of_toNat_eq pc
    have st : memLoad e0.after.external (e0.before.regValue .rdi + BitVec.ofNat 64 0) 64 =
        (0x0 : BitVec 32).signExtend 64 :=
      (PhaseSrc.effectAt F406010.row406027 inv0 sel0 step0 ip).writes
    rw [rdi, z] at st
    exact ⟨.inl (st.trans (by decide)), PhaseSrc.selected_after F406010.row406027 inv0 sel0 step0 ip⟩
  · have ip : e0.before.RIP = 0x406043 := BitVec.eq_of_toNat_eq pc
    have st : memLoad e0.after.external (e0.before.regValue .rdi + BitVec.ofNat 64 0) 64 =
        e0.before.regValue .rax :=
      (PhaseSrc.effectAt F406010.row406043 inv0 sel0 step0 ip).writes
    rw [rdi, z] at st
    rw [st]
    exact ⟨.inr (take_rax_43 inv0 src0 sel0 ip),
      PhaseSrc.selected_after F406010.row406043 inv0 sel0 step0 ip⟩

private theorem outT_anchors : ∀ a ∈ outT.anchors, a.lo = a.hi ∧
    (a.lo = 0x406027 ∨ a.lo = 0x406043) ∧
    (⟨0x406010, 0x40604a, a.chain⟩ : Span) ∈ takeRdiT.live := by decide +kernel

private theorem outMB_anchors : ∀ a ∈ outMB.anchors, a.lo = a.hi ∧
    (a.lo = 0x406027 ∨ a.lo = 0x406043) ∧
    (⟨0x406010, 0x40604a, a.chain⟩ : Span) ∈ takeRdiMB.live := by decide +kernel

/-- `head`'s output word under `tstr`. -/
theorem out_t {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ outT.live)
    (on : onSpan h (ThreadContext.capture st) p) :
    OutOk (memLoad st.external (BitVec.ofNat 64 0x447960) 64) := by
  have parts := parts_of_src src
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := past_of_src src
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, _, bytes⟩ :=
    sinceP inv past sel (outT_holds inv parts past) rfl pmem on
  obtain ⟨single, pcs, m⟩ := outT_anchors a amem
  have pc0 : e0.before.RIP.toNat = a.lo := anchor_pc single aon
  have rdi := take_rdi inv0 parts0 past0 sel0 m
    ⟨by show 0x406010 ≤ e0.before.RIP.toNat; omega,
      by show e0.before.RIP.toNat ≤ 0x40604a; omega, aon.2.2⟩
  obtain ⟨ok, sel'⟩ := out_store inv0 (src_prefix src eq) sel0 step0 (slot := 0x447960) rdi
    (by rw [pc0]; exact pcs)
  rw [word_since inv sel eq sel' (a := 0x447960) (by decide) (by decide) (by decide) bytes]
  exact ok

/-- `head`'s output word under `map_max` / `bstr_max`. -/
theorem out_mb {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p : Span} (pmem : p ∈ outMB.live)
    (on : onSpan h (ThreadContext.capture st) p) :
    OutOk (memLoad st.external (BitVec.ofNat 64 0x447970) 64) := by
  have parts := parts_of_src src
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := past_of_src src
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, parts0, past0, sel0, step0, ⟨a, amem, aon⟩, _, bytes⟩ :=
    sinceP inv past sel (outMB_holds inv parts past) rfl pmem on
  obtain ⟨single, pcs, m⟩ := outMB_anchors a amem
  have pc0 : e0.before.RIP.toNat = a.lo := anchor_pc single aon
  have rdi := take_rdi_mb inv0 parts0 past0 sel0 m
    ⟨by show 0x406010 ≤ e0.before.RIP.toNat; omega,
      by show e0.before.RIP.toNat ≤ 0x40604a; omega, aon.2.2⟩
  obtain ⟨ok, sel'⟩ := out_store inv0 (src_prefix src eq) sel0 step0 (slot := 0x447970) rdi
    (by rw [pc0]; exact pcs)
  rw [word_since inv sel eq sel' (a := 0x447970) (by decide) (by decide) (by decide) bytes]
  exact ok

/-- After `mov (%rsp),%rax` (`0x405f3a`/`0x405f74`/`0x405fad`): `take`'s pointer. -/
theorem out_rax_at {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP.toNat = 0x405f3a ∨ s.RIP.toNat = 0x405f74 ∨ s.RIP.toNat = 0x405fad) :
    OutOk (u.regValue .rax) := by
  have ld : u.regValue .rax = memLoad s.external (s.regValue .rsp + BitVec.ofNat 64 0) 64 := by
    rcases pc with pc | pc | pc
    · exact (PhaseSrc.effectAt F405e70.row405f3a inv sel step (BitVec.eq_of_toNat_eq pc)).writes
    · exact (PhaseSrc.effectAt F405e70.row405f74 inv sel step (BitVec.eq_of_toNat_eq pc)).writes
    · exact (PhaseSrc.effectAt F405e70.row405fad inv sel step (BitVec.eq_of_toNat_eq pc)).writes
  have parts := parts_of_src src
  have past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := past_of_src src
  have top : Sub.Pid1Stack.topSpec s.RIP.toNat = .offs [40] := by
    rcases pc with pc | pc | pc <;> rw [pc] <;> decide +kernel
  have fn : fnOf s.RIP.toNat = 0x405e70 := by
    rcases pc with pc | pc | pc <;> rw [pc] <;> decide +kernel
  have rch : ReleasePC.reached s.RIP.toNat = true := by
    rcases pc with pc | pc | pc <;> rw [pc] <;> decide +kernel
  have spanT : Span.at s.RIP.toNat [0x406073] ∈ outT.live := by
    rcases pc with pc | pc | pc <;> rw [pc] <;> decide +kernel
  have spanB : Span.at s.RIP.toNat [0x4062bd] ∈ outMB.live := by
    rcases pc with pc | pc | pc <;> rw [pc] <;> decide +kernel
  have spanC : Span.at s.RIP.toNat [0x406320] ∈ outMB.live := by
    rcases pc with pc | pc | pc <;> rw [pc] <;> decide +kernel
  rw [ld]
  rcases head_chain inv parts past sel fn rch top with c | c | c
  · rw [head_rsp_t inv parts past sel c top,
      show (0x447960 : BitVec 64) + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x447960 by decide]
    exact out_t inv src sel spanT ⟨Nat.le_refl _, Nat.le_refl _, c⟩
  · rw [head_rsp_mb inv parts past sel (by decide +kernel) c top,
      show (0x447970 : BitVec 64) + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x447970 by decide]
    exact out_mb inv src sel spanB ⟨Nat.le_refl _, Nat.le_refl _, c⟩
  · rw [head_rsp_mb inv parts past sel (by decide +kernel) c top,
      show (0x447970 : BitVec 64) + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x447970 by decide]
    exact out_mb inv src sel spanC ⟨Nat.le_refl _, Nat.le_refl _, c⟩

/-! ## The loads: `ptr ≠ 0` from `test`/`je` -/
theorem jcc405f4d : (CallSetup.JumpForm.jcc32 5 0xaa).check 0x405f4d = true := by decide +kernel
theorem jcc405f41 : (CallSetup.JumpForm.jcc32 4 0xa8).check 0x405f41 = true := by decide +kernel

/-- At `mov %r15,%rdi` (`0x405f53`) before the load at `0x405f56`: `take`'s pointer, not null. -/
theorem rax_405f53 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x405f53) :
    0x44e040 ≤ (st.regValue .rax).toNat ∧ (st.regValue .rax).toNat ≤ 0x44e040 + 0x3000 := by
  obtain ⟨_, x1, _, _, _, _, inv1, src1, sel1, ip1, step1, same1⟩ :=
    prev_one inv src sel (p := 0x405f4d) ip
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext1, gpr1, _⟩ := CallSetup.JumpForm.step_exact (.jcc32 5 0xaa)
    inv1.endpoint.refined.machine sel1 (by rw [ip1]; decide) (by rw [ip1]; decide)
    (by rw [ip1]; exact jcc405f4d) step1
  have sel1A : Control.selected x1.after := ⟨by rw [ext1]; exact sel1.1, by rw [ext1]; exact sel1.2⟩
  obtain ⟨_, x2, _, _, _, _, inv2, src2, sel2, ip2, step2, same2⟩ :=
    prev_one inv1 src1 sel1 (p := 0x405f47) ip1
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel2A := PhaseSrc.selected_after F405e70.row405f47 inv2 sel2 step2 ip2
  obtain ⟨_, x3, _, _, _, _, inv3, src3, sel3, ip3, step3, same3⟩ :=
    prev_one inv2 src2 sel2 (p := 0x405f41) ip2
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext3, gpr3, dest3⟩ := CallSetup.JumpForm.step_exact (.jcc32 4 0xa8)
    inv3.endpoint.refined.machine sel3 (by rw [ip3]; decide) (by rw [ip3]; decide)
    (by rw [ip3]; exact jcc405f41) step3
  have sel3A : Control.selected x3.after := ⟨by rw [ext3]; exact sel3.1, by rw [ext3]; exact sel3.2⟩
  have rip3A : x3.after.RIP = 0x405f47 := (rip_of_scrub sel2 sel3A same3).symm.trans ip2
  dsimp only at dest3
  rw [ip3, rip3A, AttestEnc.condHolds_4] at dest3
  have zf3 : (StatusFlags.ofRFLAGS x3.before.RFLAGS).ZF = false := by
    cases hc : (StatusFlags.ofRFLAGS x3.before.RFLAGS).ZF
    · rfl
    · rw [hc] at dest3
      exact absurd dest3 (by decide)
  obtain ⟨_, x4, _, _, _, _, inv4, src4, sel4, ip4, step4, same4⟩ :=
    prev_one inv3 src3 sel3 (p := 0x405f3e) ip3
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel4A := PhaseSrc.selected_after F405e70.row405f3e inv4 sel4 step4 ip4
  have fl4 : (testFlags (x4.before.regValue .rax &&& x4.before.regValue .rax)).Allows
      (StatusFlags.ofRFLAGS x4.after.RFLAGS) :=
    (PhaseSrc.effectAt F405e70.row405f3e inv4 sel4 step4 ip4).flags
  rw [BitVec.and_self] at fl4
  have zf4 : (StatusFlags.ofRFLAGS x4.after.RFLAGS).ZF = (x4.before.regValue .rax == 0) :=
    fl4.2.2.2.1
  rw [← flags_of_scrub sel3 sel4A same4, zf3] at zf4
  obtain ⟨_, x5, _, _, _, _, inv5, src5, sel5, ip5, step5, same5⟩ :=
    prev_one inv4 src4 sel4 (p := 0x405f3a) ip4
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel5A := PhaseSrc.selected_after F405e70.row405f3a inv5 sel5 step5 ip5
  have ok := out_rax_at inv5 src5 sel5 step5 (by rw [ip5]; decide)
  have r4 : x4.before.regValue .rax = x5.after.regValue .rax := regs_of_scrub sel4 sel5A same5 .rax
  have rax : st.regValue .rax = x5.after.regValue .rax := by
    rw [regs_of_scrub sel sel1A same1 .rax, AttestEnc.reg_of_gpr gpr1 .rax,
      regs_of_scrub sel1 sel2A same2 .rax,
      keeps_step inv2 sel2 step2 (reg := .rax) (by rw [ip2]; decide +kernel),
      regs_of_scrub sel2 sel3A same3 .rax, AttestEnc.reg_of_gpr gpr3 .rax,
      regs_of_scrub sel3 sel4A same4 .rax,
      keeps_step inv4 sel4 step4 (reg := .rax) (by rw [ip4]; decide +kernel), r4]
  rw [r4] at zf4
  rw [rax]
  rcases ok with z | r
  · rw [z] at zf4
    exact absurd zf4 (by decide)
  · exact r

set_option maxRecDepth 65536 in
private theorem rows_405f56 : All.allEntries.all (notInto [0x405f53] [0x405f56]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_405f56 : All.allEntries.all (contNotInto [0x405f56]) = true := by
  decide +kernel

theorem jcc405f83 : (CallSetup.JumpForm.jcc8 5 0x78).check 0x405f83 = true := by decide +kernel
theorem jcc405f7b : (CallSetup.JumpForm.jcc8 4 0x72).check 0x405f7b = true := by decide +kernel

/-- At `mov %r15,%rdi` (`0x405f85`) before the load at `0x405f88`: `take`'s pointer, not null. -/
theorem rax_405f85 {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x405f85) :
    0x44e040 ≤ (st.regValue .rax).toNat ∧ (st.regValue .rax).toNat ≤ 0x44e040 + 0x3000 := by
  obtain ⟨_, x1, _, _, _, _, inv1, src1, sel1, ip1, step1, same1⟩ :=
    prev_one inv src sel (p := 0x405f83) ip
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext1, gpr1, _⟩ := CallSetup.JumpForm.step_exact (.jcc8 5 0x78)
    inv1.endpoint.refined.machine sel1 (by rw [ip1]; decide) (by rw [ip1]; decide)
    (by rw [ip1]; exact jcc405f83) step1
  have sel1A : Control.selected x1.after := ⟨by rw [ext1]; exact sel1.1, by rw [ext1]; exact sel1.2⟩
  obtain ⟨_, x2, _, _, _, _, inv2, src2, sel2, ip2, step2, same2⟩ :=
    prev_one inv1 src1 sel1 (p := 0x405f7d) ip1
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel2A := PhaseSrc.selected_after F405e70.row405f7d inv2 sel2 step2 ip2
  obtain ⟨_, x3, _, _, _, _, inv3, src3, sel3, ip3, step3, same3⟩ :=
    prev_one inv2 src2 sel2 (p := 0x405f7b) ip2
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext3, gpr3, dest3⟩ := CallSetup.JumpForm.step_exact (.jcc8 4 0x72)
    inv3.endpoint.refined.machine sel3 (by rw [ip3]; decide) (by rw [ip3]; decide)
    (by rw [ip3]; exact jcc405f7b) step3
  have sel3A : Control.selected x3.after := ⟨by rw [ext3]; exact sel3.1, by rw [ext3]; exact sel3.2⟩
  have rip3A : x3.after.RIP = 0x405f7d := (rip_of_scrub sel2 sel3A same3).symm.trans ip2
  dsimp only at dest3
  rw [ip3, rip3A, AttestEnc.condHolds_4] at dest3
  have zf3 : (StatusFlags.ofRFLAGS x3.before.RFLAGS).ZF = false := by
    cases hc : (StatusFlags.ofRFLAGS x3.before.RFLAGS).ZF
    · rfl
    · rw [hc] at dest3
      exact absurd dest3 (by decide)
  obtain ⟨_, x4, _, _, _, _, inv4, src4, sel4, ip4, step4, same4⟩ :=
    prev_one inv3 src3 sel3 (p := 0x405f78) ip3
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel4A := PhaseSrc.selected_after F405e70.row405f78 inv4 sel4 step4 ip4
  have fl4 : (testFlags (x4.before.regValue .rax &&& x4.before.regValue .rax)).Allows
      (StatusFlags.ofRFLAGS x4.after.RFLAGS) :=
    (PhaseSrc.effectAt F405e70.row405f78 inv4 sel4 step4 ip4).flags
  rw [BitVec.and_self] at fl4
  have zf4 : (StatusFlags.ofRFLAGS x4.after.RFLAGS).ZF = (x4.before.regValue .rax == 0) :=
    fl4.2.2.2.1
  rw [← flags_of_scrub sel3 sel4A same4, zf3] at zf4
  obtain ⟨_, x5, _, _, _, _, inv5, src5, sel5, ip5, step5, same5⟩ :=
    prev_one inv4 src4 sel4 (p := 0x405f74) ip4
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel5A := PhaseSrc.selected_after F405e70.row405f74 inv5 sel5 step5 ip5
  have ok := out_rax_at inv5 src5 sel5 step5 (by rw [ip5]; decide)
  have r4 : x4.before.regValue .rax = x5.after.regValue .rax := regs_of_scrub sel4 sel5A same5 .rax
  have rax : st.regValue .rax = x5.after.regValue .rax := by
    rw [regs_of_scrub sel sel1A same1 .rax, AttestEnc.reg_of_gpr gpr1 .rax,
      regs_of_scrub sel1 sel2A same2 .rax,
      keeps_step inv2 sel2 step2 (reg := .rax) (by rw [ip2]; decide +kernel),
      regs_of_scrub sel2 sel3A same3 .rax, AttestEnc.reg_of_gpr gpr3 .rax,
      regs_of_scrub sel3 sel4A same4 .rax,
      keeps_step inv4 sel4 step4 (reg := .rax) (by rw [ip4]; decide +kernel), r4]
  rw [r4] at zf4
  rw [rax]
  rcases ok with z | r
  · rw [z] at zf4
    exact absurd zf4 (by decide)
  · exact r

set_option maxRecDepth 65536 in
private theorem rows_405f88 : All.allEntries.all (notInto [0x405f85] [0x405f88]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_405f88 : All.allEntries.all (contNotInto [0x405f88]) = true := by
  decide +kernel

theorem jcc405fbc : (CallSetup.JumpForm.jcc8 5 0x3f).check 0x405fbc = true := by decide +kernel
theorem jcc405fb4 : (CallSetup.JumpForm.jcc8 4 0x39).check 0x405fb4 = true := by decide +kernel

/-- At `mov %r15,%rdi` (`0x405fbe`) before the load at `0x405fc1`: `take`'s pointer, not null. -/
theorem rax_405fbe {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x405fbe) :
    0x44e040 ≤ (st.regValue .rax).toNat ∧ (st.regValue .rax).toNat ≤ 0x44e040 + 0x3000 := by
  obtain ⟨_, x1, _, _, _, _, inv1, src1, sel1, ip1, step1, same1⟩ :=
    prev_one inv src sel (p := 0x405fbc) ip
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext1, gpr1, _⟩ := CallSetup.JumpForm.step_exact (.jcc8 5 0x3f)
    inv1.endpoint.refined.machine sel1 (by rw [ip1]; decide) (by rw [ip1]; decide)
    (by rw [ip1]; exact jcc405fbc) step1
  have sel1A : Control.selected x1.after := ⟨by rw [ext1]; exact sel1.1, by rw [ext1]; exact sel1.2⟩
  obtain ⟨_, x2, _, _, _, _, inv2, src2, sel2, ip2, step2, same2⟩ :=
    prev_one inv1 src1 sel1 (p := 0x405fb6) ip1
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel2A := PhaseSrc.selected_after F405e70.row405fb6 inv2 sel2 step2 ip2
  obtain ⟨_, x3, _, _, _, _, inv3, src3, sel3, ip3, step3, same3⟩ :=
    prev_one inv2 src2 sel2 (p := 0x405fb4) ip2
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨_, ext3, gpr3, dest3⟩ := CallSetup.JumpForm.step_exact (.jcc8 4 0x39)
    inv3.endpoint.refined.machine sel3 (by rw [ip3]; decide) (by rw [ip3]; decide)
    (by rw [ip3]; exact jcc405fb4) step3
  have sel3A : Control.selected x3.after := ⟨by rw [ext3]; exact sel3.1, by rw [ext3]; exact sel3.2⟩
  have rip3A : x3.after.RIP = 0x405fb6 := (rip_of_scrub sel2 sel3A same3).symm.trans ip2
  dsimp only at dest3
  rw [ip3, rip3A, AttestEnc.condHolds_4] at dest3
  have zf3 : (StatusFlags.ofRFLAGS x3.before.RFLAGS).ZF = false := by
    cases hc : (StatusFlags.ofRFLAGS x3.before.RFLAGS).ZF
    · rfl
    · rw [hc] at dest3
      exact absurd dest3 (by decide)
  obtain ⟨_, x4, _, _, _, _, inv4, src4, sel4, ip4, step4, same4⟩ :=
    prev_one inv3 src3 sel3 (p := 0x405fb1) ip3
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel4A := PhaseSrc.selected_after F405e70.row405fb1 inv4 sel4 step4 ip4
  have fl4 : (testFlags (x4.before.regValue .rax &&& x4.before.regValue .rax)).Allows
      (StatusFlags.ofRFLAGS x4.after.RFLAGS) :=
    (PhaseSrc.effectAt F405e70.row405fb1 inv4 sel4 step4 ip4).flags
  rw [BitVec.and_self] at fl4
  have zf4 : (StatusFlags.ofRFLAGS x4.after.RFLAGS).ZF = (x4.before.regValue .rax == 0) :=
    fl4.2.2.2.1
  rw [← flags_of_scrub sel3 sel4A same4, zf3] at zf4
  obtain ⟨_, x5, _, _, _, _, inv5, src5, sel5, ip5, step5, same5⟩ :=
    prev_one inv4 src4 sel4 (p := 0x405fad) ip4
      (by unfold CallSetup.ProtectedInterior path2; decide +kernel) (by decide +kernel) (by decide)
  have sel5A := PhaseSrc.selected_after F405e70.row405fad inv5 sel5 step5 ip5
  have ok := out_rax_at inv5 src5 sel5 step5 (by rw [ip5]; decide)
  have r4 : x4.before.regValue .rax = x5.after.regValue .rax := regs_of_scrub sel4 sel5A same5 .rax
  have rax : st.regValue .rax = x5.after.regValue .rax := by
    rw [regs_of_scrub sel sel1A same1 .rax, AttestEnc.reg_of_gpr gpr1 .rax,
      regs_of_scrub sel1 sel2A same2 .rax,
      keeps_step inv2 sel2 step2 (reg := .rax) (by rw [ip2]; decide +kernel),
      regs_of_scrub sel2 sel3A same3 .rax, AttestEnc.reg_of_gpr gpr3 .rax,
      regs_of_scrub sel3 sel4A same4 .rax,
      keeps_step inv4 sel4 step4 (reg := .rax) (by rw [ip4]; decide +kernel), r4]
  rw [r4] at zf4
  rw [rax]
  rcases ok with z | r
  · rw [z] at zf4
    exact absurd zf4 (by decide)
  · exact r

set_option maxRecDepth 65536 in
private theorem rows_405fc1 : All.allEntries.all (notInto [0x405fbe] [0x405fc1]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_405fc1 : All.allEntries.all (contNotInto [0x405fc1]) = true := by
  decide +kernel

/-- At `head`'s loads of `take`'s output (`0x405f56`, `0x405f88`, `0x405fc1`):
`buf ≤ rax ≤ buf + 0x3000`. -/
theorem RunAfter.outBound {h s w i u} (r : RunAfter h s w i u)
    (at_ : u.RIP.toNat = 0x405f56 ∨ u.RIP.toNat = 0x405f88 ∨ u.RIP.toNat = 0x405fc1) :
    0x44e040 ≤ (u.regValue .rax).toNat ∧ (u.regValue .rax).toNat ≤ 0x44e040 + 0x3000 := by
  rcases at_ with at_ | at_ | at_
  · have atS := r.prev_at rows_405f56 conts_405f56 (by decide) at_
    rw [keeps_step r.inv r.on r.step (reg := .rax) (by rw [atS]; decide +kernel)]
    exact rax_405f53 r.inv r.src r.on atS
  · have atS := r.prev_at rows_405f88 conts_405f88 (by decide) at_
    rw [keeps_step r.inv r.on r.step (reg := .rax) (by rw [atS]; decide +kernel)]
    exact rax_405f85 r.inv r.src r.on atS
  · have atS := r.prev_at rows_405fc1 conts_405fc1 (by decide) at_
    rw [keeps_step r.inv r.on r.step (reg := .rax) (by rw [atS]; decide +kernel)]
    exact rax_405fbe r.inv r.src r.on atS

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
