import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.LoadRows
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Proof.Sub.Kept.R14Steps

/-! # The scan pointer `r8` of the first format loop

The loop `0x402cb0`–`0x402d13` copies the session's text at `rbx + 0x308a` two bytes per round:
`lea (%rdx,%rcx),%r8` at `0x402cbd` with `rdx = rbx + 0x308a` (`lea` at `0x402c96`), loads
`(%r8)` at `0x402cc1`, `inc %r8` at `0x402cdf`, loads `(%r8)` at `0x402ceb`.

* `format1_at_cbd`: PID 1 selected at `0x402cbd` is in `Launch.Format1State` (the
  preparation invariant's other regions avoid those PCs), which bounds `rcx + 2 ≤ 0x3fe` in the
  body and fixes `rbx = 0x44e040`.
* `rowAtSt`: `RunAfter.rowAt` at any state with the invariant and source facts.
* Rows `scanRdx` (`rdx` from `0x402c96` across the loop), `scanR8` (`r8` from `0x402cbd` to
  `0x402cd7`) and `scanR8b` (`r8` from `0x402cdf` to `0x402ce5`).
* `r8_at_cdf`: `r8` at the `inc` `0x402cdf` itself, which no row can show (the `inc` writes it):
  the last PID-1 instruction before it was the store at `0x402cd7` (`visible_history_of_prior`
  on the path `0x402cd7 → 0x402cdf`), and every edge since kept PID 1's visible context.
* `RunAfter.r8_cc1`, `RunAfter.r8_ceb`: `0x4510ca ≤ r8 ≤ 0x4514c8` at both loads. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Census.Prov
open Sub.Kept
open Launch (PrepInv Format1State bodyTrackedPCs allTrackedPCs rbxPrePCs rbxBodyPCs)

/-! ## `Format1State` from the preparation invariant -/

private theorem notSelected {s : KernelState} (on : Control.selected s)
    (c : KernelData.PendingSyscall s.external pid1) : False := by
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have user := on.2
  rw [task] at user
  simp [Cleanup.phase_of_pending c, Task.Phase.isUser] at user

private theorem memset_rip {dst count s} (m : Launch.MemsetStage dst count s) :
    0x4066d0 ≤ s.RIP.toNat := by
  cases m <;> first | (rename_i ip; rw [ip]; decide) | (first | assumption | simp_all)

set_option hygiene false in
local macro "off " member:ident : tactic =>
  `(tactic| first
    | (rw [ip] at $member:ident; exact absurd $member (by decide))
    | (rw [ipN] at $member:ident; exact absurd $member (by decide)))

set_option maxRecDepth 8192 in
/-- PID 1 selected at `0x402cbd` (the `lea` of the first format loop) is in `Format1State`. -/
theorem format1_at_cbd {h s} (prep : PrepInv h s) (on : Control.selected s)
    (ip : s.RIP = 0x402cbd) : Format1State h s := by
  have ctx := Control.activeContext on.1 on.2
  have ipN : s.RIP.toNat = 0x402cbd := by rw [ip]; rfl
  cases prep with
  | withChild _ _ _ none =>
    exact (none _ ctx (by change s.RIP.toNat ∈ bodyTrackedPCs; rw [ipN]; decide)).elim
  | outside _ _ none =>
    exact (none _ ctx (by change s.RIP.toNat ∈ allTrackedPCs; rw [ipN]; decide)).elim
  | inRbxPre _ _ _ st =>
    have m : s.RIP.toNat ∈ rbxPrePCs := st.1
    off m
  | inRbxBody _ st => have m := st.inPCs; off m
  | atClockEntry _ _ pc _ => off pc
  | inPrep st =>
    cases st with
    | pipes p =>
      cases p with
      | prePipe1 _ _ pcs _ _ _ _ _ _ _ => off pcs
      | inMemset1 _ _ ms _ _ _ _ _ | inMemset2 _ _ ms _ _ _ _ _ =>
        have big := memset_rip ms
        rw [ipN] at big
        exact absurd big (by decide)
      | inPipe2Pre _ _ _ st _ _ => have m := st.pc; off m
      | inPipe2Pending _ _ pend _ => obtain ⟨c, _⟩ := pend.call; exact (notSelected on c).elim
      | inPipe2Ret _ _ _ pc _ _ _ _ _ => off pc
      | postPipe which _ _ _ _ _ body => cases which <;> (have m := body.1; off m)
    | format f =>
      cases f with
      | f1 st => exact st
      | f2 st => have m := st.inPCs; off m
    | writeSetup st => have m := st.inPCs; off m
    | inWritePre _ _ ex => obtain ⟨_, _, _, _, _, _, _, st, _⟩ := ex; have m := st.pc; off m
    | inWritePending _ ex =>
      obtain ⟨_, _, _, _, pend⟩ := ex; obtain ⟨c, _⟩ := pend.call; exact (notSelected on c).elim
    | inWriteRet _ _ _ pc _ _ _ _ _ _ => off pc
    | postWrite _ st => have m := st.inPCs; off m
    | wipeClose _ st => have m := st.inPCs; off m
    | inClosePre _ _ ex => obtain ⟨_, _, _, _, _, st, _⟩ := ex; have m := st.pc; off m
    | inClosePending _ ex =>
      obtain ⟨_, _, _, pend⟩ := ex; obtain ⟨c, _⟩ := pend.call; exact (notSelected on c).elim
    | inCloseRet _ _ pc _ _ _ => off pc
    | toClock st => have m := st.inPCs; off m

/-! ## Kept rows at any state with source facts -/

/-- `RunAfter.rowAt` at any state with the invariant and source facts. -/
theorem rowAtSt {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (R : Row) (closed : R.closed = true)
    (hand : R.byHand = []) (noBytes : R.bytes = []) (dead : R.dead = []) (rets : R.returns = [])
    {p : Span} (pmem : p ∈ R.live) (on : onSpan h (ThreadContext.capture st) p) :
    ∃ h0 e0 rest i0 w0, h = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
      SourceFacts h0 e0.before ∧ Control.selected e0.before ∧
      Engine.step P e0.before (.run i0) = .next e0.after e0.events ∧
      (∃ a ∈ R.anchors, onSpan h0 (ThreadContext.capture e0.before) a) ∧
      ∀ reg ∈ R.regs, st.regValue reg = e0.after.regValue reg := by
  have holds := Row.holds_regs_src R closed (by simp [hand]) noBytes (by simp [dead]) inv src
  obtain ⟨h0, e0, w0, rest, i0, eq, inv0, dec, sel0, anch, regs, _, _, _⟩ :=
    holds _ (here_capture sel) ⟨p, pmem, on⟩
  refine ⟨h0, e0, rest, i0, w0, eq, inv0, src_prefix src eq, sel0,
    PhaseSrc.anchor_step inv eq dec, ?_, ?_⟩
  · rcases anch with ⟨_, a⟩ | ⟨q, qm, _⟩
    · exact a
    · rw [rets] at qm; cases qm
  · intro reg m
    rw [← capture_get]
    exact regs reg m

/-- A state at a PC in `[lo, hi]` is on the chain-free span `⟨lo, hi, []⟩`. -/
theorem onSpan_of {h : List Edge} {st : KernelState} {lo hi : Nat} (l : lo ≤ st.RIP.toNat)
    (hh : st.RIP.toNat ≤ hi) : onSpan h (ThreadContext.capture st) ⟨lo, hi, []⟩ :=
  ⟨l, hh, List.nil_prefix⟩

/-! ## `rdx = 0x44e040 + 0x308a` across the loop -/

/-- From `lea 0x308a(%rbx),%rdx` across the loop. -/
def scanRdx : Row where
  anchors := [Span.at 0x402c96 []]
  live := [⟨0x402c9d, 0x402d13, []⟩]
  regs := [.rdx]

set_option maxRecDepth 65536 in
theorem scanRdx_closed : scanRdx.closed = true := by kept_closed scanRdx

/-- `rdx = 0x4510ca` in the loop. -/
theorem rdx_scan {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (l : 0x402c9d ≤ st.RIP.toNat) (hh : st.RIP.toNat ≤ 0x402d13) :
    st.regValue .rdx = 0x4510ca := by
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel scanRdx scanRdx_closed rfl rfl rfl rfl (p := ⟨0x402c9d, 0x402d13, []⟩)
      (by decide) (onSpan_of l hh)
  simp only [scanRdx, List.mem_singleton] at amem
  subst amem
  have pc0 := anchor_pc rfl aon
  have ip0 : e0.before.RIP = 0x402c96 := BitVec.eq_of_toNat_eq pc0
  have lea : e0.after.regValue .rdx = e0.before.regValue .rbx + 0x308a :=
    (Census.F4011a0P06.row402c96.step inv0.endpoint.refined.machine sel0 ip0 step0).1.writes
  have rbx := rbx_session_at inv0 src0 sel0 (lo := 0x402bdf) (hi := 0x4030d6) (by decide +kernel)
    (by rw [pc0]; decide) (by rw [pc0]; decide)
  rw [regs .rdx (by simp [scanRdx]), lea, rbx]
  rfl

/-! ## `r8` at the two loads -/

/-- The `lea (%rdx,%rcx),%r8` at `0x402cbd` leaves `0x4510ca ≤ r8` and `r8 + 2 ≤ 0x4514c8`. -/
theorem scan_lea {h st w j st' es} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x402cbd)
    (step : Engine.step P st (.run j) = .next st' es) :
    0x4510ca ≤ (st'.regValue .r8).toNat ∧ (st'.regValue .r8).toNat + 2 ≤ 0x4514c8 := by
  have lea : st'.regValue .r8 = st.regValue .rdx + (st.regValue .rcx <<< (0 : Nat)) + 0 :=
    (Census.F4011a0P06.row402cbd.step inv.endpoint.refined.machine sel ip step).1.writes
  simp only [BitVec.shiftLeft_zero] at lea
  replace lea : st'.regValue .r8 = st.regValue .rdx + st.regValue .rcx := by
    rw [lea]; exact BitVec.add_zero _
  have rdx := rdx_scan inv src sel (by rw [ip]; decide) (by rw [ip]; decide)
  have f1 := format1_at_cbd (Pid1Prov.prepInv_of_source inv src) sel ip
  have rcx := (f1.hrcxBody (by rw [ip]; decide)).1
  rw [lea, rdx, BitVec.toNat_add]
  have : (0x4510ca : BitVec 64).toNat = 0x4510ca := rfl
  rw [this]
  omega

set_option maxRecDepth 65536 in
private theorem rows_cc1 : All.allEntries.all (notInto [0x402cbd] [0x402cc1]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_cc1 : All.allEntries.all (contNotInto [0x402cc1]) = true := by
  decide +kernel

/-- `r8` at the first load `0x402cc1`. -/
theorem RunAfter.r8_cc1 {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x402cc1) :
    0x4510ca ≤ (u.regValue .r8).toNat ∧ (u.regValue .r8).toNat ≤ 0x4514c8 := by
  have b := scan_lea r.inv r.src r.on (r.prev_at rows_cc1 conts_cc1 (by decide) at_) r.step
  omega

/-- From the `lea` at `0x402cbd` to the store at `0x402cd7`. -/
def scanR8 : Row where
  anchors := [Span.at 0x402cbd []]
  live := [⟨0x402cc1, 0x402cd7, []⟩]
  regs := [.r8]

set_option maxRecDepth 65536 in
theorem scanR8_closed : scanR8.closed = true := by kept_closed scanR8

/-- The invariant at the source of an earlier edge (`Sub.Kept.inv_split`, without importing
`OfInv`). -/
theorem invSplit {h s w pre x tail} (inv : Invariant installed h s w)
    (split : h = pre ++ x :: tail) : ∃ c, Invariant installed pre x.before c := by
  obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

local macro "visibleHistoryOfPrior" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.Kept.R14Steps ProvableZdr.Gate.Proof.Sub.Kept.R14.visible_history_of_prior)

/-- `r8` at the `inc` `0x402cdf`: the `lea` result, through the store at `0x402cd7`. -/
theorem r8_at_cdf {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) (ip : st.RIP = 0x402cdf) :
    0x4510ca ≤ (st.regValue .r8).toNat ∧ (st.regValue .r8).toNat + 2 ≤ 0x4514c8 := by
  have pos : CallSetup.parentAt st 0x402cdf := ⟨_, Control.activeContext sel.1 sel.2, ip⟩
  let path : CallSetup.InstructionPath :=
    ⟨fun i => ([0x402cd7, 0x402cdf] : List (BitVec 64))[i]?.getD 0, 1⟩
  have away : ∀ j < path.steps, path.pc (j+1) ≠ 0x400000 := by
    intro j bound
    have test : ∀ k : Fin 1, path.pc (k.val+1) ≠ 0x400000 := by decide +kernel
    exact test ⟨j, bound⟩
  obtain ⟨pre, tail, hist, pcs, visible⟩ := visibleHistoryOfPrior (p := path) src.extra.transfers
    inv (by unfold CallSetup.ProtectedInterior; decide +kernel) (by decide +kernel) away pos
  replace pcs : tail.filterMap CallSetup.parentInstruction = [0x402cd7] := pcs.trans rfl
  obtain ⟨before, x, rest, split, _, record, restNone⟩ := List.filterMap_eq_cons_iff.mp pcs
  have full : h = ((pre ++ before) ++ [x]) ++ rest := by simp [hist, split, List.append_assoc]
  have xMem : x ∈ h := by simp [full]
  have cutX : h = (pre ++ before) ++ x :: rest := by simp [full]
  obtain ⟨_, invX⟩ := invSplit inv cutX
  have srcX := src_prefix src cutX
  obtain ⟨j, run, selX, ipX⟩ := CallSetup.parentInstruction_source record
  have stepX := Cleanup.reached_member_step inv.reached xMem
  rw [run] at stepX
  have kept := keeps_step invX selX stepX (reg := .r8) (by rw [ipX]; decide +kernel)
  obtain ⟨_, b, ext⟩ := Census.F4011a0P06.row402cd7.step invX.endpoint.refined.machine selX ipX stepX
  have selA : Control.selected x.after := by
    unfold Control.selected
    rw [ext]
    exact selX
  have preserve (e) (mem : e ∈ rest) : Control.scrubContext e.after = Control.scrubContext e.before := by
    have member : e ∈ h := full ▸ List.mem_append_right _ mem
    have near : e ∈ tail := split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)
    obtain ⟨left, right, part⟩ := List.append_of_mem member
    obtain ⟨_, atEdge⟩ := invSplit inv part
    have ran := Cleanup.reached_member_step inv.reached member
    have who : CallSetup.parentInstruction e = none := by
      cases w : CallSetup.parentInstruction e with
      | none => rfl
      | some a =>
        have m : a ∈ rest.filterMap CallSetup.parentInstruction := List.mem_filterMap.mpr ⟨e, mem, w⟩
        rw [restNone] at m
        cases m
    obtain ⟨_, ctx, found, _⟩ := visible e near
    rw [Census.idle_keeps_scrub Receive.pid1VisibleKept_closed atEdge (src_prefix src part).machine
      ran who found, found]
  have same := Cleanup.reached_observation_across Control.scrubContext (e := x) (full ▸ inv.reached)
    preserve
  rw [Control.activeContext sel.1 sel.2, Control.activeContext selA.1 selA.2] at same
  have eqR8 : st.regValue .r8 = x.after.regValue .r8 := by
    rw [← capture_get, ← capture_get (s := x.after), Option.some.inj same]
  -- `r8` at the store `0x402cd7` is the `lea` result
  obtain ⟨h2, e2, rest2, i2, w2, eq2, inv2, src2, sel2, step2, ⟨a2, amem2, aon2⟩, regs2⟩ :=
    rowAtSt invX srcX selX scanR8 scanR8_closed rfl rfl rfl rfl (p := ⟨0x402cc1, 0x402cd7, []⟩)
      (by decide) (onSpan_of (by rw [ipX]; decide) (by rw [ipX]; decide))
  simp only [scanR8, List.mem_singleton] at amem2
  subst amem2
  have ip2 : e2.before.RIP = 0x402cbd := BitVec.eq_of_toNat_eq (anchor_pc rfl aon2)
  rw [eqR8, kept, regs2 .r8 (by simp [scanR8])]
  exact scan_lea inv2 src2 sel2 ip2 step2

/-- From the `inc` at `0x402cdf` to the JE at `0x402ce5`. -/
def scanR8b : Row where
  anchors := [Span.at 0x402cdf []]
  live := [⟨0x402ce2, 0x402ce5, []⟩]
  regs := [.r8]

set_option maxRecDepth 65536 in
theorem scanR8b_closed : scanR8b.closed = true := by kept_closed scanR8b

set_option maxRecDepth 65536 in
private theorem rows_ceb : All.allEntries.all (notInto [0x402ce5] [0x402ceb]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_ceb : All.allEntries.all (contNotInto [0x402ceb]) = true := by
  decide +kernel

/-- `r8` at the second load `0x402ceb`. -/
theorem RunAfter.r8_ceb {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x402ceb) :
    0x4510ca ≤ (u.regValue .r8).toNat ∧ (u.regValue .r8).toNat ≤ 0x4514c8 := by
  have atS := r.prev_at rows_ceb conts_ceb (by decide) at_
  have kept := keeps_step r.inv r.on r.step (reg := .r8) (by rw [atS]; decide +kernel)
  obtain ⟨h1, e1, rest1, i1, w1, eq1, inv1, src1, sel1, step1, ⟨a1, amem1, aon1⟩, regs1⟩ :=
    rowAtSt r.inv r.src r.on scanR8b scanR8b_closed rfl rfl rfl rfl (p := ⟨0x402ce2, 0x402ce5, []⟩)
      (by decide) (onSpan_of (by rw [atS]; decide) (by rw [atS]; decide))
  simp only [scanR8b, List.mem_singleton] at amem1
  subst amem1
  have ip1 : e1.before.RIP = 0x402cdf := BitVec.eq_of_toNat_eq (anchor_pc rfl aon1)
  have inc : e1.after.regValue .r8 = e1.before.regValue .r8 + 1 :=
    (Census.F4011a0P06.row402cdf.step inv1.endpoint.refined.machine sel1 ip1 step1).1.writes
  have b := r8_at_cdf inv1 src1 sel1 ip1
  rw [kept, regs1 .r8 (by simp [scanR8b]), inc, BitVec.toNat_add]
  have : (1 : BitVec 64).toNat = 1 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
