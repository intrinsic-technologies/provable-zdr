import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.ScanFacts
import ProvableZdr.Gate.Census.Rows.F4011a0P08

/-! # The index `rcx` of the second format loop

The loop `0x403310`–`0x403345` copies the session's second text at `rbx + 0x328a`:
`movzbl 0x328a(%rbx,%rcx),%esi` at `0x40331d`, the output index `r13` checked against `0x3fe` at
`0x403310`, and both `r13` (`0x40333c`) and `rcx` (`0x40333f`) incremented each round, `rcx` from
`0` (`xor %ecx,%ecx` at `0x403305`).

* `prev_one`: the PID-1 instruction before a state at `q` whose only measured predecessor is
  `p` (`visible_history_of_prior` on the path `p → q`), with every edge since keeping PID 1's
  visible context.
* `format2_at_317`, `format2_at_334`: `Launch.Format2State` at `0x403317` and `0x403334`.
* Row `idxRow` (anchors: the `xor` and `inc %rcx`; live: the rest of the loop; `rcx`, `r13`) and
  `idx_le`: `rcx ≤ r13` on the row, by strong induction on the history: after the `inc %rcx` the
  last two PID-1 instructions were the store `0x403334` and `inc %r13`, and the induction
  hypothesis at the store gives `rcx ≤ r13 < 0x3fe` there.
* `RunAfter.idx_31d`: `rbx = 0x44e040` and `rcx ≤ 0x3fe` at `0x40331d`; `RunAfter.idxLoad`. -/

namespace ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs X86.UserProcess Census
open Census.Prov
open Sub.Kept
open Launch (PrepInv Format2State bodyTrackedPCs allTrackedPCs rbxPrePCs rbxBodyPCs)

/-! ## The step before a state with a single measured predecessor -/

/-- The path `p → q`. -/
def path2 (p q : BitVec 64) : CallSetup.InstructionPath :=
  ⟨fun i => ([p, q] : List (BitVec 64))[i]?.getD 0, 1⟩

local macro "visibleHistoryOfPrior" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.Kept.R14Steps ProvableZdr.Gate.Proof.Sub.Kept.R14.visible_history_of_prior)

/-- The PID-1 instruction before a state at `q`, where `p → q` is a protected path. -/
theorem prev_one {h st w} (inv : Invariant installed h st w) (src : SourceFacts h st)
    (sel : Control.selected st) {p q : BitVec 64} (ip : st.RIP = q)
    (clear : CallSetup.ProtectedInterior (path2 p q)) (single : q.toNat ∉ ReleasePC.repeatString)
    (away : q ≠ 0x400000) :
    ∃ pre x post w' j, h = pre ++ x :: post ∧ Invariant installed pre x.before w' ∧
      SourceFacts pre x.before ∧ Control.selected x.before ∧ x.before.RIP = p ∧
      Engine.step P x.before (.run j) = .next x.after x.events ∧
      Control.scrubContext st = Control.scrubContext x.after := by
  have pos : CallSetup.parentAt st ((path2 p q).pc (path2 p q).steps) :=
    ⟨_, Control.activeContext sel.1 sel.2, ip⟩
  obtain ⟨pre, tail, hist, pcs, visible⟩ := visibleHistoryOfPrior (p := path2 p q)
    src.extra.transfers inv clear
    (fun j => by cases j using Fin.cases with
      | zero => exact single
      | succ j => exact j.elim0)
    (fun j hj => by
      obtain rfl : j = 0 := by change j < 1 at hj; omega
      exact away) pos
  replace pcs : tail.filterMap CallSetup.parentInstruction = [p] := pcs.trans rfl
  obtain ⟨before, x, rest, split, _, record, restNone⟩ := List.filterMap_eq_cons_iff.mp pcs
  have full : h = ((pre ++ before) ++ [x]) ++ rest := by simp [hist, split, List.append_assoc]
  have xMem : x ∈ h := by simp [full]
  have cutX : h = (pre ++ before) ++ x :: rest := by simp [full]
  obtain ⟨w', invX⟩ := invSplit inv cutX
  obtain ⟨j, run, selX, ipX⟩ := CallSetup.parentInstruction_source record
  have stepX := Cleanup.reached_member_step inv.reached xMem
  rw [run] at stepX
  have preserve (e) (mem : e ∈ rest) :
      Control.scrubContext e.after = Control.scrubContext e.before := by
    have member : e ∈ h := full ▸ List.mem_append_right _ mem
    have near : e ∈ tail := split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)
    obtain ⟨left, right, part⟩ := List.append_of_mem member
    obtain ⟨_, atEdge⟩ := invSplit inv part
    have ran := Cleanup.reached_member_step inv.reached member
    have who : CallSetup.parentInstruction e = none := by
      cases w : CallSetup.parentInstruction e with
      | none => rfl
      | some a =>
        have m : a ∈ rest.filterMap CallSetup.parentInstruction :=
          List.mem_filterMap.mpr ⟨e, mem, w⟩
        rw [restNone] at m
        cases m
    obtain ⟨_, ctx, found, _⟩ := visible e near
    rw [Census.idle_keeps_scrub Receive.pid1VisibleKept_closed atEdge (src_prefix src part).machine
      ran who found, found]
  have same := Cleanup.reached_observation_across Control.scrubContext (e := x)
    (full ▸ inv.reached) preserve
  exact ⟨pre ++ before, x, rest, w', j, cutX, invX, src_prefix src cutX, selX, ipX, stepX, same⟩

/-- Two selected states with the same visible context have the same registers. -/
theorem regs_of_scrub {a b : KernelState} (sa : Control.selected a) (sb : Control.selected b)
    (same : Control.scrubContext a = Control.scrubContext b) (reg : X86.Syntax.Reg) :
    a.regValue reg = b.regValue reg := by
  rw [Control.activeContext sa.1 sa.2, Control.activeContext sb.1 sb.2] at same
  rw [← capture_get, ← capture_get (s := b), Option.some.inj same]

/-- A fast-effect step keeps PID 1 selected. -/
theorem selected_after_fast {h s i u es} (row : FastEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) : Control.selected u := by
  obtain ⟨_, b, ext⟩ := row.step m active atPC run
  unfold Control.selected
  rw [ext]
  exact active

/-! ## `Format2State` from the preparation invariant -/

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

set_option hygiene false in
/-- The preparation invariant's case split at a concrete PC (`prep`, `on`, `ip`, `ipN` in scope),
closing every case but the `format` stage whose state is the goal. -/
local macro "format_cases" : tactic =>
  `(tactic| (
    have ctx := Control.activeContext on.1 on.2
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
        | inPipe2Pending _ _ pend _ =>
          obtain ⟨c, _⟩ := pend.call; exact (notSelected on c).elim
        | inPipe2Ret _ _ _ pc _ _ _ _ _ => off pc
        | postPipe which _ _ _ _ _ body => cases which <;> (have m := body.1; off m)
      | format f =>
        cases f with
        | f1 st => first | exact st | (have m := st.inPCs; off m)
        | f2 st => first | exact st | (have m := st.inPCs; off m)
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
      | toClock st => have m := st.inPCs; off m))

set_option maxRecDepth 8192 in
/-- PID 1 selected at the check `0x403317` is in `Format2State`. -/
theorem format2_at_317 {h s} (prep : PrepInv h s) (on : Control.selected s)
    (ip : s.RIP = 0x403317) : Format2State h s := by
  have ipN : s.RIP.toNat = 0x403317 := by rw [ip]; rfl
  format_cases

set_option maxRecDepth 8192 in
/-- PID 1 selected at the store `0x403334` is in `Format2State`. -/
theorem format2_at_334 {h s} (prep : PrepInv h s) (on : Control.selected s)
    (ip : s.RIP = 0x403334) : Format2State h s := by
  have ipN : s.RIP.toNat = 0x403334 := by rw [ip]; rfl
  format_cases

/-! ## `rcx ≤ r13` in the loop -/

/-- From the `xor %ecx,%ecx` or the `inc %rcx` to the rest of the loop. -/
def idxRow : Row where
  anchors := [Span.at 0x403305 [], Span.at 0x40333f []]
  live := [⟨0x403307, 0x403334, []⟩, ⟨0x403342, 0x403345, []⟩]
  regs := [.rcx, .r13]

set_option maxRecDepth 65536 in
theorem idxRow_closed : idxRow.closed = true := by kept_closed idxRow

/-- `rcx ≤ r13` on the live spans of `idxRow`. -/
theorem idx_le : ∀ n {h st w}, h.length = n → Invariant installed h st w → SourceFacts h st →
    Control.selected st →
    (0x403307 ≤ st.RIP.toNat ∧ st.RIP.toNat ≤ 0x403334) ∨
      (0x403342 ≤ st.RIP.toNat ∧ st.RIP.toNat ≤ 0x403345) →
    (st.regValue .rcx).toNat ≤ (st.regValue .r13).toNat := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro h st w len inv src sel where_
  have on : ∃ p ∈ idxRow.live, onSpan h (ThreadContext.capture st) p := by
    rcases where_ with ⟨l, hh⟩ | ⟨l, hh⟩
    · exact ⟨_, by simp [idxRow], onSpan_of (lo := 0x403307) (hi := 0x403334) l hh⟩
    · exact ⟨_, by simp [idxRow], onSpan_of (lo := 0x403342) (hi := 0x403345) l hh⟩
  obtain ⟨p, pmem, pon⟩ := on
  obtain ⟨h0, e0, rest, i0, w0, eq, inv0, src0, sel0, step0, ⟨a, amem, aon⟩, regs⟩ :=
    rowAtSt inv src sel idxRow idxRow_closed rfl rfl rfl rfl pmem pon
  rw [regs .rcx (by simp [idxRow]), regs .r13 (by simp [idxRow])]
  have short : h0.length < n := by rw [← len, eq]; simp
  simp only [idxRow, List.mem_cons, List.not_mem_nil, or_false] at amem
  rcases amem with rfl | rfl
  · -- `xor %ecx,%ecx`
    have ip0 : e0.before.RIP = 0x403305 := BitVec.eq_of_toNat_eq (anchor_pc rfl aon)
    have x : e0.after.regValue .rcx = BitVec.setWidth 64 ((_ : BitVec 32) ^^^ _) :=
      (Census.F4011a0P08.row403305.step inv0.endpoint.refined.machine sel0 ip0 step0).1.writes
    have same : gprNumber 0 0 (modrmRm 201) = gprNumber 0 0 (modrmReg 201) := by decide
    rw [same, BitVec.xor_self] at x
    rw [x]
    simp
  · -- `inc %rcx`: the last two PID-1 instructions were `0x403334` and `inc %r13`
    have ip0 : e0.before.RIP = 0x40333f := BitVec.eq_of_toNat_eq (anchor_pc rfl aon)
    have incC : e0.after.regValue .rcx = e0.before.regValue .rcx + 1 :=
      (Census.F4011a0P08.row40333f.step inv0.endpoint.refined.machine sel0 ip0 step0).1.writes
    have keepR := keeps_step inv0 sel0 step0 (reg := .r13) (by rw [ip0]; decide +kernel)
    obtain ⟨preX, x, postX, wX, jX, eqX, invX, srcX, selX, ipX, stepX, sameX⟩ :=
      prev_one inv0 src0 sel0 (p := 0x40333c) ip0 (by unfold CallSetup.ProtectedInterior path2; decide +kernel)
        (by decide +kernel) (by decide)
    have selXA := selected_after_fast Census.F4011a0P08.row40333c invX.endpoint.refined.machine
      selX ipX stepX
    have incR : x.after.regValue .r13 = x.before.regValue .r13 + 1 :=
      (Census.F4011a0P08.row40333c.step invX.endpoint.refined.machine selX ipX stepX).1.writes
    have keepC := keeps_step invX selX stepX (reg := .rcx) (by rw [ipX]; decide +kernel)
    obtain ⟨preY, y, postY, wY, jY, eqY, invY, srcY, selY, ipY, stepY, sameY⟩ :=
      prev_one invX srcX selX (p := 0x403334) ipX (by unfold CallSetup.ProtectedInterior path2; decide +kernel)
        (by decide +kernel) (by decide)
    have selYA := selected_after_fast Census.F4011a0P08.row403334 invY.endpoint.refined.machine
      selY ipY stepY
    have keepYC := keeps_step invY selY stepY (reg := .rcx) (by rw [ipY]; decide +kernel)
    have keepYR := keeps_step invY selY stepY (reg := .r13) (by rw [ipY]; decide +kernel)
    have lenY : preY.length < n := by
      have a1 : preX.length < h0.length := by rw [eqX]; simp
      have a2 : preY.length < preX.length := by rw [eqY]; simp
      omega
    have le := ih _ lenY rfl invY srcY selY
      (.inl ⟨by rw [ipY]; decide, by rw [ipY]; decide⟩)
    have lt := (format2_at_334 (Pid1Prov.prepInv_of_source invY srcY) selY ipY).hr13Lt
      (by rw [ipY]; decide)
    have c0 : e0.before.regValue .rcx = y.before.regValue .rcx := by
      rw [regs_of_scrub sel0 selXA sameX, keepC, regs_of_scrub selX selYA sameY, keepYC]
    have r0 : e0.before.regValue .r13 = y.before.regValue .r13 + 1 := by
      rw [regs_of_scrub sel0 selXA sameX, incR, regs_of_scrub selX selYA sameY, keepYR]
    rw [incC, keepR, c0, r0, BitVec.toNat_add, BitVec.toNat_add]
    have one : (1 : BitVec 64).toNat = 1 := rfl
    rw [one, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-! ## The load at `0x40331d` -/

set_option maxRecDepth 65536 in
private theorem rows_31d : All.allEntries.all (notInto [0x403317] [0x40331d]) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem conts_31d : All.allEntries.all (contNotInto [0x40331d]) = true := by
  decide +kernel

/-- `rbx = 0x44e040` and `rcx ≤ 0x3fe` at `0x40331d`. -/
theorem RunAfter.idx_31d {h s w i u} (r : RunAfter h s w i u) (at_ : u.RIP.toNat = 0x40331d) :
    u.regValue .rbx = 0x44e040 ∧ (u.regValue .rcx).toNat ≤ 0x3fe := by
  have atS := r.prev_at rows_31d conts_31d (by decide) at_
  have f2 := format2_at_317 (Pid1Prov.prepInv_of_source r.inv r.src) r.on atS
  have le := idx_le _ rfl r.inv r.src r.on (.inl ⟨by rw [atS]; decide, by rw [atS]; decide⟩)
  have r13 := f2.hr13Le (by rw [atS]; decide)
  rw [keeps_step r.inv r.on r.step (reg := .rbx) (by rw [atS]; decide +kernel),
    keeps_step r.inv r.on r.step (reg := .rcx) (by rw [atS]; decide +kernel)]
  exact ⟨f2.rbx, by omega⟩

/-- `[rbx + rcx + 0x328a]` at a residue successor with `rbx = 0x44e040`, `rcx ≤ 0x3fe`. -/
theorem RunAfter.idxLoad {h s w i u} (r : RunAfter h s w i u) {p : BitVec 64} (rip : u.RIP = p)
    {t : KernelState} (frame : Control.GuardFrame t u) (k : StepInputs) {L : Nat}
    {eff : KernelState → X86Proofs.Effect}
    (rbx : u.regValue .rbx = 0x44e040) (rcx : (u.regValue .rcx).toNat ≤ 0x3fe)
    (noMem : ∀ st : KernelState, ((eff st).components.all fun c => !c.isMem) = true) :
    X86Proofs.Lift.Guard Img.code
      (ForAllInputs (DataLoadPre p
        (fun s => AddrMode.addr (.sib 3 (some 1) 0 (.d32 0x328a)) s (p + BitVec.ofNat 64 L)) 1))
      eff (attemptState t k.bits) (attemptState t k.bits).external := by
  have facts := r.facts frame k
  rw [rip] at facts
  have sameB : (attemptState t k.bits).regValue .rbx = u.regValue .rbx := frame.regValue .rbx
  have sameC : (attemptState t k.bits).regValue .rcx = u.regValue .rcx := frame.regValue .rcx
  have e : (AddrMode.addr (.sib 3 (some 1) 0 (.d32 0x328a)) (attemptState t k.bits)
      (p + BitVec.ofNat 64 L)).toNat = 0x44e040 + (u.regValue .rcx).toNat + 0x328a := by
    change ((attemptState t k.bits).regValue .rbx +
      ((attemptState t k.bits).regValue .rcx <<< (0 : Nat)) + (Disp.d32 0x328a).value).toNat = _
    rw [sameB, sameC, rbx, BitVec.shiftLeft_zero, BitVec.toNat_add, BitVec.toNat_add]
    have d : (Disp.d32 0x328a).value.toNat = 0x328a := by decide
    have b : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
    rw [d, b, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact load_guard_of_read facts.rip (facts.read _ 1 (by rw [e]; omega) (by rw [e]; omega))
    (noMem _)

end ProvableZdr.Gate.Proof.QuietRest.Uncovered.Guard
