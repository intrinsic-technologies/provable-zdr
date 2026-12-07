import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseStack
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseZero
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.WeightsArm.Static
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Contracts.Coverage.StackOwn
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers
import ProvableZdr.Gate.Contracts.Receive.LoadSym

/-! The release loop only retries.

At a PID-1 saved call issued at the release sleep's SYSCALL `0x400349` (under the call at
`0x400f56`), every edge after PID 1's last step at `0x400f2f` is a `RetryEdge`: a PID-1 call on it
has no result, or is a `clock_nanosleep` interrupted with -4. Also no such edge is an own step at
`0x400f2f` or enters a site.

`loopRow` (anchors `0x400f2f` and the `je` at `0x400f5f`) gives the last anchor step. After it there
is no PID-1 completion: a completion shows PID 1 at `0x40034b`, off the row. If the anchor is the
`je`, it jumped back (`0x400f61` is off the row), so ZF was set by the `cmp rax,-4` before it
(`cmpRow`), RAX was -4, and RAX is the result of the last completion (`ret_completion`, the RET row
of `ReleaseZero`), whose saved call is again at `0x400349`: induction on the history length. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)

namespace Sub.SealSite
open Sub.Kept Pid1Entries.Phase

/-! ## The rows -/

/-- PID 1's positions in the release loop up to the sleep's SYSCALL. -/
def loopRow : Row where
  anchors := [.at 0x400f2f, .at 0x400f5f]
  live := [⟨0x400f36, 0x400f56, []⟩, ⟨0x400330, 0x400349, [0x400f56]⟩]

/-- The `je` after the `cmp rax,-4`. -/
def cmpRow : Row where
  anchors := [.at 0x400f5b]
  live := [.at 0x400f5f]

set_option maxRecDepth 100000 in
theorem loopRow_closed : loopRow.closed = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem cmpRow_closed : cmpRow.closed = true := by decide +kernel

theorem cmpRow_loop : ∀ p ∈ cmpRow.live ++ cmpRow.anchors, ∀ pc, p.lo ≤ pc → pc ≤ p.hi →
    loopPC pc = true := by
  intro p mem pc lo hi
  simp only [cmpRow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with rfl | rfl <;> simp_all [loopPC] <;> omega

/-- The only SYSCALL row on `loopRow`'s spans is the sleep's. -/
theorem loop_rows : Coverage.syscallRows.all (fun row =>
    !((loopRow.live ++ loopRow.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi))) ||
      row.1 == 0x400349) = true := by
  decide +kernel

theorem markers_off_loop : Sub.WeightsArm.markerPCs.all (fun m => !loopPC m) = true := by
  decide +kernel

theorem retRow_loop' : ∀ p ∈ retRow.live ++ retRow.anchors, ∀ pc, p.lo ≤ pc → pc ≤ p.hi →
    loopPC pc = true := by
  intro p mem pc lo hi
  simp only [retRow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> simp_all [loopPC] <;> omega

/-! ## Site markers -/

theorem site_none {y : Edge}
    (off : Control.selected y.before → y.before.RIP.toNat ∉ Sub.WeightsArm.markerPCs) :
    enterSite y.before = none := by
  cases mark : enterSite y.before with
  | none => rfl
  | some x =>
    obtain ⟨sel, mk⟩ := Sub.WeightsArm.enterSite_selected mark
    exact (off sel mk).elim

theorem site_of_loopPC {y : Edge}
    (loop : Control.selected y.before → ReleasePC.reached y.before.RIP.toNat = true →
      loopPC y.before.RIP.toNat = true) : enterSite y.before = none :=
  site_none fun sel mk => by
    have r := List.all_eq_true.mp markers_reached _ mk
    have o := List.all_eq_true.mp markers_off_loop _ mk
    rw [loop sel r] at o
    exact absurd o (by decide)

theorem site_of_pc {y : Edge} {pc : Nat} (ip : y.before.RIP.toNat = pc)
    (off : pc ∉ Sub.WeightsArm.markerPCs) : enterSite y.before = none :=
  site_none fun _ mk => off (ip ▸ mk)

/-- A row whose spans hold no site marker sees no site entry in its stay. -/
theorem site_of_stay {r : Row}
    (off : (r.live ++ r.anchors).all (fun p => Sub.WeightsArm.markerPCs.all
      (fun m => !(decide (p.lo ≤ m) && decide (m ≤ p.hi)))) = true)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge}
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ rest, enterSite y.before = none := by
  intro y mem
  apply site_none
  intro sel mk
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  obtain ⟨p, pm, lo, hi, _⟩ := stay a y b eq _ (here_capture sel)
    (List.all_eq_true.mp markers_reached _ mk)
  have := List.all_eq_true.mp (List.all_eq_true.mp off p pm) _ mk
  change p.lo ≤ y.before.RIP.toNat at lo
  change y.before.RIP.toNat ≤ p.hi at hi
  simp [lo, hi] at this

/-! ## The steps -/

theorem cmp_400f5b {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f5b) (step : Engine.step P s (.run i) = .next u es) :
    (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax == 0xfffffffffffffffc) := by
  have holds := (Census.F400980P2.row400f5b.step inv.endpoint.refined.machine sel pc step).1
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (s.regValue .rax) ((0xfc : BitVec 8).signExtend 64)).ZF :=
    holds.flags.2.2.2.1
  rw [zf, Receive.cmpSpec_zf]
  rfl

theorem cmp_next {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f5b) (step : Engine.step P s (.run i) = .next u es) : u.RIP = 0x400f5f := by
  obtain ⟨_, _, flow⟩ := Census.F400980P2.step400f5b inv sel pc step
  exact flow.1

theorem je_400f5f {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f5f) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧
      u.RIP = if (StatusFlags.ofRFLAGS s.RFLAGS).ZF then 0x400f4c else 0x400f61 := by
  obtain ⟨_, ext, _, dest⟩ := Receive.jumpForm_step_exact (.jcc8 4 0xeb)
    inv.endpoint.refined.machine sel (by rw [pc]; decide) (by rw [pc]; decide)
    (by rw [pc]; decide +kernel) step
  refine ⟨ext, ?_⟩
  rw [dest, pc, condHolds_4]
  split <;> decide

/-! ## The last completion before the loop test -/

theorem callStack_keep {pre : List Edge} :
    ∀ (L : List Edge), (∀ x ∈ L, parentInstruction x = none) → callStack (pre ++ L) = callStack pre
  | [], _ => by simp
  | x :: L, hL => by
    have rest := callStack_keep (pre := pre ++ [x]) L (fun y m => hL y (List.mem_cons_of_mem _ m))
    rw [show pre ++ x :: L = (pre ++ [x]) ++ L by simp, rest, callStack_snoc,
      Coverage.stackChange_of_peer (hL x List.mem_cons_self)]
    rfl

/-- At PID 1 selected on `0x400f5b`–`0x400f61`, RAX is the result of the last PID-1 completion, a
release sleep whose saved call was issued at `0x400349` under the call at `0x400f56`; after it
PID 1 makes no call and stays on loop PCs. -/
theorem ret_completion (parts : PartsOfInv) (blockedRes : BlockedShownByResume) {h t w}
    (inv : Invariant installed h t w) (sel : Control.selected t)
    (lo : 0x400f5b ≤ t.RIP.toNat) (hi : t.RIP.toNat ≤ 0x400f61) :
    ∃ pre e mid c task entry, h = pre ++ e :: mid ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 230 ∧
      c.result = some (t.regValue .rax).toInt ∧ Control.scrubContext e.before = none ∧
      e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      (Pid1Prov.savedIssueContext entry).RIP = 0x400349 ∧ [0x400f56] <+: callSites pre ∧
      (∀ x ∈ mid, ∀ c', x.call = some c' → c'.tid ≠ pid1) ∧
      (∀ x ∈ mid, Control.selected x.before → ReleasePC.reached x.before.RIP.toNat = true →
        loopPC x.before.RIP.toNat = true) := by
  have holdsR := Row.holds_of_regs retRow retRow_closed (by simp [retRow]) rfl (by simp [retRow])
    inv (parts inv) (parts.past inv)
  have onR : ∃ p ∈ retRow.live, onSpan h (ThreadContext.capture t) p :=
    ⟨⟨0x400f5b, 0x400f61, []⟩, by simp [retRow], lo, hi, List.nil_prefix⟩
  obtain ⟨h1, r0, w1, rest1, i1, hEq1, inv1, dec1, sel1, anch1, regs1, _, stay1, _⟩ :=
    holdsR _ (here_capture sel) onR
  have rax1 : t.regValue .rax = r0.after.regValue .rax := regs1 .rax (by simp [retRow])
  obtain ⟨ipR, chR⟩ : r0.before.RIP = 0x40034b ∧ [0x400f56] <+: callSites h1 := by
    rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [retRow, List.mem_singleton] at pm
      subst pm
      exact ⟨BitVec.eq_of_toNat_eq (rip_of_on pon).1, (rip_of_on pon).2⟩
    · simp [retRow] at pm
  have reach1 : Reached installed (h1 ++ r0 :: rest1) t := hEq1 ▸ inv.reached
  have step1 := (after_edge reach1).1
  rw [dec1] at step1
  have kept : r0.after.regValue .rax = r0.before.regValue .rax :=
    own_regs retRow_regsOK inv1 sel1 (by rw [ipR]; rfl) step1 .rax (by simp [retRow])
  have pos : parentAt r0.before 0x40034b := ⟨_, Control.activeContext sel1.1 sel1.2, ipR⟩
  obtain ⟨pre, e, idle, cursor, split2, src, stepE, arrived, changed, quiet, _⟩ :=
    last_arrival inv1 (by decide) pos
  have mi : MachineInv e.before := (parts src).machine
  have who : parentInstruction e = none := by
    cases hw : parentInstruction e with
    | none => rfl
    | some q =>
      obtain ⟨j, decE, selE, _⟩ := parentInstruction_source hw
      rw [decE] at stepE
      exact (own_not_40034b parts src selE stepE arrived).elim
  have hidden : Control.scrubContext e.before = none := by
    cases hid : Control.scrubContext e.before with
    | none => rfl
    | some ctx =>
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed src mi stepE who hid
      obtain ⟨c2, shown, rip⟩ := arrived
      rw [keep] at shown
      cases shown
      exact (changed ⟨who, _, hid, rip⟩).elim
  obtain ⟨task, entry, found, carries, ret⟩ := hidden_install src mi stepE hidden arrived
  obtain ⟨ctxE, shownE, _⟩ := arrived
  obtain ⟨c, callE, pidE⟩ := arrival_call parts blockedRes src stepE found carries shownE
  obtain ⟨task', entry', pc0, found', carries', ret0, row0, _, rip0⟩ := call_site mi callE pidE
  cases Option.some.inj (found.symm.trans found')
  cases carries_inj carries carries'
  have pcEq : pc0 = 0x400349 := by
    have two : pc0 + 2 = 0x40034b := ret0.symm.trans ret
    have := congrArg (fun x : BitVec 64 => x - 2) two
    simp only [BitVec.add_sub_cancel] at this
    exact this.trans (by decide)
  have nr230 : c.nr = 230 := by
    have r := List.all_eq_true.mp sleep_row _ row0
    rw [pcEq] at r
    simpa using r
  -- the result is RAX at the RET
  have peers : ∀ x ∈ idle, Control.scrubContext x.after = Control.scrubContext x.before := by
    intro x mem
    obtain ⟨none_, ⟨ctx, shown, _⟩, _⟩ := quiet x mem
    obtain ⟨left, right, part⟩ := List.append_of_mem mem
    have whole : h1 = (pre ++ e :: left) ++ x :: right := by simp [split2, part]
    obtain ⟨_, invX⟩ := inv_split inv1 whole
    have ran := Cleanup.reached_member_step inv1.reached
      (show x ∈ h1 by rw [whole]; exact List.mem_append_right _ List.mem_cons_self)
    rw [Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invX (parts invX).machine ran
      none_ shown, shown]
  have same := Cleanup.reached_observation_across Control.scrubContext (e := e)
    (show Reached installed ((pre ++ [e]) ++ idle) r0.before by
      rw [show (pre ++ [e]) ++ idle = h1 by simp [split2]]; exact inv1.reached) peers
  rw [shownE, Control.activeContext sel1.1 sel1.2] at same
  have ctxEq := Option.some.inj same
  have resE := Pid1Entries.result_of_visible callE pidE shownE
  rw [← ctxEq] at resE
  have value : (ThreadContext.capture r0.before).get .rax = t.regValue .rax :=
    (rax1.trans kept).symm
  rw [value] at resE
  -- the call stack at the source of the completion
  have chain : callStack h1 = callStack pre := by
    rw [split2]
    exact callStack_keep (e :: idle) (by
      intro x mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact who
      · exact (quiet x m).1)
  have chE : [0x400f56] <+: callSites pre := by
    unfold callSites
    rw [← chain]
    exact chR
  have rFacts := stay_facts parts retRow_loop' inv hEq1 stay1
  refine ⟨pre, e, idle ++ r0 :: rest1, c, task, entry, by simp [hEq1, split2], callE, pidE, nr230, resE,
    hidden, found, carries, by rw [rip0, pcEq], chE, ?_, ?_⟩
  · intro x mem c' call'
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with idleX | rfl | restX
    · obtain ⟨_, ⟨ctx, shown, _⟩, _⟩ := quiet x idleX
      exact no_call_of_shown shown call'
    · exact (no_call_of_run dec1 call').elim
    · exact (rFacts x restX).1 c' call'
  · intro x mem selX reached
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with idleX | rfl | restX
    · obtain ⟨_, ⟨ctx, shown, rip⟩, _⟩ := quiet x idleX
      rw [Control.activeContext selX.1 selX.2] at shown
      cases Option.some.inj shown
      change loopPC x.before.RIP.toNat = true
      rw [show x.before.RIP = 0x40034b from rip]
      rfl
    · rw [ipR]; rfl
    · exact (rFacts x restX).2 selX reached

/-! ## No completion after the loop row's anchor -/

theorem loop_no_completion (parts : PartsOfInv) {hist s w} (inv : Invariant installed hist s w)
    {ctx : ThreadContext} (here : Here s ctx) (away : ctx.RIP.toNat ≠ 0x40034b)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (split : hist = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ loopRow.live ++ loopRow.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ rest, ∀ c, y.call = some c → c.tid = pid1 → c.result = none := by
  intro y mem c call pid
  cases hres : c.result with
  | none => rfl
  | some n =>
    exfalso
    obtain ⟨a, b, eq⟩ := List.append_of_mem mem
    have splitY : hist = (h0 ++ e0 :: a) ++ y :: b := by rw [split, eq]; simp
    obtain ⟨_, invY⟩ := inv_split inv splitY
    obtain ⟨_, invA⟩ := after_inv inv splitY
    have reachY : Reached installed ((h0 ++ e0 :: a) ++ y :: b) s := splitY ▸ inv.reached
    obtain ⟨stepY, nextY⟩ := after_edge reachY
    obtain ⟨task, entry, pc, found, carries, ret, row, hereY, rip⟩ :=
      call_site (parts invY).machine call pid
    have reached := List.all_eq_true.mp rows_reached _ row
    dsimp only at reached
    obtain ⟨p, pm, lo, hi, _⟩ := stay a y b eq _ hereY (by rw [rip]; exact reached)
    rw [rip] at lo hi
    have pc49 : pc.toNat = 0x400349 := by
      have r := List.all_eq_true.mp loop_rows _ row
      have onAny : (loopRow.live ++ loopRow.anchors).any
          (fun q => decide (q.lo ≤ pc.toNat) && decide (pc.toNat ≤ q.hi)) = true :=
        List.any_eq_true.mpr ⟨p, pm, by simp [lo, hi]⟩
      dsimp only at r
      rw [onAny] at r
      simpa using r
    obtain ⟨ctx1, task', entry', shown, found', carries', crip⟩ :=
      completion_shown parts invY invA stepY call pid hres
    cases Option.some.inj (found.symm.trans found')
    cases carries_inj carries carries'
    have r1 : ctx1.RIP.toNat = 0x40034b := by
      rw [crip, ret, show pc = 0x400349 from BitVec.eq_of_toNat_eq pc49]
      rfl
    rcases nextY with ⟨rfl, sEq⟩ | ⟨z, post, rfl, zb⟩
    · have e1 := Here.unique here (sEq ▸ (Or.inl shown : Here y.after ctx1))
      rw [e1] at away
      exact away r1
    · obtain ⟨q, qm, onq⟩ := stay (a ++ [y]) z post (by rw [eq]; simp) ctx1
        (Or.inl (zb ▸ shown)) (by rw [r1]; decide +kernel)
      exact not_on_of_all (L := loopRow.live ++ loopRow.anchors) (by decide +kernel) r1 ⟨q, qm, onq⟩

/-! ## The retry edges -/

/-- The edges after PID 1's last step at `0x400f2f` retry: no PID-1 result other than an
interrupted sleep, no own step at `0x400f2f`, no site entry. -/
def RetryFrom (hist : List Edge) : Prop :=
  ∃ h0 e0 rest w0 i, hist = h0 ++ e0 :: rest ∧ Invariant installed h0 e0.before w0 ∧
    Control.selected e0.before ∧ e0.before.RIP = 0x400f2f ∧ e0.decision = .run i ∧
    (∀ y ∈ rest, RetryEdge y) ∧ (∀ y ∈ rest, ¬ Own2f y) ∧ (∀ y ∈ rest, enterSite y.before = none)

theorem retry_back (parts : PartsOfInv) (blockedRes : BlockedShownByResume) {hist s w}
    (ih : ∀ {hist' : List Edge} {s' w'}, hist'.length < hist.length → Invariant installed hist' s' w' →
      ∀ ctx', Here s' ctx' → ctx'.RIP.toNat = 0x400349 → [0x400f56] <+: callSites hist' →
      RetryFrom hist')
    (inv : Invariant installed hist s w) {ctx : ThreadContext} (here : Here s ctx)
    (ip : ctx.RIP.toNat = 0x400349) (ch : [0x400f56] <+: callSites hist) : RetryFrom hist := by
  have holds := Row.holds_regs loopRow loopRow_closed (fun _ m => by simp [loopRow] at m) rfl
    (fun _ m => by simp [loopRow] at m) inv
  have on : ∃ p ∈ loopRow.live, onSpan hist ctx p :=
    ⟨⟨0x400330, 0x400349, [0x400f56]⟩, by simp [loopRow],
      by show 0x400330 ≤ ctx.RIP.toNat; omega, by show ctx.RIP.toNat ≤ 0x400349; omega, ch⟩
  obtain ⟨h0, e0, w0, rest, i0, hEq, inv0, dec0, sel0, anch0, _, _, stay, last⟩ := holds ctx here on
  have step0 := (after_edge (hEq ▸ inv.reached)).1
  rw [dec0] at step0
  have noDone := loop_no_completion parts inv here (by omega) hEq stay
  have restRetry : ∀ y ∈ rest, RetryEdge y := fun y m c call pid => .inl (noDone y m c call pid)
  have rest2f : ∀ y ∈ rest, ¬ Own2f y := no2f_of_last (r := loopRow) (by simp [loopRow]) last
  have restSite : ∀ y ∈ rest, enterSite y.before = none :=
    site_of_stay (r := loopRow) (by decide +kernel) stay
  have anchPC : e0.before.RIP.toNat = 0x400f2f ∨ e0.before.RIP.toNat = 0x400f5f := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [loopRow, List.mem_cons, List.not_mem_nil, or_false] at pm
      rcases pm with rfl | rfl
      · exact .inl (rip_of_on pon).1
      · exact .inr (rip_of_on pon).1
    · simp [loopRow] at pm
  rcases anchPC with pc2f | pc5f
  · exact ⟨h0, e0, rest, w0, i0, hEq, inv0, sel0, BitVec.eq_of_toNat_eq pc2f, dec0, restRetry, rest2f,
      restSite⟩
  -- the anchor is the `je`: it jumped back
  have pcJ : e0.before.RIP = 0x400f5f := BitVec.eq_of_toNat_eq pc5f
  obtain ⟨extJ, destJ⟩ := je_400f5f inv0 sel0 pcJ step0
  have selJ : Control.selected e0.after := by unfold Control.selected; rw [extJ]; exact sel0
  have zf : (StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF = true := by
    cases hz : (StatusFlags.ofRFLAGS e0.before.RFLAGS).ZF with
    | true => rfl
    | false =>
      exfalso
      rw [hz] at destJ
      simp only [Bool.false_eq_true, ite_false] at destJ
      rcases (after_edge (hEq ▸ inv.reached)).2 with ⟨-, sEq⟩ | ⟨x, post, rfl, xb⟩
      · subst sEq
        have e1 := Here.unique here (here_capture selJ)
        have r := congrArg ThreadContext.RIP e1
        change ctx.RIP = e0.after.RIP at r
        rw [destJ] at r
        rw [r] at ip
        exact absurd ip (by decide)
      · obtain ⟨p, pm, onp⟩ := stay [] x post rfl _ (here_capture (xb ▸ selJ))
          (by show ReleasePC.reached x.before.RIP.toNat = true; rw [xb, destJ]; decide +kernel)
        exact not_on_of_all (L := loopRow.live ++ loopRow.anchors) (pc := 0x400f61) (by decide +kernel)
          (by show x.before.RIP.toNat = 0x400f61; rw [xb, destJ]; rfl) ⟨p, pm, onp⟩
  -- the `cmp` before the `je`
  obtain ⟨hc, ec, wc, restc, ic, hEqc, invc, selc, decc, stepc, ipc, _, _, _, stayc, _⟩ :=
    since_at cmpRow_closed rfl rfl rfl (point_calls rfl (by decide +kernel) (by decide +kernel)) rfl
      inv0 (here_capture sel0) ⟨_, List.mem_singleton_self _, on_point pc5f⟩
  have pcC : ec.before.RIP = 0x400f5b := BitVec.eq_of_toNat_eq ipc
  have selCA := selected_after Census.F400980P2.row400f5b invc selc stepc pcC
  have nextC := cmp_next invc selc pcC stepc
  have flags : e0.before.RFLAGS = ec.after.RFLAGS := by
    rcases next_own parts inv0 restc hEqc (Control.activeContext selCA.1 selCA.2) with
      same | ⟨mid, z, post', eqR, _, selZ, ⟨j, decZ⟩, capZ⟩
    · exact congrArg ThreadContext.RFLAGS
        (Option.some.inj ((Control.activeContext sel0.1 sel0.2).symm.trans same))
    · exfalso
      have ipZ : z.before.RIP = 0x400f5f := by
        have r := congrArg ThreadContext.RIP capZ
        change z.before.RIP = ec.after.RIP at r
        rw [r, nextC]
      have splitZ : hist = (hc ++ ec :: mid) ++ z :: (post' ++ e0 :: rest) := by
        rw [hEq, hEqc, eqR]; simp
      obtain ⟨_, invZ⟩ := inv_split inv splitZ
      have reachZ : Reached installed ((hc ++ ec :: mid) ++ z :: (post' ++ e0 :: rest)) s :=
        splitZ ▸ inv.reached
      obtain ⟨stepZ, afterZ⟩ := after_edge reachZ
      rw [decZ] at stepZ
      obtain ⟨extZ, destZ⟩ := je_400f5f invZ selZ ipZ stepZ
      have selZA : Control.selected z.after := by unfold Control.selected; rw [extZ]; exact selZ
      have offZ : z.after.RIP.toNat ≠ 0x400f5b ∧ z.after.RIP.toNat ≠ 0x400f5f := by
        rw [destZ]; split <;> decide
      rcases afterZ with ⟨nil, _⟩ | ⟨x, post, eqX, xb⟩
      · cases post' <;> simp at nil
      · cases post' with
        | nil =>
          obtain ⟨rfl, -⟩ := List.cons.inj eqX
          rw [xb] at pcJ
          exact offZ.2 (by rw [pcJ]; rfl)
        | cons x' post'' =>
          obtain ⟨hx, -⟩ := List.cons.inj eqX
          subst x'
          obtain ⟨p, pm, lo, hi, _⟩ := stayc (mid ++ [z]) x post'' (by rw [eqR]; simp) _
            (here_capture (xb ▸ selZA))
            (by
              show ReleasePC.reached x.before.RIP.toNat = true
              rw [xb, destZ]; split <;> decide +kernel)
          change p.lo ≤ x.before.RIP.toNat at lo
          change x.before.RIP.toNat ≤ p.hi at hi
          rw [xb] at lo hi
          simp only [cmpRow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at pm
          rcases pm with rfl | rfl
          · exact offZ.2 (by simp only [Span.at] at lo hi; omega)
          · exact offZ.1 (by simp only [Span.at] at lo hi; omega)
  have zfC := cmp_400f5b invc selc pcC stepc
  rw [← flags, zf] at zfC
  have raxC : ec.before.regValue .rax = 0xfffffffffffffffc := beq_iff_eq.mp zfC.symm
  -- the completion before the `cmp`
  obtain ⟨pre, e, mid, c, task, entry, hEqE, callE, pidE, nrE, resE, hiddenE, foundE, carriesE, ripE,
    chE, midCall, midLoop⟩ :=
    ret_completion parts blockedRes invc selc (by rw [pcC]; decide) (by rw [pcC]; decide)
  rw [raxC] at resE
  have res4 : c.result = some (-4) := by rw [resE]; rfl
  obtain ⟨_, invE⟩ := inv_split invc hEqE
  have lt : pre.length < hist.length := by
    rw [hEq, hEqc, hEqE]; simp only [List.length_append, List.length_cons]; omega
  obtain ⟨h0', e0', rest', w0', i0', hEq', inv0', sel0', pc0', dec0', retry', no2f', site'⟩ :=
    ih lt invE _ (.inr ⟨task, entry, foundE, carriesE, rfl⟩) (by rw [ripE]; rfl) chE
  have restcFacts := stay_facts parts cmpRow_loop inv0 hEqc stayc
  refine ⟨h0', e0', rest' ++ e :: (mid ++ ec :: (restc ++ e0 :: rest)), w0', i0', ?_, inv0', sel0',
    pc0', dec0', ?_, ?_, ?_⟩
  · rw [hEq, hEqc, hEqE, hEq']; simp
  · intro y mem
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with m | rfl | m | rfl | m | rfl | m
    · exact retry' y m
    · intro c' call' _
      cases Option.some.inj (callE.symm.trans call')
      exact .inr ⟨nrE, res4⟩
    · exact fun c' call' pid => (midCall y m c' call' pid).elim
    · exact fun c' call' _ => (no_call_of_run decc call').elim
    · exact fun c' call' pid => ((restcFacts y m).1 c' call' pid).elim
    · exact fun c' call' _ => (no_call_of_run dec0 call').elim
    · exact restRetry y m
  · intro y mem
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with m | rfl | m | rfl | m | rfl | m
    · exact no2f' y m
    · rintro ⟨_, selY, _⟩
      rw [Control.activeContext selY.1 selY.2] at hiddenE
      cases hiddenE
    · rintro ⟨_, selY, ipY⟩
      have l := midLoop y m selY (by rw [ipY]; decide +kernel)
      rw [ipY] at l
      exact absurd l (by decide)
    · rintro ⟨_, _, ipY⟩; rw [pcC] at ipY; exact absurd ipY (by decide)
    · rintro ⟨_, selY, ipY⟩
      have l := (restcFacts y m).2 selY (by rw [ipY]; decide +kernel)
      rw [ipY] at l
      exact absurd l (by decide)
    · rintro ⟨_, _, ipY⟩; rw [pcJ] at ipY; exact absurd ipY (by decide)
    · exact rest2f y m
  · intro y mem
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with m | rfl | m | rfl | m | rfl | m
    · exact site' y m
    · exact site_none fun selY _ => by
        rw [Control.activeContext selY.1 selY.2] at hiddenE
        cases hiddenE
    · exact site_of_loopPC (midLoop y m)
    · exact site_of_pc ipc (by decide +kernel)
    · exact site_of_loopPC ((restcFacts y m).2)
    · exact site_of_pc pc5f (by decide +kernel)
    · exact restSite y m

/-- `retry_back` by induction on the history length. -/
theorem retry_from (parts : PartsOfInv) (blockedRes : BlockedShownByResume) :
    ∀ n {hist s w}, hist.length ≤ n → Invariant installed hist s w → ∀ ctx, Here s ctx →
      ctx.RIP.toNat = 0x400349 → [0x400f56] <+: callSites hist → RetryFrom hist := by
  intro n
  induction n with
  | zero =>
    intro hist s w len inv ctx here ip ch
    exact retry_back parts blockedRes (fun lt => absurd lt (by omega)) inv here ip ch
  | succ n ihn =>
    intro hist s w len inv ctx here ip ch
    exact retry_back parts blockedRes
      (fun lt inv' ctx' here' ip' ch' => ihn (by omega) inv' ctx' here' ip' ch') inv here ip ch

end Sub.SealSite
end ProvableZdr.Gate.Proof
