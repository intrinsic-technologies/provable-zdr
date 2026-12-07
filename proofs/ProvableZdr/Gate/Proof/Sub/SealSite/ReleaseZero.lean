import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseSteps
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult

/-! The zero-result release sleep before the write setup (piece 4 (d)).

`release_zero`: PID 1 selected at `0x400f76`. Row `testRow` finds PID 1's last `test rax,rax` at
`0x400f61`; the `js` after it went on to `0x400f6a` (`0x4009a6` is off the row), so RAX was not
negative. Row `retRow` finds the last `ret` of the sleep wrapper before it, which keeps RAX. The
last arrival at that `ret` is the completion of PID 1's `clock_nanosleep` (no own instruction
lands there, `own_not_40034b`), a PID-1 call (`arrival_call`) whose result is RAX, so zero
(`pid1_sleep_result`). After it, no PID-1 call, and PID 1's own steps stay on the loop PCs. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.SealSite
open Sub.Kept

/-- The sleep wrapper's RET and `0x400f5b`–`0x400f76`. -/
def loopPC (pc : Nat) : Bool := pc == 0x40034b || (decide (0x400f5b ≤ pc) && decide (pc ≤ 0x400f76))

theorem rows_reached : Coverage.syscallRows.all (fun r => ReleasePC.reached r.1) = true := by
  decide +kernel

theorem rows_off_loop : Coverage.syscallRows.all (fun r => !loopPC r.1) = true := by decide +kernel

theorem reached_4009a6 : ReleasePC.reached 0x4009a6 = true := by decide +kernel

theorem sleep_row : Coverage.syscallRows.all (fun r => r.1 != 0x400349 || r.2 == 230) = true := by
  decide +kernel

/-- The edges of a row's stay clause, on loop PCs only, make no PID-1 call, and PID 1's own steps
there are at loop PCs. -/
theorem stay_facts (parts : PartsOfInv) {r : Row}
    (hr : ∀ p ∈ r.live ++ r.anchors, ∀ pc, p.lo ≤ pc → pc ≤ p.hi → loopPC pc = true)
    {hist : List Edge} {s w} (inv : Invariant installed hist s w) {h0 : List Edge} {e0 : Edge}
    {rest : List Edge} (split : hist = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ x ∈ rest, (∀ c, x.call = some c → c.tid ≠ pid1) ∧
      (Control.selected x.before → ReleasePC.reached x.before.RIP.toNat = true →
        loopPC x.before.RIP.toNat = true) := by
  intro x mem
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  have loop : ∀ ctx', Here x.before ctx' → ReleasePC.reached ctx'.RIP.toNat = true →
      loopPC ctx'.RIP.toNat = true := by
    intro ctx' here reached
    obtain ⟨p, pm, lo, hi, _⟩ := stay a x b eq ctx' here reached
    exact hr p pm _ lo hi
  refine ⟨fun c call pid => ?_, fun sel reached => loop _ (here_capture sel) reached⟩
  obtain ⟨_, invX⟩ := inv_split inv (show hist = (h0 ++ e0 :: a) ++ x :: b by simp [split, eq])
  obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
    call_site (parts invX).machine call pid
  have reached := List.all_eq_true.mp rows_reached _ row
  dsimp only at reached
  have onLoop := loop _ here (by rw [rip]; exact reached)
  rw [rip] at onLoop
  have off := List.all_eq_true.mp rows_off_loop _ row
  simp only [onLoop, Bool.not_true, Bool.false_eq_true] at off

private theorem testRow_loop : ∀ p ∈ testRow.live ++ testRow.anchors, ∀ pc, p.lo ≤ pc → pc ≤ p.hi →
    loopPC pc = true := by
  intro p mem pc lo hi
  simp only [testRow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp_all [loopPC] <;> omega

private theorem retRow_loop : ∀ p ∈ retRow.live ++ retRow.anchors, ∀ pc, p.lo ≤ pc → pc ≤ p.hi →
    loopPC pc = true := by
  intro p mem pc lo hi
  simp only [retRow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> simp_all [loopPC] <;> omega

/-- The zero-result completion of the release sleep, the last PID-1 call before `0x400f76`. -/
theorem release_zero (parts : PartsOfInv) (blockedRes : BlockedShownByResume) {h s w}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x400f76) :
    ∃ pre e post c, h = pre ++ e :: post ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 230 ∧
      c.result = some 0 ∧ Control.scrubContext e.before = none ∧
      (∀ x ∈ post, ∀ c', x.call = some c' → c'.tid ≠ pid1) ∧
      (∀ x ∈ post, Control.selected x.before → ReleasePC.reached x.before.RIP.toNat = true →
        loopPC x.before.RIP.toNat = true) := by
  -- the last TEST
  have holdsT := Row.holds_of_regs testRow testRow_closed (by simp [testRow]) rfl (by simp [testRow])
    inv (parts inv) (parts.past inv)
  have onT : ∃ p ∈ testRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400f6a, 0x400f76, []⟩, by simp [testRow],
      by show 0x400f6a ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400f76; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0, t0, w0, rest, i0, hEq, inv0, dec0, sel0, anch0, _, _, stay0, _⟩ :=
    holdsT _ (here_capture sel) onT
  have ip0 : t0.before.RIP = 0x400f61 := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [testRow, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [testRow] at pm
  have reach0 : Reached installed (h0 ++ t0 :: rest) s := hEq ▸ inv.reached
  have step0 := (after_edge reach0).1
  rw [dec0] at step0
  obtain ⟨u0, actual, ip1, ext1, sf1⟩ := test_400f61 inv0 sel0 ip0 i0
  obtain ⟨rfl, -⟩ := Step.Result.next.inj (step0.symm.trans actual)
  have selA : Control.selected t0.after := by unfold Control.selected; rw [ext1]; exact sel0
  -- the JS went on: RAX was not negative
  have msb0 : (t0.before.regValue .rax).msb = false := by
    cases hm : (t0.before.regValue .rax).msb with
    | false => rfl
    | true =>
      exfalso
      rcases next_own parts inv rest hEq (Control.activeContext selA.1 selA.2) with
        left | ⟨mid, z, post', eqR, _, selZ, ⟨j, decZ⟩, capZ⟩
      · have same := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans left)
        have r := congrArg ThreadContext.RIP same
        change s.RIP = t0.after.RIP at r
        rw [pc, ip1] at r
        exact absurd r (by decide)
      · have ipZ : z.before.RIP = 0x400f64 := by
          have r := congrArg ThreadContext.RIP capZ
          change z.before.RIP = t0.after.RIP at r
          rw [r, ip1]
        have flZ : z.before.RFLAGS = t0.after.RFLAGS := congrArg ThreadContext.RFLAGS capZ
        have splitZ : h = (h0 ++ t0 :: mid) ++ z :: post' := by simp [hEq, eqR]
        obtain ⟨_, invZ⟩ := inv_split inv splitZ
        have reachZ : Reached installed ((h0 ++ t0 :: mid) ++ z :: post') s := splitZ ▸ inv.reached
        obtain ⟨stepZ, afterZ⟩ := after_edge reachZ
        rw [decZ] at stepZ
        obtain ⟨extZ, destZ⟩ := js_400f64 invZ selZ ipZ stepZ
        rw [flZ, sf1, hm] at destZ
        simp only [ite_true] at destZ
        have selZA : Control.selected z.after := by unfold Control.selected; rw [extZ]; exact selZ
        rcases afterZ with ⟨_, rfl⟩ | ⟨x, post'', rfl, xb⟩
        · rw [destZ] at pc
          exact absurd pc (by decide)
        · have hx : Here x.before (ThreadContext.capture x.before) := here_capture (xb ▸ selZA)
          obtain ⟨p, mem, onp⟩ := stay0 (mid ++ [z]) x post'' (by simp [eqR]) _ hx
            (by show ReleasePC.reached x.before.RIP.toNat = true; rw [xb, destZ]; exact reached_4009a6)
          exact not_on_of_all (L := testRow.live ++ testRow.anchors) (pc := 0x4009a6) (by decide)
            (by show x.before.RIP.toNat = _; rw [xb, destZ]; rfl) ⟨p, mem, onp⟩
  -- the last RET of the sleep wrapper, which keeps RAX
  have holdsR := Row.holds_of_regs retRow retRow_closed (by simp [retRow]) rfl (by simp [retRow])
    inv0 (parts inv0) (parts.past inv0)
  have onR : ∃ p ∈ retRow.live, onSpan h0 (ThreadContext.capture t0.before) p :=
    ⟨⟨0x400f5b, 0x400f61, []⟩, by simp [retRow],
      by show 0x400f5b ≤ t0.before.RIP.toNat; rw [ip0]; decide,
      by show t0.before.RIP.toNat ≤ 0x400f61; rw [ip0]; decide, List.nil_prefix⟩
  obtain ⟨h1, r0, w1, rest1, i1, hEq1, inv1, dec1, sel1, anch1, regs1, _, stay1, _⟩ :=
    holdsR _ (here_capture sel0) onR
  have rax1 : t0.before.regValue .rax = r0.after.regValue .rax := regs1 .rax (by simp [retRow])
  have ipR : r0.before.RIP = 0x40034b := by
    rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [retRow, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [retRow] at pm
  have reach1 : Reached installed (h1 ++ r0 :: rest1) t0.before := hEq1 ▸ inv0.reached
  have step1 := (after_edge reach1).1
  rw [dec1] at step1
  have kept : r0.after.regValue .rax = r0.before.regValue .rax :=
    own_regs retRow_regsOK inv1 sel1 (by rw [ipR]; rfl) step1 .rax (by simp [retRow])
  -- the last arrival at the RET is the sleep's completion
  have pos : parentAt r0.before 0x40034b := ⟨_, Control.activeContext sel1.1 sel1.2, ipR⟩
  obtain ⟨pre, e, idle, cursor, split2, src, stepE, arrived, changed, quiet, _⟩ :=
    last_arrival inv1 (by decide) pos
  have mi : MachineInv e.before := (parts src).machine
  have hidden : Control.scrubContext e.before = none := by
    cases who : parentInstruction e with
    | some q =>
      obtain ⟨j, decE, selE, _⟩ := parentInstruction_source who
      rw [decE] at stepE
      exact (own_not_40034b parts src selE stepE arrived).elim
    | none =>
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
  obtain ⟨task', entry', found', carries', nrE⟩ := Pid1Entries.carried_of_call callE pidE
  cases Option.some.inj (found.symm.trans found')
  cases carries_inj carries carries'
  obtain ⟨pc0, ret0, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  have pcEq : pc0 = 0x400349 := by
    have two : pc0 + 2 = 0x40034b := ret0.symm.trans ret
    have := congrArg (fun x : BitVec 64 => x - 2) two
    simp only [BitVec.add_sub_cancel] at this
    exact this.trans (by decide)
  have row0 := List.all_eq_true.mp sleep_row _ regs.row
  rw [pcEq] at row0
  have nr230 : c.nr = 230 := by rw [nrE]; simpa using row0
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
  have value : (ThreadContext.capture r0.before).get .rax = t0.before.regValue .rax :=
    (rax1.trans kept).symm
  rw [value] at resE
  have nonneg : 0 ≤ (t0.before.regValue .rax).toInt := by
    rw [BitVec.toInt_eq_toNat_of_msb msb0]; omega
  have zero : c.result = some 0 := by
    rcases pid1_sleep_result mi (parts src).stop stepE callE pidE nr230 resE with z | neg
    · rw [resE, z]
    · omega
  -- after the completion
  have tFacts := stay_facts parts testRow_loop inv hEq stay0
  have rFacts := stay_facts parts retRow_loop inv0 hEq1 stay1
  refine ⟨pre, e, idle ++ r0 :: (rest1 ++ t0 :: rest), c, by simp [hEq, hEq1, split2], callE, pidE,
    nr230, zero, hidden, ?_, ?_⟩
  · intro x mem c' call'
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with idleX | rfl | restX | rfl | restX
    · obtain ⟨_, ⟨ctx, shown, _⟩, _⟩ := quiet x idleX
      exact no_call_of_shown shown call'
    · exact (no_call_of_run dec1 call').elim
    · exact (rFacts x restX).1 c' call'
    · exact (no_call_of_run dec0 call').elim
    · exact (tFacts x restX).1 c' call'
  · intro x mem selX reached
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with idleX | rfl | restX | rfl | restX
    · obtain ⟨_, ⟨ctx, shown, rip⟩, _⟩ := quiet x idleX
      rw [Control.activeContext selX.1 selX.2] at shown
      cases Option.some.inj shown
      change loopPC x.before.RIP.toNat = true
      rw [show x.before.RIP = 0x40034b from rip]
      rfl
    · rw [ipR]; rfl
    · exact (rFacts x restX).2 selX reached
    · rw [ip0]; rfl
    · exact (tFacts x restX).2 selX reached

end Sub.SealSite
end ProvableZdr.Gate.Proof
