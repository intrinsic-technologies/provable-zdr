import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WeightsSrc.MidRow

/-! # From main's `cmpb` at `0x400e23` back to `gate_phase`'s chunk test at `0x403221`

PID 1 selected at `0x400e23` (main's `cmpb $3` on the state byte, after the WEIGHTS record
call): `exit_lane` returns PID 1's step at the `jne` at `0x403221` under the WEIGHTS chain, with
the session keys `[0x451060, 0x451080)` at `s` equal to those at its source. It is the twin of
`tail_lane` for both outcomes of that `jne`:

* back from `0x400e23` to the `js` at `0x400e1d` (fell through: SF clear) and the `test %rax,%rax`
  at `0x400e1a` (`rax` non-negative);
* `tailRT3`, `tailRT2`, `tailRT1` carry `rax` and the record bytes `Q4` back to the result store;
  `-1` at `0x4057dd` is excluded by the sign, so it is `0` at `0x402bd8`;
* `tailRL` reaches the not-last exit (the `jne` at `0x403221`, taken) or the state-3 store at
  `0x4032bb`;
* from `0x4032bb`, `exitRow` goes back to the same `jne`, not taken: the wrapping-key wipe
  (`0x403227..0x403290`), the fd word (`0x40329e`), and the model file's close
  (`0x4032ad` → `0x400220..0x400234`, `nr 3`) keep the keys.

`exitRow`'s stores go through `rbx = 0x44e040` (`Session.Src.rbx_at`), so they are by hand; its
only syscall is the close, which writes no user memory. Everything runs on the source facts. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Sub.Kept Pid1Entries.Weights

/-! ## The row from the chunk test's fall-through to the state-3 store -/

def exitRow : Row where
  anchors := [.at 0x403221 chain]
  live := [⟨0x403227, 0x4032bb, chain⟩, ⟨0x400220, 0x400234, [0x4032ad, 0x400020, 0x400dbe]⟩]
  dead := beforeReady.dead
  bytes := [(0x451060, 0x451080)]
  byHand := [0x403227, 0x40322e, 0x403235, 0x40323c, 0x403243, 0x40324a, 0x403251, 0x403258,
    0x40325f, 0x403266, 0x40326d, 0x403274, 0x40327b, 0x403282, 0x403289, 0x403290, 0x40329e,
    0x4032bb]

set_option maxRecDepth 100000 in
theorem exitRow_closed : exitRow.closed = true := by decide +kernel

theorem exit_bounds {a : Nat} (q : exitRow.Q a) : 0x451060 ≤ a ∧ a < 0x451080 := by
  obtain ⟨p, mem, lo, hi⟩ := q
  simp only [exitRow, List.mem_singleton] at mem
  subst mem
  exact ⟨lo, hi⟩

/-! ## Stores by hand -/

/-- `rbx` is `0x44e040` on `gate_phase`'s WEIGHTS handler. -/
theorem rbx_handler {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {pc : Nat} (ip : s.RIP.toNat = pc) (lo : 0x403111 ≤ pc)
    (hi : pc ≤ 0x4032bb) : s.regValue .rbx = 0x44e040 :=
  Session.Src.rbx_at h.length (Nat.le_refl _) inv src (PhaseSrc.ctxOf s) (PhaseSrc.here_of sel)
    ⟨⟨0x403111, 0x4032bb, []⟩, by decide, on_live _ ip lo hi List.nil_prefix⟩

/-- A store `disp(%rbx)` of `wd` bytes on the handler lies above the keys. -/
theorem rbx_store_keeps {p disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec p (.regDisp 3 disp wd))
    (lo : 0x403111 ≤ p.toNat) (hi : p.toNat ≤ 0x4032bb)
    (above : 0x451080 ≤ 0x44e040 + disp.toNat) (fits : 0x44e040 + disp.toNat + wd < 2 ^ 64)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = p.toNat)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, exitRow.Q a → Control.gateByte u a = Control.gateByte s a := by
  have rbx := rbx_handler inv src sel ip lo hi
  have g : WriteCensus.gpr64 s 3 = 0x44e040 := rbx
  have e1 : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
  refine keep_of_regDispQ (Q := exitRow.Q) spec inv sel (BitVec.eq_of_toNat_eq ip) step ?_ ?_
  · rw [g, e1]; exact fits
  · intro j hj qj
    rw [g, e1] at qj
    have := exit_bounds qj
    omega

theorem exitRow_hand : ∀ pc ∈ exitRow.byHand, OwnStepKeepsS exitRow pc := by
  intro pc mem h s w i u es inv src sel ip _ step
  simp only [exitRow, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403227 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write40322e (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403235 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write40323c (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403243 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write40324a (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403251 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403258 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write40325f (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403266 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write40326d (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403274 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write40327b (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403282 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403289 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write403290 (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write40329e (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step
  · exact rbx_store_keeps WriteCensus.W4011a0P08.write4032bb (by decide) (by decide) (by decide)
      (by decide) inv src sel (by rw [ip]; rfl) step

/-! ## Calls: the close only -/

set_option maxRecDepth 100000 in
theorem exit_sys : exitRow.live.all (fun span => Coverage.syscallRows.all (fun row =>
    !span.has row.1 || decide (row.2 = 3))) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem exit_crypto : exitRow.live.all (fun span => ReleasePC.cryptoCalls.all (fun row =>
    !span.has row.1)) = true := by decide +kernel

/-- The model file's close is the only syscall within the row; it writes no user memory. -/
theorem exit_closeCall {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    {p : Span} (mem : p ∈ exitRow.live) {h} (on : onSpan h (Pid1Prov.savedIssueContext entry) p) :
    Extra.CallWriteBounds exitRow.Q s entry := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp exit_sys p mem) _
    (PhaseSrc.saved_row mi found carries)
  rw [Bool.or_eq_true] at yes
  rcases yes with off | nr
  · simp only [Bool.not_eq_true'] at off
    exact (PhaseSrc.not_has off on.1 on.2.1).elim
  · change decide ((Engine.syscallNumber entry.context).toNat = 3) = true at nr
    simp [Extra.CallWriteBounds, AvoidRel.SyscallWriteDisjoint, of_decide_eq_true nr]

theorem exitRow_calls : ∀ p ∈ exitRow.live, CallMissesS exitRow p := by
  intro p mem
  exact {
    pending := fun _ src call on => by
      obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
      exact exit_closeCall src.machine found (.inl phase) mem on
    blocked := fun _ src _ _ wait found phase on =>
      src.extra.stop.pid1_blocked_write_disjoint found phase
        (exit_closeCall src.machine found (.inr (.inl ⟨wait, phase⟩)) mem on)
    crypto := fun {h w im e ret} _ _ call on _ _ => by
      have off := List.all_eq_true.mp (List.all_eq_true.mp exit_crypto p mem) _ call.call
      dsimp only at off
      simp only [Bool.not_eq_true'] at off
      exact (PhaseSrc.not_has off on.1 on.2.1).elim }

theorem exitRow_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    exitRow.Holds h s :=
  holds_srcS exitRow exitRow_closed exitRow_hand exitRow_calls
    (fun p mem => Never.toS (beforeReady_dead p mem)) inv src

/-! ## The lane -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
/-- **The lane back to the chunk test.** PID 1 selected at `0x400e23`: the history holds PID 1's
step at the `jne` at `0x403221` under the WEIGHTS chain (taken on the not-last exit, not taken
before the state-3 store), and the session keys at `s` are those at its source. -/
theorem exit_lane {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400e23) :
    ∃ hd ed tl wd i', h = hd ++ ed :: tl ∧ Invariant installed hd ed.before wd ∧
      ed.decision = .run i' ∧ Control.selected ed.before ∧ ed.before.RIP = 0x403221 ∧
      Engine.step P ed.before (.run i') = .next ed.after ed.events ∧ chain <+: callSites hd ∧
      (∀ a, 0x451060 ≤ a → a < 0x451080 → Control.gateByte s a = Control.gateByte ed.before a) := by
  -- Back to the `js` at `0x400e1d`, which fell through.
  obtain ⟨h2, e2, i2, j2, w2, split2, inv2, dec2, sel2, ip2, st2, quiet2, cap2⟩ :=
    back_step inv src sel pc clear_400e23 (by decide +kernel) (by decide)
  have src2 : SourceFacts h2 e2.before := src_prefix src split2
  obtain ⟨ext2, _, _, rip2⟩ := Sub.MTruncate.jcc32_exec (p := 0x400e1d) (cc := 8) (d := 0x328)
    (T := 0x40114b) (F := 0x400e23) inv2.endpoint.refined.machine sel2 ip2
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) st2
  have cap2' := cap2 (selected_ext ext2 sel2)
  have at2 : e2.after.RIP = 0x400e23 := (SlotLoops.rip_of_cap cap2').symm.trans pc
  have sf2 : (StatusFlags.ofRFLAGS e2.before.RFLAGS).SF = false := by
    cases c : condHolds 8 (StatusFlags.ofRFLAGS e2.before.RFLAGS) with
    | false => rw [cond8] at c; exact c
    | true =>
      rw [c] at rip2
      simp only [ite_true] at rip2
      exact absurd (at2.symm.trans rip2) (by decide)
  -- Back to the `test %rax,%rax` at `0x400e1a`: `rax` is non-negative there.
  obtain ⟨h3, e3, i3, j3, w3, split3, inv3, dec3, sel3, ip3, st3, quiet3, cap3⟩ :=
    back_step inv2 src2 sel2 ip2 clear_400e1d (by decide +kernel) (by decide)
  have src3 : SourceFacts h3 e3.before := src_prefix src2 split3
  have m3 := inv3.endpoint.refined.machine
  have sf3 : (StatusFlags.ofRFLAGS e3.after.RFLAGS).SF =
      (e3.before.regValue .rax &&& e3.before.regValue .rax).msb :=
    (F400980P1.row400e1a.step m3 sel3 ip3 st3).1.flags.2.2.2.2.1
  have ext3 : e3.after.external = e3.before.external :=
    (plain F400980P1.row400e1a m3 sel3 ip3 st3 (fun _ => rfl)).2
  have cap3' := cap3 (selected_ext ext3 sel3)
  have msb3 : (e3.before.regValue .rax).msb = false := by
    rw [← SlotLoops.flags_of_cap cap3', sf2, BitVec.and_self] at sf3
    exact sf3.symm
  -- The row `tailRT3` at `s` and at the `test`: one anchor.
  have n3 : e3.before.RIP.toNat = 0x400e1a := by rw [ip3]; rfl
  have ns : s.RIP.toNat = 0x400e23 := by rw [pc]; rfl
  have S0 := tailRT3_holds inv src (PhaseSrc.ctxOf s) (PhaseSrc.here_of sel)
    ⟨⟨0x400dc3, 0x400e2a, []⟩, by decide, on_live _ ns (by decide) (by decide) List.nil_prefix⟩
  have S3 := tailRT3_holds inv3 src3 (PhaseSrc.ctxOf e3.before) (PhaseSrc.here_of sel3)
    ⟨⟨0x400dc3, 0x400e2a, []⟩, by decide, on_live _ n3 (by decide) (by decide) List.nil_prefix⟩
  have offA : ∀ pc' : Nat, pc' ≠ 0x400043 →
      tailRT3.anchors.all (fun p => !(decide (p.lo ≤ pc') && decide (pc' ≤ p.hi))) = true := by
    intro pc' ne
    simp only [tailRT3, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
    omega
  have splitAll : h = h3 ++ e3 :: (i3 ++ e2 :: i2) := by
    rw [split2, split3]; simp
  have n2 : e2.before.RIP.toNat = 0x400e1d := by rw [ip2]; rfl
  have fresh3 : ∀ y ∈ e3 :: (i3 ++ e2 :: i2), ∀ g, ¬ AnchorRun tailRT3 g y := by
    intro y mem g
    simp only [List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | m' | rfl | m'
    · exact not_anchor_pc rfl n3 (offA _ (by decide)) g
    · exact not_anchor_quiet (quiet3 y m') g
    · exact not_anchor_pc rfl n2 (offA _ (by decide)) g
    · exact not_anchor_quiet (quiet2 y m') g
  obtain ⟨regs3, _⟩ := since_back splitAll S0 S3 fresh3
  have raxS : s.regValue .rax = e3.before.regValue .rax := regs3 .rax (by decide)
  -- Hop 1: `tailRT3`'s anchor, `mov %r11,%rax` at `0x400043`.
  obtain ⟨ha, ea, wa, resta, ia, splitA, invA, decA, selA, anchA, regsA, bytesA, _, _⟩ := S0
  obtain ⟨pA, pAm, onA⟩ := anchor_on rfl anchA
  simp only [tailRT3, List.mem_singleton] at pAm
  subst pAm
  have ipA : ea.before.RIP = 0x400043 := pc_of_on onA
  have stepA := PhaseSrc.anchor_step inv splitA decA
  have mA := invA.endpoint.refined.machine
  have movA : ea.after.regValue .rax = ea.before.regValue .r11 :=
    (F400014.row400043.step mA selA ipA stepA).1.writes
  have extA : ea.after.external = ea.before.external :=
    (plain F400014.row400043 mA selA ipA stepA (fun _ => rfl)).2
  have srcA : SourceFacts ha ea.before := src_prefix src splitA
  have raxA : s.regValue .rax = ea.after.regValue .rax := regsA .rax (by decide)
  -- Hop 2: `tailRT2`'s anchor, `mov %rax,%r11` at `0x40002a`.
  obtain ⟨hb, eb, wb, restb, ib, splitB, invB, decB, selB, anchB, regsB, bytesB, _, _⟩ :=
    tailRT2_holds invA srcA (PhaseSrc.ctxOf ea.before) (PhaseSrc.here_of selA)
      ⟨⟨0x40002d, 0x400043, [0x400dbe]⟩, by decide,
        on_of_at _ onA (by decide) (by decide) (List.prefix_refl _)⟩
  obtain ⟨pB, pBm, onB⟩ := anchor_on rfl anchB
  simp only [tailRT2, List.mem_singleton] at pBm
  subst pBm
  have ipB : eb.before.RIP = 0x40002a := pc_of_on onB
  have stepB := PhaseSrc.anchor_step invA splitB decB
  have mB := invB.endpoint.refined.machine
  have movB : eb.after.regValue .r11 = eb.before.regValue .rax :=
    (F400014.row40002a.step mB selB ipB stepB).1.writes
  have extB : eb.after.external = eb.before.external :=
    (plain F400014.row40002a mB selB ipB stepB (fun _ => rfl)).2
  have srcB : SourceFacts hb eb.before := src_prefix srcA splitB
  have r11B : ea.before.regValue .r11 = eb.after.regValue .r11 := regsB .r11 (by decide)
  -- Hop 3: `tailRT1`'s anchor, the result store.
  obtain ⟨hc, ec, wc, restc, ic, splitC, invC, decC, selC, anchC, regsC, bytesC, _, _⟩ :=
    tailRT1_holds invB srcB (PhaseSrc.ctxOf eb.before) (PhaseSrc.here_of selB)
      ⟨⟨0x400025, 0x40002a, [0x400dbe]⟩, by decide,
        on_of_at _ onB (by decide) (by decide) (List.prefix_refl _)⟩
  have raxB : eb.before.regValue .rax = ec.after.regValue .rax := regsC .rax (by decide)
  have stepC := PhaseSrc.anchor_step invB splitC decC
  have mC := invC.endpoint.refined.machine
  have srcC : SourceFacts hc ec.before := src_prefix srcB splitC
  obtain ⟨pC, pCm, onC⟩ := anchor_on rfl anchC
  simp only [tailRT1, List.mem_cons, List.not_mem_nil, or_false] at pCm
  rcases pCm with rfl | rfl
  · -- `-1` at `0x4057dd`: excluded by the sign at the `test`.
    have ipC : ec.before.RIP = 0x4057dd := pc_of_on onC
    have neg : ec.after.regValue .rax = -1 := (F4011a0P18.row4057dd.step mC selC ipC stepC).1.writes
    have chainEq : e3.before.regValue .rax = -1 := by
      rw [← raxS, raxA, movA, r11B, movB, raxB, neg]
    rw [chainEq] at msb3
    exact absurd msb3 (by decide)
  have ipC : ec.before.RIP = 0x402bd8 := pc_of_on onC
  have extC : ec.after.external = ec.before.external :=
    fast_ext F4011a0P06.row402bd8 mC selC ipC stepC
  -- Hop 4: `tailRL`'s anchor, the not-last exit or the state-3 store.
  obtain ⟨hd, ed, wd, restd, id, splitD, invD, decD, selD, anchD, _, bytesD, _, _⟩ :=
    tailRL_holds invC srcC (PhaseSrc.ctxOf ec.before) (PhaseSrc.here_of selC)
      ⟨.at 0x402bd8 chain, by decide, onC⟩
  have stepD := PhaseSrc.anchor_step invC splitD decD
  have mD := invD.endpoint.refined.machine
  have srcD : SourceFacts hd ed.before := src_prefix srcC splitD
  -- The record bytes from `s` back to the anchor's result.
  have keep : ∀ a, Q4a a → Control.gateByte s a = Control.gateByte ed.after a := by
    intro a q
    rw [bytesA a q, gateByte_ext extA, bytesB a q, gateByte_ext extB, bytesC a q,
      gateByte_ext extC, bytesD a q]
  have keys : ∀ a, 0x451060 ≤ a → a < 0x451080 → Q4a a :=
    fun a lo hi => ⟨(0x451060, 0x451080), by simp [Q4], lo, hi⟩
  have splitH : h = hd ++ ed :: (restd ++ ec :: (restc ++ eb :: (restb ++ ea :: resta))) := by
    rw [splitA, splitB, splitC, splitD]; simp
  obtain ⟨pD, pDm, onD⟩ := anchor_on rfl anchD
  simp only [tailRL, List.mem_cons, List.not_mem_nil, or_false] at pDm
  rcases pDm with rfl | rfl
  · -- The not-last exit at `0x403221`: the `jne` stores nothing.
    have ipD : ed.before.RIP = 0x403221 := pc_of_on onD
    obtain ⟨_, extD, _, _⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xfffff9b1) mD selD
      (by rw [ipD]; decide) (by rw [ipD]; decide) (by rw [ipD]; decide +kernel) stepD
    exact ⟨hd, ed, _, wd, id, splitH, invD, decD, selD, ipD, stepD, onD.2.2,
      fun a lo hi => (keep a (keys a lo hi)).trans (gateByte_ext extD a)⟩
  · -- The state-3 store at `0x4032bb`: back along `exitRow` to the `jne`, not taken.
    have ipD : ed.before.RIP = 0x4032bb := pc_of_on onD
    have nD : ed.before.RIP.toNat = 0x4032bb := by rw [ipD]; rfl
    have storeD : ∀ a, exitRow.Q a → Control.gateByte ed.after a = Control.gateByte ed.before a :=
      rbx_store_keeps WriteCensus.W4011a0P08.write4032bb (by decide) (by decide) (by decide)
        (by decide) invD srcD selD (by rw [nD]; rfl) stepD
    obtain ⟨he, ee, we, reste, ie, splitE, invE, decE, selE, anchE, _, bytesE, _, _⟩ :=
      exitRow_holds invD srcD (PhaseSrc.ctxOf ed.before) (PhaseSrc.here_of selD)
        ⟨⟨0x403227, 0x4032bb, chain⟩, by decide, on_live _ nD (by decide) (by decide) onD.2.2⟩
    obtain ⟨pE, pEm, onE⟩ := anchor_on rfl anchE
    simp only [exitRow, List.mem_singleton] at pEm
    subst pEm
    have ipE : ee.before.RIP = 0x403221 := pc_of_on onE
    have stepE := PhaseSrc.anchor_step invD splitE decE
    obtain ⟨_, extE, _, _⟩ := Receive.jumpForm_step_exact (.jcc32 5 0xfffff9b1)
      invE.endpoint.refined.machine selE
      (by rw [ipE]; decide) (by rw [ipE]; decide) (by rw [ipE]; decide +kernel) stepE
    refine ⟨he, ee, reste ++ ed :: (restd ++ ec :: (restc ++ eb :: (restb ++ ea :: resta))), we, ie,
      ?_, invE, decE, selE, ipE, stepE, onE.2.2, fun a lo hi => ?_⟩
    · rw [splitH, splitE]; simp
    · have q : exitRow.Q a := ⟨(0x451060, 0x451080), by simp [exitRow], lo, hi⟩
      rw [keep a (keys a lo hi), storeD a q, bytesE a q, gateByte_ext extE a]

end ProvableZdr.Gate.Proof.Pid1Entries.WeightsSrc
