import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseZero
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseMonitor
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400980P2

/-! The reply frame in flight at the write setup `0x400f76` (piece 4 (d)).

`release_sending`: PID 1 selected at `0x400f76` with the reply site current. Then the session
sends the frame `f` whose encoding is in the record at `0x5510e1`, and RDX is its length:
`∃ f next, phase = .sending f next ∧ bytesAt s 0x5510e1 f.encode ∧ rdx = f.encode.size`
(`Sending h s (s.regValue .rdx)`).

* `frame_window`: the last reply AES call, the waiting phase before it, and the window after it.
* `release_zero`: the last PID-1 call is a `clock_nanosleep` returning zero, with PID-1 call-free
  edges after it. It comes after the AES return (`sleep_after_return`): before it, PID 1 is
  shown, and the AES CALL at `0x40659f` is not a loop PC.
* `window_sleep`: in the window, a completed PID-1 call is a `clock_nanosleep`. Its issuing
  context is on `sendRow`'s spans, where the only SYSCALLs are the sleep (`0x400349`) and the
  write (`0x40016e`). A completed write shows PID 1 at `0x400170`, which is off the spans.
* `release_window_sleep` then gives the `.sending` phase. RDX is `0x3641` from the last
  `mov edx,0x3641` (`rdxRow`), the length of a reply frame (`Wire.reply_write_length`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.SealSite
open Sub.Kept

/-! ## The zero sleep comes after the AES return -/

theorem reached_40659f : ReleasePC.reached 0x40659f = true := by decide +kernel

/-- The zero-result sleep of `release_zero` is in the window after the AES return. -/
theorem sleep_after_return {h s pre call inside e0 rest0 pre' e post'}
    (win : SendWindow h s pre call inside e0 rest0) (split : h = pre' ++ e :: post')
    (hidden : Control.scrubContext e.before = none)
    (loop : ∀ x ∈ post', Control.selected x.before → ReleasePC.reached x.before.RIP.toNat = true →
      loopPC x.before.RIP.toNat = true) :
    ∃ a, rest0 = a ++ e :: post' := by
  have shown : ∀ {x : Edge}, Control.selected x.before → x ≠ e := by
    rintro x sel rfl
    rw [Control.activeContext sel.1 sel.2] at hidden
    cases hidden
  have eq := win.split.symm.trans split
  rcases List.append_eq_append_iff.mp eq with ⟨a', _, hrest⟩ | ⟨c', _, hpost⟩
  · rcases List.cons_eq_append_iff.mp hrest with ⟨_, h2⟩ | ⟨a'', _, h3⟩
    · exact absurd (List.cons.inj h2).1.symm (shown win.callSel)
    · rcases List.append_eq_append_iff.mp h3 with ⟨a3, _, h5⟩ | ⟨c3, h4, h5⟩
      · rcases List.cons_eq_append_iff.mp h5 with ⟨_, h6⟩ | ⟨a4, _, h7⟩
        · exact absurd (List.cons.inj h6).1.symm (shown win.retSel)
        · exact ⟨a4, h7⟩
      · rcases List.cons_eq_append_iff.mp h5 with ⟨_, h6⟩ | ⟨c4, hc, _⟩
        · exact absurd (List.cons.inj h6).1 (shown win.retSel)
        · subst hc
          exact absurd rfl (shown (win.window e (by rw [h4]; simp)).selected)
  · rcases List.cons_eq_append_iff.mp hpost with ⟨_, h2⟩ | ⟨as', _, h3⟩
    · exact absurd (List.cons.inj h2).1 (shown win.callSel)
    · exfalso
      have mem : call ∈ post' := by rw [h3]; simp
      have ip : call.before.RIP.toNat = 0x40659f := by rw [win.callPC]; rfl
      have l := loop call mem win.callSel (by rw [ip]; exact reached_40659f)
      rw [ip] at l
      exact absurd l (by decide)

/-! ## In the window, PID 1's completed calls are sleeps -/

/-- On `sendRow`'s spans the only measured SYSCALLs are the sleep and the write. -/
theorem send_rows_calls : Coverage.syscallRows.all (fun r =>
    !(sendRow.live ++ sendRow.anchors).any (fun p => decide (p.lo ≤ r.1) && decide (r.1 ≤ p.hi)) ||
      (r.1 == 0x400349 && r.2 == 230) || r.1 == 0x40016e) = true := by decide +kernel

theorem off_400170 : (sendRow.live ++ sendRow.anchors).all
    (fun p => !(decide (p.lo ≤ 0x400170) && decide (0x400170 ≤ p.hi))) = true := by decide +kernel

theorem reached_400170 : ReleasePC.reached 0x400170 = true := by decide +kernel

/-- A completed PID-1 call of an edge of the window that another edge of the window follows is a
`clock_nanosleep`. -/
theorem window_sleep (parts : PartsOfInv) {h s w pre call inside e0 rest0}
    (inv : Invariant installed h s w) (win : SendWindow h s pre call inside e0 rest0)
    {a t : List Edge} {y : Edge} (eq : rest0 = a ++ y :: t) (more : t ≠ []) : SleepEdge y := by
  intro c call' pid
  cases hres : c.result with
  | none => exact .inl rfl
  | some n =>
    right
    obtain ⟨z, b, rfl⟩ : ∃ z b, t = z :: b := by
      cases t with
      | nil => exact (more rfl).elim
      | cons z b => exact ⟨z, b, rfl⟩
    have splitY : h = (pre ++ call :: (inside ++ e0 :: a)) ++ y :: z :: b := by
      rw [win.split, eq]; simp
    have splitZ : h = ((pre ++ call :: (inside ++ e0 :: a)) ++ [y]) ++ z :: b := by
      rw [splitY]; simp
    obtain ⟨_, invY⟩ := inv_split inv splitY
    obtain ⟨_, invZ⟩ := inv_split inv splitZ
    have reachY : Reached installed ((pre ++ call :: (inside ++ e0 :: a)) ++ y :: z :: b) s :=
      splitY ▸ inv.reached
    obtain ⟨stepY, nextY⟩ := after_edge reachY
    have zb : z.before = y.after := by
      rcases nextY with ⟨h0, _⟩ | ⟨x, post, e1, xb⟩
      · cases h0
      · obtain ⟨rfl, -⟩ := List.cons.inj e1
        exact xb
    obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
      call_site (parts invY).machine call' pid
    have reached := List.all_eq_true.mp rows_reached _ row
    dsimp only at reached
    obtain ⟨p, pm, lo, hi, _⟩ := win.stay a y (z :: b) eq _ here (by rw [rip]; exact reached)
    rw [rip] at lo hi
    have cls := List.all_eq_true.mp send_rows_calls _ row
    have onSpans : (sendRow.live ++ sendRow.anchors).any
        (fun p => decide (p.lo ≤ pc.toNat) && decide (pc.toNat ≤ p.hi)) = true :=
      List.any_eq_true.mpr ⟨p, pm, by simp [lo, hi]⟩
    dsimp only at cls
    rw [onSpans] at cls
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at cls
    rcases cls with ⟨_, nr⟩ | write
    · exact nr
    · exfalso
      have invA : Invariant installed ((pre ++ call :: (inside ++ e0 :: a)) ++ [y]) y.after _ :=
        zb ▸ invZ
      obtain ⟨ctx, task', entry', shown, found', carries', crip⟩ :=
        completion_shown parts invY invA stepY call' pid hres
      cases Option.some.inj (found.symm.trans found')
      cases carries_inj carries carries'
      have pcEq : pc = 0x40016e := BitVec.eq_of_toNat_eq write
      have r170 : ctx.RIP.toNat = 0x400170 := by rw [crip, ret, pcEq]; rfl
      obtain ⟨p', pm', onp'⟩ := win.stay (a ++ [y]) z b (by rw [eq]; simp) ctx
        (.inl (zb ▸ shown)) (by rw [r170]; exact reached_400170)
      exact not_on_of_all off_400170 r170 ⟨p', pm', onp'⟩

/-! ## RDX -/

/-- `mov edx,0x3641` at `0x400f71`. -/
theorem mov_400f71 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400f71) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = 0x3641 := by
  have holds := (Census.F400980P2.row400f71.step inv.endpoint.refined.machine sel pc step).1
  have wrote : u.regValue .rdx = (0x3641 : BitVec 32).setWidth 64 := holds.writes
  rw [wrote]
  rfl

/-- At `0x400f76`, RDX is `0x3641`. -/
theorem rdx_3641 (parts : PartsOfInv) {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76) : s.regValue .rdx = 0x3641 := by
  have holds := Row.holds_of_regs rdxRow rdxRow_closed (by simp [rdxRow]) rfl (by simp [rdxRow])
    inv (parts inv) (parts.past inv)
  have on : ∃ p ∈ rdxRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨.at 0x400f76, by simp [rdxRow], by show 0x400f76 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400f76; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0, t0, w0, rest, i0, hEq, inv0, dec0, sel0, anch0, regs, _, _, _⟩ :=
    holds _ (here_capture sel) on
  have ip0 : t0.before.RIP = 0x400f71 := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [rdxRow, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [rdxRow] at pm
  have reach0 : Reached installed (h0 ++ t0 :: rest) s := hEq ▸ inv.reached
  have step0 := (after_edge reach0).1
  rw [dec0] at step0
  have kept : s.regValue .rdx = t0.after.regValue .rdx := regs .rdx (by simp [rdxRow])
  rw [kept, mov_400f71 inv0 sel0 ip0 step0]

/-! ## The reply frame in flight -/

/-- At the write setup `0x400f76`, with the reply site current, the session sends the reply frame
whose encoding is in the record, and RDX is its length. -/
theorem release_sending (send : KeptHolds sendRow) (tail : KeptHolds tailRow)
    (origin : ReplyReturnOrigin) (noFail : ReplyNoFailExit)
    (coverage : CallSetup.GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (table : SelectedTable) (frame : FramePointerAtHeader) (plain : ReplyPlaintext)
    (site : Contracts.Reply.NsmReplySite) (attest : Contracts.Reply.AttestRequestSite)
    (seals : Crypto.AtCall Crypto.sealOp) (parts : PartsOfInv) (blockedRes : BlockedShownByResume)
    {h s w} (inv : Invariant installed h s w) (owner : siteAt h s = .reply)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76) :
    ∃ f next, (monAt installed h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ s.regValue .rdx = BitVec.ofNat 64 f.encode.size := by
  have on : ∃ p ∈ tailLive, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400ed2, 0x400f7d, []⟩, by simp [tailLive], by show 0x400ed2 ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400f7d; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨pre, call, inside, e0, rest0, old, keys, r, f, m, win, _, w0, _, sealed, bytes, -, -⟩ :=
    frame_window send tail origin noFail coverage machine table frame plain site attest seals inv
      owner (here_capture sel) on
  obtain ⟨pre', e, post', c, split, callE, pidE, nrE, zero, hidden, noCall, loop⟩ :=
    release_zero parts blockedRes inv sel pc
  obtain ⟨a, restEq⟩ := sleep_after_return win split hidden loop
  have hEq : h = pre ++ (call :: (inside ++ e0 :: a)) ++ e :: post' := by
    rw [win.split, restEq]; simp
  have valid : (monAt installed (pre ++ (call :: (inside ++ e0 :: a)) ++ e :: post')).valid = true :=
    hEq ▸ inv.endpoint.monitor
  have shownSleep : ∀ {y : Edge}, Control.selected y.before → SleepEdge y := fun sel c hc tid =>
    absurd tid (no_call_of_shown (Control.activeContext sel.1 sel.2) hc)
  have sleeps : ∀ y ∈ call :: (inside ++ e0 :: a), SleepEdge y := by
    intro y mem
    simp only [List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | inY | rfl | aY
    · exact shownSleep win.callSel
    · exact shownSleep (win.window y inY).selected
    · exact shownSleep win.retSel
    · obtain ⟨a1, a2, rfl⟩ := List.append_of_mem aY
      exact window_sleep parts inv win (a := a1) (t := a2 ++ e :: post') (by rw [restEq]; simp)
        (by simp)
  have quiet : ∀ y ∈ post', QuietEdge y := fun y mem c hc tid => absurd tid (noCall y mem c hc)
  have phase := release_window_sleep w0 sleeps callE pidE nrE zero quiet valid
  rw [← hEq] at phase
  refine ⟨f, _, phase, bytes, ?_⟩
  rw [rdx_3641 parts inv sel pc, Contracts.Wire.reply_write_length sealed]
  rfl

end Sub.SealSite
end ProvableZdr.Gate.Proof
