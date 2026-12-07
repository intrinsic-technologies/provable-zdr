import ProvableZdr.Gate.Proof.Sub.Kept.OtherArms
import ProvableZdr.Gate.Proof.Sub.Kept.ReplyOriginCore
import ProvableZdr.Gate.Proof.Sub.Kept.InCall
import ProvableZdr.Gate.Census.Rows.F4011a0P18

/-! # ReplyReturnOrigin

`reply_return_origin`: PID 1 selected at the launch return `0x400ecf` with `rax ≥ 0` came from a
selected REP AES call at `0x40659f`, and since that call the only site PC PID 1 was selected at is
`0x400ecf` itself (`ReplyReturnOrigin`).

The backward chain, each link a kept row (`Row.holds_regs`) applied at the previous row's anchor:
* `raxRet`: RAX at `0x400ecf` is RAX after `0x400043 mov rax,r11` (record_phase under `0x400eca`).
* `r11Wipe`: R11 there is R11 after `0x40002a mov r11,rax`, across the BSS wipe and `wipe_images`.
* `raxExit`: RAX at `0x40002a` is RAX after `gate_phase`'s last exit step under the REP chain:
  `0x402bd8 xor eax,eax` or `0x4057dd mov rax,-1`. The latter has the sign bit set, so it is
  `0x402bd8`. The other arms' jumps into the exits are dead (`replyExits_never`).
* `aesRet`: at `0x402bd8` PID 1 came straight from the return of the AES call at `0x40659f` inside
  `gcm_seal` (called at `0x403af3`).
* The call: the witness of the live crypto call at the return (`liveCrypto_window`), the same
  edge as the anchor's call (both are the top live frame). Inside the call PID 1 is outside the
  release PCs, so at no site.
Every later edge of PID 1 is on one of the four rows (their `stay` clauses), whose spans contain
no site PC but `0x400ecf`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-- From a visible context of PID 1 at the start of a stretch of the history, PID 1 keeps it to
the end, or its next own instruction in the stretch starts from it. -/
theorem next_own {h s w} (inv : Invariant installed h s w) :
    ∀ (L A : List Edge) {ctx : ThreadContext}, h = A ++ L →
      Control.scrubContext (L.head?.elim s Edge.before) = some ctx →
      Control.scrubContext s = some ctx ∨
      ∃ B y C, L = B ++ y :: C ∧ Control.scrubContext y.before = some ctx ∧
        parentInstruction y ≠ none
  | [], _, _, _, shown => .inl shown
  | y :: C, A, ctx, split, shown => by
    change Control.scrubContext y.before = some ctx at shown
    cases who : parentInstruction y with
    | some q => exact .inr ⟨[], y, C, rfl, shown, by rw [who]; exact Option.some_ne_none q⟩
    | none =>
      obtain ⟨_, invY⟩ := inv_split inv split
      have reach : Reached installed (A ++ y :: C) s := split ▸ inv.reached
      obtain ⟨step, next⟩ := anchor_after_edge reach
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invY
        (parts_of_inv invY).machine step who shown
      have start : Control.scrubContext (C.head?.elim s Edge.before) = some ctx := by
        rcases next with ⟨rfl, rfl⟩ | ⟨z, post, rfl, zb⟩
        · exact keep
        · change Control.scrubContext z.before = some ctx
          rw [zb]
          exact keep
      rcases next_own inv C (A ++ [y]) (by simp [split]) start with same | ⟨B, z, D, eq, sh, own⟩
      · exact .inl same
      · exact .inr ⟨y :: B, z, D, by rw [eq]; rfl, sh, own⟩

theorem exits_never : ∀ p ∈ [0x401327, 0x402bd1, 0x403221, 0x4032c2, 0x4030db, 0x4030e6, 0x40310c].map
    (Span.at · [0x400020, 0x400eca]), Never p := by
  intro p mem
  obtain ⟨pc, pcm, rfl⟩ := List.mem_map.mp mem
  exact replyExits_never pc pcm

/-- After `raxExit`'s anchor step PID 1 is never selected at its other anchor `0x4057dd` while
the window lasts: its next own instruction there would be a later anchor step. -/
theorem raxExit_no_fail {hU : List Edge} {sU : KernelState} {wU : Cursor}
    (invU : Invariant installed hU sU wU) (selU : Control.selected sU) (ipU : sU.RIP ≠ 0x4057dd)
    {hT : List Edge} {eT : Edge} {restT : List Edge} (eqT : hU = hT ++ eT :: restT)
    (stayT : ∀ pre x post, restT = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ raxExit.live ++ raxExit.anchors, onSpan (hT ++ eT :: pre) ctx' p)
    (lastT : ∀ pre x post j, restT = pre ++ x :: post → x.decision = .run j →
      Control.selected x.before → ¬ raxExit.Anchored (hT ++ eT :: pre) x) :
    ∀ x ∈ restT, Control.selected x.before → x.before.RIP ≠ 0x4057dd := by
  intro x mem selX ipX
  obtain ⟨pre, post, eq⟩ := List.append_of_mem mem
  rcases next_own invU (x :: post) (hT ++ eT :: pre) (by rw [eqT, eq]; simp)
      (Control.activeContext selX.1 selX.2) with same | ⟨B, y, C, eqY, shownY, own⟩
  · have cap := Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans same)
    have rip : sU.RIP = x.before.RIP := congrArg ThreadContext.RIP cap
    exact ipU (rip.trans ipX)
  cases hq : parentInstruction y with
  | none => exact own hq
  | some q =>
    obtain ⟨j, dec, selY, _⟩ := parentInstruction_source hq
    have cap := Option.some.inj ((Control.activeContext selY.1 selY.2).symm.trans shownY)
    have ipY : y.before.RIP = 0x4057dd := (congrArg ThreadContext.RIP cap).trans ipX
    have split : restT = (pre ++ B) ++ y :: C := by rw [eq, eqY]; simp
    apply lastT (pre ++ B) y C j split dec selY
    have reachedY : ReleasePC.reached y.before.RIP.toNat = true := by rw [ipY]; decide +kernel
    obtain ⟨p, pm, onp⟩ := stayT (pre ++ B) y C split _ (here_capture selY) reachedY
    rcases List.mem_append.mp pm with live | anchor
    · exact (not_on_of_all (L := raxExit.live) (pc := 0x4057dd) (by decide)
        (show (ThreadContext.capture y.before).RIP.toNat = 0x4057dd by
          change y.before.RIP.toNat = _; rw [ipY]; decide) ⟨p, live, onp⟩).elim
    · exact .inl ⟨reachedY, p, anchor, onp⟩

/-! ## The theorem -/

/-- At the launch return with `rax ≥ 0` the history has a selected REP AES call after which
PID 1 is selected at no site but the launch return, and never at `gate_phase`'s failure exit
`0x4057dd`. -/
theorem reply_window {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400ecf) (sign : (s.regValue .rax).msb = false) :
    ∃ pre call body, h = pre ++ call :: body ∧ Control.selected call.before ∧
      call.before.RIP = 0x40659f ∧
      (∀ e ∈ body, enterSite e.before = none ∨ e.before.RIP = 0x400ecf) ∧
      ∀ e ∈ body, Control.selected e.before → e.before.RIP ≠ 0x4057dd := by
  -- RAX at the launch return
  have onV : ∃ p ∈ raxRet.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400ecf, 0x400ecf, []⟩, by simp [raxRet],
      by change _ ≤ s.RIP.toNat; rw [pc]; decide, by change s.RIP.toNat ≤ _; rw [pc]; decide,
      List.nil_prefix⟩
  obtain ⟨hV, eV, wV, restV, iV, eqV, invV, decV, selV, anchV, regsV, _, stayV, _⟩ :=
    Row.holds_regs raxRet raxRet_closed (by simp [raxRet]) rfl (by simp [raxRet]) inv _
      (here_capture sel) onV
  obtain ⟨pV, pmV, onAV⟩ := anchored_anchor rfl anchV
  simp only [raxRet, List.mem_singleton] at pmV
  subst pmV
  have ipV : eV.before.RIP = 0x400043 := BitVec.eq_of_toNat_eq (rip_of_on onAV).1
  have stepV := (anchor_after_edge (eqV ▸ inv.reached)).1
  rw [decV] at stepV
  have raxS : s.regValue .rax = eV.after.regValue .rax := regsV .rax (by simp [raxRet])
  have movV : eV.after.regValue .rax = eV.before.regValue .r11 :=
    (F400014.row400043.step invV.endpoint.refined.machine selV ipV stepV).1.writes
  -- R11 at 0x400043
  have onU : ∃ p ∈ r11Wipe.live, onSpan hV (ThreadContext.capture eV.before) p :=
    ⟨⟨0x40002d, 0x400043, [0x400eca]⟩, by simp [r11Wipe],
      by change _ ≤ eV.before.RIP.toNat; rw [ipV]; decide,
      by change eV.before.RIP.toNat ≤ _; rw [ipV]; decide, onAV.2.2⟩
  obtain ⟨hU, eU, wU, restU, iU, eqU, invU, decU, selU, anchU, regsU, _, stayU, _⟩ :=
    Row.holds_regs r11Wipe r11Wipe_closed (by simp [r11Wipe]) rfl (by simp [r11Wipe]) invV _
      (here_capture selV) onU
  obtain ⟨pU, pmU, onAU⟩ := anchored_anchor rfl anchU
  simp only [r11Wipe, List.mem_singleton] at pmU
  subst pmU
  have ipU : eU.before.RIP = 0x40002a := BitVec.eq_of_toNat_eq (rip_of_on onAU).1
  have stepU := (anchor_after_edge (eqU ▸ invV.reached)).1
  rw [decU] at stepU
  have r11V : eV.before.regValue .r11 = eU.after.regValue .r11 := regsU .r11 (by simp [r11Wipe])
  have movU : eU.after.regValue .r11 = eU.before.regValue .rax :=
    (F400014.row40002a.step invU.endpoint.refined.machine selU ipU stepU).1.writes
  -- RAX at 0x40002a: gate_phase's exit
  have onT : ∃ p ∈ raxExit.live, onSpan hU (ThreadContext.capture eU.before) p :=
    ⟨⟨0x400025, 0x40002a, [0x400eca]⟩, by simp [raxExit],
      by change _ ≤ eU.before.RIP.toNat; rw [ipU]; decide,
      by change eU.before.RIP.toNat ≤ _; rw [ipU]; decide, onAU.2.2⟩
  obtain ⟨hT, eT, wT, restT, iT, eqT, invT, decT, selT, anchT, regsT, _, stayT, lastT⟩ :=
    Row.holds_regs raxExit raxExit_closed (by simp [raxExit]) rfl exits_never invU _
      (here_capture selU) onT
  obtain ⟨pT, pmT, onAT⟩ := anchored_anchor rfl anchT
  have stepT := (anchor_after_edge (eqT ▸ invU.reached)).1
  rw [decT] at stepT
  have raxU : eU.before.regValue .rax = eT.after.regValue .rax := regsT .rax (by simp [raxExit])
  have chainS : s.regValue .rax = eT.after.regValue .rax := by rw [raxS, movV, r11V, movU, raxU]
  simp only [raxExit, List.mem_cons, List.not_mem_nil, or_false] at pmT
  rcases pmT with rfl | rfl
  case inr =>
    have ipT : eT.before.RIP = 0x4057dd := BitVec.eq_of_toNat_eq (rip_of_on onAT).1
    have minus : eT.after.regValue .rax = BitVec.signExtend 64 (4294967295 : BitVec 32) :=
      (F4011a0P18.row4057dd.step invT.endpoint.refined.machine selT ipT stepT).1.writes
    rw [chainS, minus] at sign
    exact absurd sign (by decide)
  have ipT : eT.before.RIP = 0x402bd8 := BitVec.eq_of_toNat_eq (rip_of_on onAT).1
  -- 0x402bd8: from the AES return
  have onB : ∃ p ∈ aesRet.live, onSpan hT (ThreadContext.capture eT.before) p :=
    ⟨⟨0x402bd8, 0x402bd8, [0x400020, 0x400eca]⟩, by simp [aesRet],
      by change _ ≤ eT.before.RIP.toNat; rw [ipT]; decide,
      by change eT.before.RIP.toNat ≤ _; rw [ipT]; decide, onAT.2.2⟩
  obtain ⟨hB, eB, wB, restB, iB, eqB, invB, decB, selB, anchB, _, _, stayB, _⟩ :=
    Row.holds_regs aesRet aesRet_closed (by simp [aesRet]) rfl exits_never invT _
      (here_capture selT) onB
  have stepB := (anchor_after_edge (eqB ▸ invT.reached)).1
  rw [decB] at stepB
  rcases anchB with ⟨_, p, pm, _⟩ | ⟨p, pm, preA, eA, sufA, imA, retA, splitA, callA, csA, onCall, liveC, _⟩
  · simp [aesRet] at pm
  simp only [aesRet, List.mem_singleton] at pm
  subst pm
  have ipCall : eA.before.RIP = 0x40659f := BitVec.eq_of_toNat_eq (rip_of_on onCall).1
  obtain ⟨pre, e, suffix, im, ret, split, _, cs, inCall⟩ := liveCrypto_window invB liveC
  have same : eA = e := by
    have frames := csA.symm.trans cs
    exact (CallFrame.mk.inj (List.cons.inj frames).1).1
  subst same
  have unreachedB : ReleasePC.reached eB.before.RIP.toNat = false :=
    (LiveCryptoDF.liveCrypto_step_core invB liveC selB stepB).2.2.2.2.1
  refine ⟨pre, eA, suffix ++ eB :: (restB ++ eT :: (restT ++ eU :: (restU ++ eV :: restV))),
    ?_, cryptoCall_selected callA, ipCall, ?_, ?_⟩
  · subst eqV eqU eqT eqB split
    simp [List.append_assoc]
  rotate_left
  · intro x mem selX ip
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with inS | rfl | inB | rfl | inT | rfl | inU | rfl | inV
    · obtain ⟨a, b, eq⟩ := List.append_of_mem inS
      have r := inCall a x b eq selX.1
      rw [ip] at r
      exact absurd r (by decide +kernel)
    · rw [ip] at unreachedB
      exact absurd unreachedB (by decide +kernel)
    · exact window_avoid (r := aesRet) (pc := 0x4057dd) (by decide) (by decide +kernel) stayB x inB
        selX (by rw [ip]; decide)
    · rw [ipT] at ip
      exact absurd ip (by decide)
    · exact raxExit_no_fail invU selU (by rw [ipU]; decide) eqT stayT lastT x inT selX ip
    · rw [ipU] at ip
      exact absurd ip (by decide)
    · exact window_avoid (r := r11Wipe) (pc := 0x4057dd) (by decide) (by decide +kernel) stayU x inU
        selX (by rw [ip]; decide)
    · rw [ipV] at ip
      exact absurd ip (by decide)
    · exact window_avoid (r := raxRet) (pc := 0x4057dd) (by decide) (by decide +kernel) stayV x inV
        selX (by rw [ip]; decide)
  intro x mem
  simp only [List.mem_append, List.mem_cons] at mem
  rcases mem with inS | rfl | inB | rfl | inT | rfl | inU | rfl | inV
  · left
    apply Classical.byContradiction
    intro found
    obtain ⟨selX, reachedX⟩ := enterSite_reached found
    obtain ⟨a, b, eq⟩ := List.append_of_mem inS
    rw [inCall a x b eq selX.1] at reachedX
    cases reachedX
  · left
    apply Classical.byContradiction
    intro found
    rw [(enterSite_reached found).2] at unreachedB
    cases unreachedB
  · exact window_sites (r := aesRet) (by decide) stayB x inB
  · left; apply enterSite_none_of_pc; rw [ipT]; decide
  · exact window_sites (r := raxExit) (by decide) stayT x inT
  · left; apply enterSite_none_of_pc; rw [ipU]; decide
  · exact window_sites (r := r11Wipe) (by decide) stayU x inU
  · left; apply enterSite_none_of_pc; rw [ipV]; decide
  · exact window_sites (r := raxRet) (by decide) stayV x inV

/-- `ReplyReturnOrigin`: at the launch return with `rax ≥ 0` the history has a selected
REP AES call after which PID 1 is selected at no site but the launch return. -/
theorem reply_return_origin {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400ecf) (sign : (s.regValue .rax).msb = false) :
    ∃ pre call body, h = pre ++ call :: body ∧ Control.selected call.before ∧
      call.before.RIP = 0x40659f ∧ ∀ e ∈ body, enterSite e.before = none ∨ e.before.RIP = 0x400ecf := by
  obtain ⟨pre, call, body, split, selC, ipC, sites, _⟩ := reply_window inv sel pc sign
  exact ⟨pre, call, body, split, selC, ipC, sites⟩

private theorem split_cases {α : Type _} {a b c d : List α} {x y : α}
    (eq : a ++ x :: c = b ++ y :: d) :
    (∃ m, c = m ++ y :: d ∧ b = a ++ x :: m) ∨ (a = b ∧ x = y ∧ c = d) ∨
      (∃ m, d = m ++ x :: c ∧ a = b ++ y :: m) := by
  rcases List.append_eq_append_iff.mp eq with ⟨a', hb, hc⟩ | ⟨c', ha, hd⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at hb hc
      exact .inr (.inl ⟨hb.symm, hc.1, hc.2⟩)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact .inl ⟨zs, rfl, hb⟩
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at ha hd
      exact .inr (.inl ⟨ha, hd.1.symm, hd.2.symm⟩)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact .inr (.inr ⟨zs, rfl, ha⟩)

/-- `ReplyNoFailExit`: between a selected REP AES call after which PID 1 is at no site
but the launch return, and the launch return with `rax ≥ 0`, PID 1 is never selected at
`gate_phase`'s failure exit `0x4057dd`. Such a call is `reply_window`'s: an earlier one would see
that call's site, a later one would be at a site inside its window. -/
theorem reply_no_fail_exit {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400ecf) (sign : (s.regValue .rax).msb = false) :
    ∀ pre call body, h = pre ++ call :: body → Control.selected call.before →
      call.before.RIP = 0x40659f → (∀ e ∈ body, enterSite e.before = none ∨ e.before.RIP = 0x400ecf) →
      ∀ e ∈ body, Control.selected e.before → e.before.RIP ≠ 0x4057dd := by
  intro pre call body split selC ipC sites e mem selE
  obtain ⟨pre', eA, body', split', selA, ipA, sites', fails'⟩ := reply_window inv sel pc sign
  rcases split_cases (split.symm.trans split') with ⟨m, eqB, _⟩ | ⟨_, _, rfl⟩ | ⟨m, eqB', _⟩
  · rcases sites eA (by rw [eqB]; simp) with none_ | ip
    · exact absurd none_ (enterSite_replyAES selA ipA)
    · rw [ipA] at ip
      exact absurd ip (by decide)
  · exact fails' e mem selE
  · exact fails' e (by rw [eqB']; simp [mem]) selE

end Sub.Kept
end ProvableZdr.Gate.Proof
