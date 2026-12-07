import ProvableZdr.Gate.Proof.Sub.SealSite.SendRows
import ProvableZdr.Gate.Proof.Sub.SealSite.AesFrame
import ProvableZdr.Gate.Proof.Sub.SealSite.SealWindow
import ProvableZdr.Gate.Contracts.Reply.SealOrigin
import ProvableZdr.Gate.Contracts.Wire.Frames

/-! The reply frame in the record at the write call and at the write SYSCALL.

At a position of PID 1 in `gate_main`'s tail (`tailLive`) with the reply site current, the
0x3641 bytes at 0x5510e1 are the encoded frame of the session at the last reply AES call
(`frame_at_return`). `sendRow` carries them from the AES return; its other anchor, the failure exit
0x4057dd of `gate_phase`, is excluded: after it PID 1 passed the launch return 0x400ecf (`tailRow`),
the last marker before the position is a launch return with `rax ≥ 0`, and between the last AES
call before that marker and the marker PID 1 is never at 0x4057dd (`ReplyNoFailExit`). -/

namespace ProvableZdr.Gate.Proof.Sub.SealSite
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept

/-- The engine conclusion for one row (`Row.holds_of_parts`), a premise until the row's
parts are discharged. -/
def KeptHolds (r : Row) : Prop := ∀ {h s w}, Invariant installed h s w → r.Holds h s

/-- ReplyReturnOrigin. At the launch return with `rax ≥ 0` the history has a
selected reply AES call after which the only marker is the launch return itself. -/
def ReplyReturnOrigin : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400ecf →
    (s.regValue .rax).msb = false →
    ∃ pre call body, h = pre ++ call :: body ∧ Control.selected call.before ∧
      call.before.RIP = 0x40659f ∧ ∀ e ∈ body, enterSite e.before = none ∨ e.before.RIP = 0x400ecf

/-- Premise: between such a call and the launch return PID 1 is never
at `gate_phase`'s failure exit 0x4057dd (`mov rax,-1`). After the call the wrapper returns 0 to
0x403af8 or panics; 0x403af8 → 0x402bd8 (`xor eax,eax`) → 0x4057e4 never passes 0x4057dd. -/
def ReplyNoFailExit : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x400ecf →
    (s.regValue .rax).msb = false → ∀ pre call body, h = pre ++ call :: body →
    Control.selected call.before → call.before.RIP = 0x40659f →
    (∀ e ∈ body, enterSite e.before = none ∨ e.before.RIP = 0x400ecf) →
    ∀ e ∈ body, Control.selected e.before → e.before.RIP ≠ 0x4057dd

/-! ### Lists, sites and bytes -/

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

/-- The PCs at which `enterSite` names a site. -/
def markerPCs : List Nat :=
  [0x40105c, 0x40114b, 0x400b5d, 0x400d32, 0x400d56, 0x400fb8, 0x400da8, 0x400e30, 0x401319,
    0x400e89, 0x400eb5, 0x4037a5, 0x403a61, 0x4036db, 0x403af3, 0x40659f, 0x400ecf, 0x400083,
    0x40398d]

theorem markers_reached : markerPCs.all (fun pc => ReleasePC.reached pc) = true := by
  decide +kernel

theorem enterSite_marker {s : KernelState} {t : Site} (found : enterSite s = some t) :
    Control.selected s ∧ s.RIP.toNat ∈ markerPCs := by
  unfold enterSite at found
  split at found
  · cases found
  · rename_i active
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, Classical.not_not] at active
    refine ⟨⟨active.1, by simpa using active.2⟩, ?_⟩
    split at found
    · rename_i mem
      simp only [ReleasePC.failHeaders, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with m | m <;> simp [markerPCs, m]
    · split at found <;> (try cases found) <;> simp_all [markerPCs]

theorem enterSite_main {s : KernelState} (sel : Control.selected s) (pc : s.RIP = 0x400ecf) :
    enterSite s = some (if (s.regValue .rax).msb then .cleanup else .reply) := by
  simp [enterSite, sel.1, sel.2, pc, ReleasePC.failHeaders]

private theorem fold_site (l : List Edge) (init : Site) :
    l.foldl (fun site e => (enterSite e.before).getD site) init = init ∨
    ∃ a x b, l = a ++ x :: b ∧
      enterSite x.before = some (l.foldl (fun site e => (enterSite e.before).getD site) init) := by
  induction l generalizing init with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases ih ((enterSite x.before).getD init) with same | ⟨a, y, b, eq, found⟩
    · rw [same]
      cases hx : enterSite x.before with
      | none => exact .inl rfl
      | some t => exact .inr ⟨[], x, xs, rfl, by rw [hx]; rfl⟩
    · exact .inr ⟨x :: a, y, b, by rw [eq]; rfl, found⟩

private theorem here_capture {s : KernelState} (sel : Control.selected s) :
    Here s (ThreadContext.capture s) :=
  .inl (Control.activeContext sel.1 sel.2)

/-- Local copy of `Sub.Kept.scrub_phase` (`Sub/Kept/Edge.lean`). -/
private theorem scrub_phase {s : KernelState} {ctx : ThreadContext}
    (shown : Control.scrubContext s = some ctx) :
    ∃ t, s.external.task? pid1 = some t ∧ (t.phase = .user ∨ t.phase = .parked ctx) := by
  cases h : s.external.task? pid1 with
  | none => simp [Control.scrubContext, h] at shown
  | some t =>
    cases ph : t.phase with
    | user => exact ⟨t, rfl, .inl ph⟩
    | parked held =>
      have eq : held = ctx := by
        simpa [Control.scrubContext, h, ph, bind, Option.bind, pure] using shown
      exact ⟨t, rfl, .inr (eq ▸ ph)⟩
    | _ => simp [Control.scrubContext, h, ph, bind, Option.bind] at shown

/-- Copy of `Sub.Kept.not_carries_of_shown`. -/
private theorem not_carries_of_shown {s : KernelState} {ctx : ThreadContext} {task : Task}
    {entry : SyscallEntry} (shown : Control.scrubContext s = some ctx)
    (found : s.external.task? pid1 = some task) : ¬ Coverage.Carries task.phase entry := by
  obtain ⟨t, f, ph⟩ := scrub_phase shown
  cases Option.some.inj (found.symm.trans f)
  intro c
  rcases c with e | ⟨_, e⟩ | ⟨_, e⟩ <;> rcases ph with p | p <;> rw [p] at e <;> cases e

/-- A selected PID 1 has the one context `capture s`. -/
private theorem here_selected {s : KernelState} {ctx : ThreadContext} (sel : Control.selected s)
    (here : Here s ctx) : ctx = ThreadContext.capture s := by
  rcases here with shown | ⟨task, entry, found, carries, -⟩
  · exact Option.some.inj (shown.symm.trans (Control.activeContext sel.1 sel.2))
  · exact (not_carries_of_shown (Control.activeContext sel.1 sel.2) found carries).elim

private theorem task_space_of_bytesAt {s : KernelState} {addr : Nat} {b : ByteArray}
    (stored : bytesAt s addr b) :
    ∃ task space, s.external.task? pid1 = some task ∧ s.external.space? task.space = some space := by
  unfold bytesAt memory at stored
  cases ht : s.external.task? pid1 with
  | none => simp [ht] at stored
  | some t =>
    cases hs : s.external.space? t.space with
    | none => simp [ht, hs] at stored
    | some sp => exact ⟨t, sp, rfl, hs⟩

private theorem task_space_of_gateByte {s : KernelState} {a : Nat} {v : UInt8}
    (read : Control.gateByte s a = some v) :
    ∃ task space, s.external.task? pid1 = some task ∧ s.external.space? task.space = some space := by
  unfold Control.gateByte at read
  cases ht : s.external.task? pid1 with
  | none => simp [ht] at read
  | some t =>
    cases hs : s.external.space? t.space with
    | none => simp [ht, hs] at read
    | some sp => exact ⟨t, sp, rfl, hs⟩

/-- Bytes stored at `u` are stored at `s` when every one of them reads the same. -/
theorem bytesAt_of_same {s u : KernelState} {addr : Nat} {b : ByteArray} (stored : bytesAt u addr b)
    (pos : 0 < b.size)
    (same : ∀ k < b.size, Control.gateByte s (addr + k) = Control.gateByte u (addr + k)) :
    bytesAt s addr b := by
  obtain ⟨tu, su, pu, vu⟩ := task_space_of_bytesAt stored
  have seen := Receive.observed_bytes_of_bytesAt pu vu stored
  have first := seen ⟨0, by simp; exact pos⟩
  obtain ⟨ts, ss, ps, vs⟩ := task_space_of_gateByte ((same 0 pos).trans first)
  exact Receive.bytesAt_of_observed_bytes ps vs fun i =>
    (same i.val (by simpa using i.isLt)).trans (seen i)

private theorem inv_at {pre : List Edge} {y : Edge} {post : List Edge} {s : KernelState} {w}
    (inv : Invariant installed (pre ++ y :: post) s w) : ∃ w', Invariant installed pre y.before w' := by
  obtain ⟨w', p⟩ := inv.prefix pre.length y (by simp)
  exact ⟨w', by simpa using p⟩

private theorem inv_after {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s : KernelState} {w}
    (inv : Invariant installed (h0 ++ e0 :: rest) s w) :
    ∃ w', Invariant installed (h0 ++ [e0]) e0.after w' := by
  obtain ⟨-, path⟩ := CallSetup.last_segment (pre := h0) (e := e0) inv.reached
  cases path with
  | nil => exact ⟨w, inv⟩
  | @cons k d u es tail v step allow rest =>
    rw [show h0 ++ e0 :: (⟨e0.after, d, u, es⟩ : Edge) :: tail =
      (h0 ++ [e0]) ++ (⟨e0.after, d, u, es⟩ : Edge) :: tail by simp] at inv
    exact inv_at inv

/-! ### Positions -/

private theorem tail_marker {pc : Nat} (mk : pc ∈ markerPCs) {p : Span}
    (mem : p ∈ tailRow.live ++ tailRow.anchors) (lo : p.lo ≤ pc) (hi : pc ≤ p.hi) :
    pc = 0x400ecf := by
  simp only [tailRow, tailLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  simp only [markerPCs, ReleasePC.failHeaders, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mk
  rcases mem with (rfl | rfl | rfl) | rfl <;> simp only [Span.at] at lo hi <;> omega

private theorem tail_off_failExit {p : Span} (mem : p ∈ tailRow.live ++ tailRow.anchors)
    (lo : p.lo ≤ 0x4057dd) (hi : 0x4057dd ≤ p.hi) : False := by
  simp only [tailRow, tailLive, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with (rfl | rfl | rfl) | rfl <;> simp only [Span.at] at lo hi <;> omega

private theorem send_off_call {p : Span} (mem : p ∈ sendRow.live ++ sendRow.anchors)
    (lo : p.lo ≤ 0x40659f) (hi : 0x40659f ≤ p.hi) : False := by
  simp only [sendRow, restoreLive, tailLive, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | rfl <;>
    simp only [Span.at] at lo hi <;> omega

private theorem tail_in_send {p : Span} (mem : p ∈ tailRow.live) : p ∈ sendRow.live := by
  simp only [sendRow, tailRow] at mem ⊢
  exact List.mem_append_right _ mem

private theorem capture_rip (s : KernelState) : (ThreadContext.capture s).RIP = s.RIP := rfl

/-- The last marker before a tail position is the launch return with `rax ≥ 0`, after the last
anchor step of `tailRow`. -/
private theorem last_main {h1 : List Edge} {e1 : Edge} {rest1 : List Edge} {s : KernelState}
    {ctx : ThreadContext} (owner : siteAt (h1 ++ e1 :: rest1) s = .reply) (here : Here s ctx)
    (on : ∃ p ∈ tailRow.live, onSpan (h1 ++ e1 :: rest1) ctx p)
    (sel1 : Control.selected e1.before) (pc1 : e1.before.RIP = 0x400ecf)
    (stay : ∀ pre x post, rest1 = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ tailRow.live ++ tailRow.anchors, onSpan (h1 ++ e1 :: pre) ctx' p) :
    ∃ a y b, e1 :: rest1 = a ++ y :: b ∧ Control.selected y.before ∧ y.before.RIP = 0x400ecf ∧
      (y.before.regValue .rax).msb = false := by
  have quiet : enterSite s = none := by
    cases found : enterSite s with
    | none => rfl
    | some t =>
      obtain ⟨sel, mk⟩ := enterSite_marker found
      obtain ⟨p, mem, lo, hi, -⟩ := on
      have eq : ctx = ThreadContext.capture s := here_selected sel here
      subst eq
      have := tail_marker mk (List.mem_append_left _ mem) lo hi
      rw [capture_rip] at lo hi
      simp only [tailRow, tailLive, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp only at lo hi <;> omega
  have site := owner
  simp only [siteAt, quiet, Option.getD_none, List.foldl_append, List.foldl_cons,
    enterSite_main sel1 pc1, Option.getD_some] at site
  rcases fold_site rest1 (if (e1.before.regValue .rax).msb then Site.cleanup else Site.reply) with
    same | ⟨a, x, b, eq, found⟩
  · rw [same] at site
    refine ⟨[], e1, rest1, rfl, sel1, pc1, ?_⟩
    cases m : (e1.before.regValue .rax).msb
    · rfl
    · simp [m] at site
  · rw [site] at found
    obtain ⟨selX, mk⟩ := enterSite_marker found
    have reach : ReleasePC.reached (ThreadContext.capture x.before).RIP.toNat = true := by
      rw [capture_rip]
      exact List.all_eq_true.mp markers_reached _ mk
    obtain ⟨p, mem, lo, hi, -⟩ := stay a x b eq _ (here_capture selX) reach
    rw [capture_rip] at lo hi
    have pcX : x.before.RIP = 0x400ecf := BitVec.eq_of_toNat_eq (tail_marker mk mem lo hi)
    rw [enterSite_main selX pcX] at found
    refine ⟨e1 :: a, x, b, by rw [eq]; rfl, selX, pcX, ?_⟩
    cases m : (x.before.regValue .rax).msb
    · rfl
    · simp [m] at found

/-! ### The frame at the write -/

/-- The CALL edge of a crypto call is a step of selected PID 1. -/
theorem cryptoCall_selected {im : CryptoImage} {e : Edge} {ret : Nat} (cc : CryptoCall im e ret) :
    Control.selected e.before := by
  obtain ⟨_, _, ref, _, _⟩ := cc.run
  exact ⟨ref.selected, by rw [← Option.some_get ref.present]; exact ref.user⟩

/-- The history from the last reply AES call to a position of PID 1 in `gate_main`'s tail: the
CALL, the window of the call (`inside`, see `seal_origin_window`), PID 1's return step `e0`, and
the edges after it, along which PID 1 stays on `sendRow`. -/
structure SendWindow (h : List Edge) (s : KernelState) (pre : List Edge) (call : Edge)
    (inside : List Edge) (e0 : Edge) (rest0 : List Edge) : Prop where
  split : h = pre ++ call :: (inside ++ e0 :: rest0)
  callPC : call.before.RIP = 0x40659f
  callSel : Control.selected call.before
  window : ∀ x ∈ inside, InWindow x.before
  retSel : Control.selected e0.before
  retRun : ∃ i, e0.decision = .run i
  retPC : e0.after.RIP.toNat = 0x4065a4
  stay : ∀ a x b, rest0 = a ++ x :: b → ∀ ctx', Here x.before ctx' →
    ReleasePC.reached ctx'.RIP.toNat = true →
    ∃ p ∈ sendRow.live ++ sendRow.anchors, onSpan (pre ++ call :: (inside ++ e0 :: a)) ctx' p

/-- The reply frame in the record, with the window: at a position of PID 1 in `gate_main`'s tail, up to the write SYSCALL,
with the reply site current, the record holds the encoded frame the session waited to send at the
last reply AES call, and the history after that call has the shape `SendWindow`. -/
theorem frame_window (send : KeptHolds sendRow) (tail : KeptHolds tailRow)
    (origin : ReplyReturnOrigin) (noFail : ReplyNoFailExit)
    (coverage : CallSetup.GateTransferCoverage) (machine : Receive.ReachedMachineInv)
    (table : SelectedTable) (frame : FramePointerAtHeader) (plain : ReplyPlaintext)
    (site : Contracts.Reply.NsmReplySite) (attest : Contracts.Reply.AttestRequestSite)
    (seals : Crypto.AtCall Crypto.sealOp)
    {h s w ctx} (inv : Invariant installed h s w) (owner : siteAt h s = .reply)
    (here : Here s ctx) (on : ∃ p ∈ tailLive, onSpan h ctx p) :
    ∃ pre call inside e0 rest0 old keys r f m, SendWindow h s pre call inside e0 rest0 ∧
      Invariant installed pre call.before old ∧
      (monAt installed pre).session.phase = .waitingToReply keys old.next r f ∧
      HasKeys (rxAt installed pre) keys ∧ sealRep keys old.next m = some f ∧
      bytesAt s 0x5510e1 f.encode ∧ sendRow.Anchored (pre ++ call :: inside) e0 ∧
      ∀ a x b j, rest0 = a ++ x :: b → x.decision = .run j → Control.selected x.before →
        ¬ sendRow.Anchored (pre ++ call :: (inside ++ e0 :: a)) x := by
  have onS : ∃ p ∈ sendRow.live, onSpan h ctx p := by
    obtain ⟨p, mem, onp⟩ := on
    exact ⟨p, tail_in_send mem, onp⟩
  obtain ⟨h0, e0, w0, rest0, i0, split0, inv0, run0, sel0, anch0, -, bytes0, stay0, last0⟩ :=
    send inv ctx here onS
  subst split0
  have anchKeep := anch0
  rcases anch0 with ⟨reach0, p, mem, lo, hi, -⟩ | ⟨p, mem, pre, e, suf, im, ret, eq, cc, -, onp, live, rip⟩
  · -- The failure exit: excluded.
    exfalso
    have pc0 : e0.before.RIP.toNat = 0x4057dd := by
      simp only [sendRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      simp only [Span.at, capture_rip] at lo hi
      omega
    obtain ⟨h1, e1, w1, rest1, i1, split1, inv1, run1, sel1, anch1, -, -, stay1, last1⟩ :=
      tail inv ctx here on
    have pc1 : e1.before.RIP = 0x400ecf := by
      rcases anch1 with ⟨-, q, memq, loq, hiq, -⟩ | ⟨q, memq, -⟩
      · simp only [tailRow, List.mem_cons, List.not_mem_nil, or_false] at memq
        subst memq
        simp only [Span.at, capture_rip] at loq hiq
        exact BitVec.eq_of_toNat_eq (by simp; omega)
      · simp [tailRow] at memq
    rcases split_cases split1 with ⟨mid, restEq, h1Eq⟩ | ⟨-, same, -⟩ | ⟨mid, restEq, -⟩
    · -- e0 before e1: the last marker is a launch return after e0.
      subst h1Eq
      rw [split1] at owner on
      obtain ⟨a, y, b, eq1, selY, pcY, msbY⟩ := last_main owner here on sel1 pc1 stay1
      have restY : rest0 = (mid ++ a) ++ y :: b := by rw [restEq, eq1]; simp
      have hY : h0 ++ e0 :: rest0 = (h0 ++ e0 :: (mid ++ a)) ++ y :: b := by rw [restY]; simp
      rw [hY] at inv
      obtain ⟨wy, invY⟩ := inv_at inv
      obtain ⟨preC, call, bodyC, eqC, selC, pcC, clearC⟩ := origin invY selY pcY msbY
      have never := noFail invY selY pcY msbY preC call bodyC eqC selC pcC clearC
      rcases split_cases eqC with ⟨m', midEq, -⟩ | ⟨-, same, -⟩ | ⟨m', bodyEq, -⟩
      · obtain ⟨q, memq, loq, hiq, -⟩ := stay0 m' call (bodyC ++ y :: b)
          (by rw [restY, midEq]; simp) _ (here_capture selC) (by rw [capture_rip, pcC]; decide +kernel)
        rw [capture_rip, pcC] at loq hiq
        exact send_off_call memq loq hiq
      · rw [same, pcC] at pc0
        exact absurd pc0 (by decide)
      · exact never e0 (by rw [bodyEq]; simp) sel0 (BitVec.eq_of_toNat_eq pc0)
    · rw [same, pc1] at pc0
      exact absurd pc0 (by decide)
    · -- e1 before e0: PID 1 at 0x4057dd is off `tailRow`.
      obtain ⟨q, memq, loq, hiq, -⟩ := stay1 mid e0 rest0 restEq _ (here_capture sel0)
        (by rw [capture_rip]; exact reach0)
      rw [capture_rip, pc0] at loq hiq
      exact tail_off_failExit memq loq hiq
  · -- The AES return.
    have pcE : e.before.RIP.toNat = 0x40659f := by
      simp only [sendRow, List.mem_cons, List.not_mem_nil, or_false] at mem
      subst mem
      obtain ⟨lo, hi, -⟩ := onp
      simp only [Span.at, capture_rip] at lo hi
      omega
    have retPC : ret = 0x4065a4 := by
      have listed := cc.call
      rw [pcE] at listed
      simp [ReleasePC.cryptoCalls] at listed
      exact listed.2
    subst retPC
    obtain ⟨b0, d0, a0, es0⟩ := e0
    change d0 = .run i0 at run0
    subst run0
    have step0 := (CallSetup.last_segment (pre := h0) (e := ⟨b0, .run i0, a0, es0⟩) inv.reached).1
    have pcA : a0.RIP.toNat = 0x4065a4 := by
      change a0.RIP = BitVec.ofNat 64 0x4065a4 at rip
      rw [rip]
      decide
    obtain ⟨preC, call, inside, args, eqC, found, window⟩ :=
      seal_origin_window inv0 live sel0.1 step0 pcA seals
    obtain ⟨wA, invA⟩ := inv_after inv
    rw [eqC, show (preC ++ call :: inside) ++ [⟨b0, .run i0, a0, es0⟩] =
      preC ++ call :: (inside ++ [⟨b0, .run i0, a0, es0⟩]) by simp] at invA
    obtain ⟨old, keys, r, f, m, invC, phase, hasKeys, sealed, bytesA⟩ :=
      frame_at_return coverage machine table frame plain site attest seals invA found
    subst eqC
    refine ⟨preC, call, inside, ⟨b0, .run i0, a0, es0⟩, rest0, old, keys, r, f, m,
      ⟨by simp, BitVec.toNat_inj.mp found.caller, cryptoCall_selected found.issued, window, sel0,
        ⟨i0, rfl⟩, pcA, fun a x b eq ctx' hx reach => by
          simpa using stay0 a x b eq ctx' hx reach⟩, invC, phase, hasKeys, sealed, ?_,
      anchKeep, fun a x b j eq dj sx => by simpa using last0 a x b j eq dj sx⟩
    have size := Contracts.Wire.reply_write_length sealed
    refine bytesAt_of_same bytesA (by rw [size]; decide) fun k hk => ?_
    rw [size] at hk
    exact bytes0 _ ⟨(0x5510e1, 0x554722), by simp [sendRow, frameBytes], by simp, by simp; omega⟩

end ProvableZdr.Gate.Proof.Sub.SealSite
