import ProvableZdr.Gate.Proof.Sub.SealSite.SendHoldsSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.SendKept
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.CryptoPlacementParts
import ProvableZdr.Gate.Proof.Sub.MTruncate.Transfers
import ProvableZdr.Gate.Contracts.Receive.ReadFrameSyscall
import ProvableZdr.Gate.Proof.Crypto.Word

/-! # The serving keys and counter from the reply AES call to the write setup

`rep_keys_counter_src`: in the send window of the write setup `0x400f76` (`SendWindow`), the two
keys `[0x451060, 0x451080)` and the counter `[0x5510d0, 0x5510d8)` are those at the reply AES
call `0x40659f`.

Row `recRow` keeps these bytes from the reply seal's CALL `0x403af3` (or `gate_phase`'s failure
exit `0x4057dd`, which joins the epilogue) through the seal wrapper, the AES call, the restore
path and `gate_main`'s tail (`restoreLive`, `tailLive`). Its dead spans are `sendRow`'s, its
by-hand stores the body wipe, whose stores land in `[0x4510c0, 0x5510d0)`; the AES call's
output object starts at `0x5510f1`.

The row holds both at the AES call (PID 1 at `0x40659f` under `wrapperChain`) and at the write
setup, and the two snapshots come from the same anchor step: no edge from the CALL on is an anchor
step of `recRow`. The CALL is at `0x40659f`, the window's edges and the return start outside the
release PCs, and after the return PID 1 stays on `sendRow` without an anchor step of it, so it
is never at `0x403af3` and makes no step at `0x4057dd` under `phaseChain`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)

namespace Sub.SealSite.RecordSrc
open Sub.Kept Sub.Kept.SlotLoops Pid1Entries.Phase

/-- The serving bytes: the request and reply keys and the counter. -/
def servBytes : List (Nat × Nat) := [(0x451060, 0x451080), (0x5510d0, 0x5510d8)]

/-- From the reply seal's CALL to the write SYSCALL. -/
def recRow : Row where
  anchors := [.at 0x403af3 phaseChain, .at 0x4057dd phaseChain]
  live := ⟨0x406580, 0x40659f, wrapperChain⟩ :: (restoreLive ++ tailLive)
  dead := sendRow.dead
  bytes := servBytes
  byHand := bodyWipeStores

set_option maxRecDepth 100000 in
theorem recRow_closed : recRow.closed = true := by decide +kernel

theorem rec_bounds {a : Nat} (q : recRow.Q a) :
    (0x451060 ≤ a ∧ a < 0x451080) ∨ (0x5510d0 ≤ a ∧ a < 0x5510d8) := by
  obtain ⟨p, mem, lo, hi⟩ := q
  simp only [recRow, servBytes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact .inl ⟨lo, hi⟩
  · exact .inr ⟨lo, hi⟩

/-! ## The body-wipe stores -/

/-- The serving bytes lie outside `[0x4510c0, 0x5510d0)`. -/
theorem served_out {a : Nat} (q : recRow.Q a) : a < 0x4510c0 ∨ 0x5510d0 ≤ a := by
  have := rec_bounds q
  omega

/-- A `regDisp` store of the write census inside `[0x4510c0, 0x5510d0)` keeps every byte outside
that range. -/
theorem keep_served {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (lo : 0x4510c0 ≤ (WriteCensus.gpr64 s reg).toNat + disp.toNat)
    (hi : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd ≤ 0x5510d0) :
    ∀ a, (a < 0x4510c0 ∨ 0x5510d0 ≤ a) → Control.gateByte u a = Control.gateByte s a := by
  intro a b
  apply (spec inv sel ip step).1 a
  rintro ⟨j, hj, rfl⟩
  have one : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at b
  omega

variable {b : Nat} {rP rC : Reg}

theorem storeF (F : ScrubS b rP rC) {pc k : Nat} (hk : k < 8) (lo : b + 40 ≤ pc) (hi : pc ≤ b + 67)
    (spec : WriteCensus.WriteSpec (BitVec.ofNat 64 pc) (.regDisp rP.fin (BitVec.ofNat 64 k) 1))
    {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s) (ip : s.RIP.toNat = pc)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, (a < 0x4510c0 ∨ 0x5510d0 ≤ a) → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨c1, c2, _⟩ := c_atS F inv sf sel (by omega) (by omega)
  have bnd := cb_atS F inv sf sel (by omega) (by omega)
  have kk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine keep_served spec inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [gpr_eq, kk]; omega
  · rw [gpr_eq, kk]; omega

theorem storeA (F : ScrubS b rP rC) {h s w i u es} (inv : Invariant installed h s w)
    (sf : SourceFacts h s) (sel : Control.selected s) (ip : s.RIP.toNat = b + 16)
    (step : Engine.step P s (.run i) = .next u es) :
    ∀ a, (a < 0x4510c0 ∨ 0x5510d0 ≤ a) → Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨_, a2, a3, a4⟩ := a_atS F inv sf sel ip
  have kk : (BitVec.ofNat 64 0).toNat = 0 := rfl
  have mod := Nat.mod_lt (s.regValue .r14).toNat (by decide : 0 < 8)
  refine keep_served F.w16 inv sel (ripOf ip (by have := F.small; omega)) step ?_ ?_
  · rw [gpr_eq, kk]; omega
  · rw [gpr_eq, kk]; omega

/-- The body-wipe stores keep the serving bytes, at a state with source facts. -/
theorem wipe_served : ∀ pc ∈ recRow.byHand, OwnStepKeepsSrc recRow pc := by
  have F := scrub_400edfS (SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill)
  intro pc mem h s w i u es sf inv _ _ sel ip _ step a q
  change pc ∈ bodyWipeStores at mem
  simp only [bodyWipeStores, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact storeA F inv sf sel ip step a (served_out q)
  · exact storeF F (k := 0) (by omega) (by omega) (by omega) F.w40 inv sf sel ip step a (served_out q)
  · exact storeF F (k := 1) (by omega) (by omega) (by omega) F.w43 inv sf sel ip step a (served_out q)
  · exact storeF F (k := 2) (by omega) (by omega) (by omega) F.w47 inv sf sel ip step a (served_out q)
  · exact storeF F (k := 3) (by omega) (by omega) (by omega) F.w51 inv sf sel ip step a (served_out q)
  · exact storeF F (k := 4) (by omega) (by omega) (by omega) F.w55 inv sf sel ip step a (served_out q)
  · exact storeF F (k := 5) (by omega) (by omega) (by omega) F.w59 inv sf sel ip step a (served_out q)
  · exact storeF F (k := 6) (by omega) (by omega) (by omega) F.w63 inv sf sel ip step a (served_out q)
  · exact storeF F (k := 7) (by omega) (by omega) (by omega) F.w67 inv sf sel ip step a (served_out q)

/-! ## Calls -/

theorem wrapper_noSys : noSys ⟨0x406580, 0x40659f, wrapperChain⟩ = true := by decide +kernel

theorem wrapper_onlySeal : ∀ row ∈ ReleasePC.cryptoCalls,
    (⟨0x406580, 0x40659f, wrapperChain⟩ : Span).has row.1 = true → row.1 = 0x40659f := by
  decide +kernel

/-- The seal wrapper: no SYSCALL, and the AES call's output object `[0x5510f1, ..)` lies above the
serving bytes. -/
theorem wrapper_calls : CallMissesP recRow ⟨0x406580, 0x40659f, wrapperChain⟩ where
  pending := fun _ parts _ call on => by
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    exact (sys_off wrapper_noSys parts.machine found (.inl phase) on).elim
  blocked := fun _ parts _ task en wait found phase on =>
    (sys_off wrapper_noSys parts.machine found (.inr (.inl ⟨wait, phase⟩)) on).elim
  crypto := fun {h w im e ret} inv parts past call on a q inside => by
    have pc := wrapper_onlySeal _ call.call (Span.has_iff.mpr ⟨on.1, on.2.1⟩)
    change e.before.RIP.toNat = 0x40659f at pc
    have transfers : PriorTransfers h := Sub.MTruncate.priorTransfers_of_machines inv (by
      intro x mem
      obtain ⟨p1, p2, cut⟩ := List.append_of_mem mem
      exact (past cut).machine)
    have place := Sub.Pid1Stack.ClaimsJCopy.placement_of_parts inv parts past transfers call
      (by intro at_; rw [at_] at pc; contradiction)
    let obj : ObjectBound := ⟨⟨.constant 0x5510f1, 0⟩, 0x3637⟩
    have found : Sub.Pid1Stack.ClaimsJCopy.outputObject e.before.RIP.toNat = some obj := by
      rw [pc]; rfl
    obtain ⟨base, atBase, hit⟩ := place obj found
    have start := Sub.Pid1Stack.ClaimsJCopy.objStart_at (o := obj) (lo := 0x5510f1) rfl atBase
    have low := (hit a inside).1
    have b := rec_bounds q
    omega

theorem rec_calls : ∀ p ∈ recRow.live, CallMissesP recRow p := by
  intro p mem
  change p ∈ ⟨0x406580, 0x40659f, wrapperChain⟩ :: (restoreLive ++ tailLive) at mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact wrapper_calls
  rcases List.mem_append.mp m with m | m
  · exact SendSrc.restore_calls recRow p m
  · exact SendSrc.tail_calls recRow p m

theorem rec_never : ∀ p ∈ recRow.dead, NeverSrc p := SendSrc.send_never

/-- `recRow` holds at a state with source facts. -/
theorem rec_holds_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    recRow.Holds h s :=
  Row.holds_srcNP recRow recRow_closed wipe_served rec_calls rec_never inv src

/-! ## One snapshot for the AES call and the write setup -/

private theorem capture_rip (s : KernelState) : (ThreadContext.capture s).RIP = s.RIP := rfl

/-- An anchor step of `recRow` starts at `0x403af3`, or at `0x4057dd` under `phaseChain`. -/
theorem rec_anchor {g x} (anch : recRow.Anchored g x) :
    ReleasePC.reached x.before.RIP.toNat = true ∧ (x.before.RIP.toNat = 0x403af3 ∨
      (x.before.RIP.toNat = 0x4057dd ∧ onSpan g (ThreadContext.capture x.before) (.at 0x4057dd phaseChain))) := by
  rcases anch with ⟨reach, p, mem, on⟩ | ⟨p, mem, -⟩
  · refine ⟨reach, ?_⟩
    have lo := on.1
    have hi := on.2.1
    simp only [recRow, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · left
      change 0x403af3 ≤ (ThreadContext.capture x.before).RIP.toNat at lo
      change (ThreadContext.capture x.before).RIP.toNat ≤ 0x403af3 at hi
      rw [capture_rip] at lo hi
      omega
    · right
      change 0x4057dd ≤ (ThreadContext.capture x.before).RIP.toNat at lo
      change (ThreadContext.capture x.before).RIP.toNat ≤ 0x4057dd at hi
      rw [capture_rip] at lo hi
      exact ⟨by omega, on⟩
  · simp [recRow] at mem

theorem not_anchor_unreached {g x} (r : ReleasePC.reached x.before.RIP.toNat = false) :
    ¬ recRow.Anchored g x := by
  intro anch
  have := (rec_anchor anch).1
  rw [r] at this
  cases this

theorem not_anchor_aes {g x} (pcx : x.before.RIP = 0x40659f) : ¬ recRow.Anchored g x := by
  intro anch
  have pcN : x.before.RIP.toNat = 0x40659f := by rw [pcx]; rfl
  rcases (rec_anchor anch).2 with e | ⟨e, -⟩ <;> omega

theorem sendRow_off_403af3 : ∀ p ∈ sendRow.live ++ sendRow.anchors,
    ¬ (p.lo ≤ 0x403af3 ∧ 0x403af3 ≤ p.hi) := by
  decide +kernel

/-- The last anchor step of `recRow` at the write setup comes before the AES call. -/
theorem anchor_before_call {h s pre call inside e0 rest0 h0 eC restC i}
    (win : SendWindow h s pre call inside e0 rest0)
    (noAnch : ∀ a x b j, rest0 = a ++ x :: b → x.decision = .run j → Control.selected x.before →
      ¬ sendRow.Anchored (pre ++ call :: (inside ++ e0 :: a)) x)
    (ret0 : ReleasePC.reached e0.before.RIP.toNat = false)
    (hEq : h = h0 ++ eC :: restC) (dec : eC.decision = .run i) (sel0 : Control.selected eC.before)
    (anch : recRow.Anchored h0 eC) :
    ∃ X, pre = h0 ++ eC :: X ∧ restC = X ++ call :: (inside ++ e0 :: rest0) := by
  have eq : h0 ++ eC :: restC = pre ++ call :: (inside ++ e0 :: rest0) := hEq.symm.trans win.split
  rcases List.append_eq_append_iff.mp eq with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact (not_anchor_aes win.callPC anch).elim
    | cons y a'' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, hr⟩ := h2
      exact ⟨a'', h1, hr⟩
  · exfalso
    cases c' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact not_anchor_aes win.callPC anch
    | cons y c'' =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, h3⟩ := h2
      rcases List.append_eq_append_iff.mp h3 with ⟨a3, hc, hd⟩ | ⟨c3, hc, hd⟩
      · cases a3 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hd
          obtain ⟨rfl, -⟩ := hd
          exact not_anchor_unreached ret0 anch
        | cons z a4 =>
          simp only [List.cons_append, List.cons.injEq] at hd
          obtain ⟨rfl, hr⟩ := hd
          obtain ⟨reach, at3 | ⟨at5, on5⟩⟩ := rec_anchor anch
          · obtain ⟨p, mem, lo, hi, -⟩ := win.stay a4 eC restC hr _ (here_capture sel0)
              (by rw [capture_rip]; exact reach)
            change p.lo ≤ (ThreadContext.capture eC.before).RIP.toNat at lo
            change (ThreadContext.capture eC.before).RIP.toNat ≤ p.hi at hi
            rw [capture_rip, at3] at lo hi
            exact sendRow_off_403af3 p mem ⟨lo, hi⟩
          · apply noAnch a4 eC restC i hr dec sel0
            refine .inl ⟨reach, .at 0x4057dd phaseChain, by simp [sendRow], ?_⟩
            rw [h1, hc] at on5
            exact on5
      · cases c3 with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hd
          obtain ⟨rfl, -⟩ := hd
          exact not_anchor_unreached ret0 anch
        | cons z c4 =>
          simp only [List.cons_append, List.cons.injEq] at hd
          obtain ⟨rfl, -⟩ := hd
          exact not_anchor_unreached (win.window _ (by rw [hc]; simp)).outside anch

/-- **The serving bytes at the write setup are those at the AES call.** -/
theorem rep_served_src {h s w pre call inside e0 rest0 old}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76)
    (win : SendWindow h s pre call inside e0 rest0)
    (invC : Invariant installed pre call.before old)
    (noAnch : ∀ a x b j, rest0 = a ++ x :: b → x.decision = .run j → Control.selected x.before →
      ¬ sendRow.Anchored (pre ++ call :: (inside ++ e0 :: a)) x)
    (chain : wrapperChain <+: callSites pre)
    (ret0 : ReleasePC.reached e0.before.RIP.toNat = false) :
    ∀ a, recRow.Q a → Control.gateByte s a = Control.gateByte call.before a := by
  have pcN : s.RIP.toNat = 0x400f76 := by rw [pc]; rfl
  have callN : call.before.RIP.toNat = 0x40659f := by rw [win.callPC]; rfl
  obtain ⟨h0, eC, w0, restC, i, hEq, -, dec, sel0, anch, -, bytesC, -, noAnchC⟩ :=
    rec_holds_src inv src _ (here_capture sel)
      ⟨⟨0x400ed2, 0x400f7d, []⟩, by simp [recRow, tailLive],
        by show 0x400ed2 ≤ (ThreadContext.capture s).RIP.toNat; rw [capture_rip, pcN]; decide,
        by show (ThreadContext.capture s).RIP.toNat ≤ 0x400f7d; rw [capture_rip, pcN]; decide,
        List.nil_prefix⟩
  have srcC : SourceFacts pre call.before := src_prefix src win.split
  obtain ⟨h0', eC', w0', restC', i', hEq', -, dec', sel0', anch', -, bytesC', -, noAnchC'⟩ :=
    rec_holds_src invC srcC _ (here_capture win.callSel)
      ⟨⟨0x406580, 0x40659f, wrapperChain⟩, by simp [recRow],
        by show 0x406580 ≤ (ThreadContext.capture call.before).RIP.toNat
           rw [capture_rip, callN]; decide,
        by show (ThreadContext.capture call.before).RIP.toNat ≤ 0x40659f
           rw [capture_rip, callN]; decide,
        chain⟩
  obtain ⟨X, preEq, restEq⟩ := anchor_before_call win noAnch ret0 hEq dec sel0 anch
  -- the two snapshots come from the same anchor step
  have same : eC' = eC := by
    have eq2 : h0 ++ eC :: X = h0' ++ eC' :: restC' := preEq.symm.trans hEq'
    rcases List.append_eq_append_iff.mp eq2 with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
    · cases a' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        exact h2.1.symm
      | cons y a'' =>
        exfalso
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, hx⟩ := h2
        apply noAnchC a'' eC' (restC' ++ call :: (inside ++ e0 :: rest0)) i'
          (by rw [restEq, hx]; simp) dec' sel0'
        rw [h1] at anch'
        exact anch'
    · cases c' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h2
        exact h2.1
      | cons y c'' =>
        exfalso
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, hx⟩ := h2
        apply noAnchC' c'' eC X i hx dec sel0
        rw [h1] at anch
        exact anch
  subst same
  intro a q
  exact (bytesC a q).trans (bytesC' a q).symm

/-- **The keys and the counter at the write setup**, from those at the AES call. -/
theorem rep_keys_counter_src {h s w pre call inside e0 rest0 old keys c}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76)
    (win : SendWindow h s pre call inside e0 rest0)
    (invC : Invariant installed pre call.before old)
    (noAnch : ∀ a x b j, rest0 = a ++ x :: b → x.decision = .run j → Control.selected x.before →
      ¬ sendRow.Anchored (pre ++ call :: (inside ++ e0 :: a)) x)
    (chain : wrapperChain <+: callSites pre)
    (ret0 : ReleasePC.reached e0.before.RIP.toNat = false)
    («slots» : keysAt call.before keys) (counter : bytesAt call.before 0x5510d0 (littleBytes 8 c)) :
    keysAt s keys ∧ bytesAt s 0x5510d0 (littleBytes 8 c) := by
  have same := rep_served_src inv src sel pc win invC noAnch chain ret0
  have qOf : ∀ a, (0x451060 ≤ a ∧ a < 0x451080) ∨ (0x5510d0 ≤ a ∧ a < 0x5510d8) → recRow.Q a := by
    rintro a (⟨lo, hi⟩ | ⟨lo, hi⟩)
    · exact ⟨(0x451060, 0x451080), by simp [recRow, servBytes], lo, hi⟩
    · exact ⟨(0x5510d0, 0x5510d8), by simp [recRow, servBytes], lo, hi⟩
  obtain ⟨reqSize, repSize, req, rep⟩ := «slots»
  have size := Crypto.littleBytes_size c
  refine ⟨⟨reqSize, repSize, ?_, ?_⟩, ?_⟩
  · exact Receive.bytesAt_of_gateByte_eq req (by omega) fun j hj =>
      same _ (qOf _ (.inl ⟨by omega, by omega⟩))
  · exact Receive.bytesAt_of_gateByte_eq rep (by omega) fun j hj =>
      same _ (qOf _ (.inl ⟨by omega, by omega⟩))
  · exact Receive.bytesAt_of_gateByte_eq counter (by omega) fun j hj =>
      same _ (qOf _ (.inr ⟨by omega, by omega⟩))

end Sub.SealSite.RecordSrc
end ProvableZdr.Gate.Proof
