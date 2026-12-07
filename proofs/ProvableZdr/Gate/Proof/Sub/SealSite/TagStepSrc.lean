import ProvableZdr.Gate.Proof.Sub.SealSite.RecordKeysSrc
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendReplyRow
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Src.LoadEntry
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhaseByte
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Dead
import ProvableZdr.Gate.Proof.Sub.Kept.OtherArmsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ScrubWipeSrc
import ProvableZdr.Gate.Proof.Sub.Kept.WipeStoreCore
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsDecryptSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseLoopsSrc
import ProvableZdr.Gate.Proof.Sub.Kept.LibStoresSrc
import ProvableZdr.Gate.Proof.Sub.Kept.CleanupCore
import ProvableZdr.Gate.Proof.Pid1Prov.OutputSpill
import ProvableZdr.Gate.Contracts.Receive.LoadSym
import ProvableZdr.Gate.Proof.WriteCensus.All
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W400400
import ProvableZdr.Gate.Proof.WriteCensus.Rows.W4011a0P10

/-! # The serving tag at the write setup

`rep_tag_src`: at the write setup `0x400f76` the state byte `0x5510e0` is 3.

Row `sendReply` (`Pid1Entries/SendReplyRow.lean`) holds at `0x400f76`: PID 1's last anchor step is
at the REQ/END marker `0x400e89`, where the walk's `ReqAt` gives the byte 3, and PID 1 has stayed
on the row's spans since. `tag_step` keeps the byte along every such edge, on source facts:

* PID 1's own gate instruction at a store the census does not bound away from the byte is either
  a by-hand store (`handPCs`, bounded below by the source facts), or a position PID 1 never takes
  under its call chain (`excluded`): under the REQ caller `[0x400020, 0x400e9d]`, `gate_phase` runs
  only its prologue and the REQ/END handler (`ReqArm.RInv.phase`, as in `ReqAtFormat.deadExits`);
  under the REP caller `[0x400020, 0x400eca]` it never runs the other arms
  (`Kept.otherArms_covers_never_src`). Both of `gate_phase`'s writers of the byte are excluded;
  the LOAD arm's writer and the terminal scrub are off the row.
* PID 1's step inside a crypto call keeps the byte (`RepPhase.crypto_state`).
* An edge on which PID 1 does not run keeps it by the copy-out bounds (`CallsCarrier`). -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86 X86Proofs
open CallSetup Census Census.Prov
open X86.Syntax (Reg)

namespace Sub.SealSite.TagSrc
open Sub.Kept
open Sub.Kept.PhaseSrc (ctxOf here_of anchor_step pc_of_at rbx_of_mov rdi_at rdiRow)
open Sub.Pid1OpenSites.Launch.ReqArm (reqPCs proPCs rinv_of_parts)

/-- PID 1's selected own step at `pc` keeps the state byte, at a state with source facts. -/
def KeepS (pc : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP.toNat = pc → Engine.step P s (.run i) = .next u es →
    Control.gateByte u 0x5510e0 = Control.gateByte s 0x5510e0

/-- A `regDisp` store of the write census whose bytes miss the state byte keeps it. (a copy of
`Pid1Entries.State.keep_regDisp`.) -/
theorem keep_regDisp {pc : BitVec 64} {reg : Fin 16} {disp : BitVec 64} {wd : Nat}
    (spec : WriteCensus.WriteSpec pc (.regDisp reg disp wd))
    {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP = pc)
    (step : Engine.step P s (.run i) = .next u es)
    (nowrap : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd < 2 ^ 64)
    (miss : (WriteCensus.gpr64 s reg).toNat + disp.toNat + wd ≤ 0x5510e0 ∨
      0x5510e0 < (WriteCensus.gpr64 s reg).toNat + disp.toNat) :
    Control.gateByte u 0x5510e0 = Control.gateByte s 0x5510e0 := by
  apply (spec inv sel ip step).1 0x5510e0
  rintro ⟨j, hj, e⟩
  have one : (WriteCensus.gpr64 s reg + disp).toNat =
      (WriteCensus.gpr64 s reg).toNat + disp.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [add_toNat_of_lt (by rw [one]; omega), one] at e
  omega

/-! ## The by-hand stores -/

/-- `memset`'s and `memcpy`'s `rep` stores keep the bytes of `[8, 0x5510e9)` off the stack page. -/
theorem lib_keep : ∀ pc ∈ LibStores.repStorePCs, KeepS pc := by
  intro pc mem h s w i u es inv src sel ip step
  exact LibStores.rep_keepsS pc mem inv src sel ip step 0x5510e0
    (show LibStores.RepClear 0x5510e0 by unfold LibStores.RepClear; decide)

/-- `Request::cleanup`'s store `0x400487` lies in `[0x451080, 0x451098)`. -/
theorem keep_400487 : KeepS 0x400487 := by
  intro h s w i u es inv src sel ip step
  exact LibStores.cleanup_400487S inv src sel ip step 0x5510e0 (.inr (by decide))

/-- `Request::cleanup`'s lane clear `movq $0, 0x18(%rbp)` at `0x40042e`, with `rbp = 0x451080`. -/
theorem keep_40042e : KeepS 0x40042e := by
  intro h s w i u es inv src sel ip step
  have rb := LibStores.rbp_body_src inv src sel (by omega) (by omega)
  have g : (WriteCensus.gpr64 s 5).toNat = 0x451080 := by
    show (s.regValue .rbp).toNat = 0x451080
    rw [rb]; rfl
  have d : (0x18 : BitVec 64).toNat = 0x18 := rfl
  refine keep_regDisp WriteCensus.W400400.write40042e inv sel (BitVec.eq_of_toNat_eq ip) step ?_ ?_
  · rw [g, d]; omega
  · rw [g, d]; omega

/-- The REQ arm's body wipe stores into `[0x4510c0, 0x5510d0)`. -/
theorem wipe_keep : ∀ pc ∈ bodyWipeStores, KeepS pc := by
  have F := SlotLoops.scrub_400edfS (SaveCalls.phaseR14Slot_src Pid1Prov.outputSpill)
  intro pc mem h s w i u es inv sf sel ip step
  have out : (0x5510e0 : Nat) < 0x4510c0 ∨ 0x5510d0 ≤ 0x5510e0 := .inr (by decide)
  simp only [bodyWipeStores, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RecordSrc.storeA F inv sf sel ip step _ out
  · exact RecordSrc.storeF F (k := 0) (by omega) (by omega) (by omega) F.w40 inv sf sel ip step _ out
  · exact RecordSrc.storeF F (k := 1) (by omega) (by omega) (by omega) F.w43 inv sf sel ip step _ out
  · exact RecordSrc.storeF F (k := 2) (by omega) (by omega) (by omega) F.w47 inv sf sel ip step _ out
  · exact RecordSrc.storeF F (k := 3) (by omega) (by omega) (by omega) F.w51 inv sf sel ip step _ out
  · exact RecordSrc.storeF F (k := 4) (by omega) (by omega) (by omega) F.w55 inv sf sel ip step _ out
  · exact RecordSrc.storeF F (k := 5) (by omega) (by omega) (by omega) F.w59 inv sf sel ip step _ out
  · exact RecordSrc.storeF F (k := 6) (by omega) (by omega) (by omega) F.w63 inv sf sel ip step _ out
  · exact RecordSrc.storeF F (k := 7) (by omega) (by omega) (by omega) F.w67 inv sf sel ip step _ out

/-- The decrypt-failure wipe stores into `[0x4510c8, 0x5510d1)`. -/
theorem decrypt_keep : ∀ pc ∈ PhaseLoops.Decrypt.storePCs, KeepS pc := by
  intro pc mem h s w i u es inv src sel ip step
  exact PhaseLoops.Decrypt.decrypt_withinS pc mem inv src sel ip step 0x5510e0 (.inr (by decide))

/-- `gate_phase`'s exit wipe stores below `0x5510dc`. -/
theorem exit_keep : ∀ pc ∈ SlotLoose.wipeStorePCs, KeepS pc := by
  intro pc mem h s w i u es inv src sel ip step
  exact SlotLoose.wipe_stores_frame pc mem inv (Pid1Entries.Wipe.postInvS inv src) sel ip step
    0x5510e0 (.inr (by decide))

/-- The pipe-array store `0x403a1a` lies in `[0x451080, 0x451098)`. -/
theorem keep_403a1a : KeepS 0x403a1a := by
  intro h s w i u es inv src sel ip step
  exact PhaseLoops.Pipe.pipe_withinS inv src sel ip step 0x5510e0 (.inr (by decide))

/-! ### Stores through the session pointer -/

/-- Copy of `Pid1Entries.State.stateRbxOK`. -/
def rbxOK (pc : Nat) : Bool :=
  ReleasePC.reached pc && Session.rbxLive.any (fun p => p.chain.isEmpty && p.has pc) &&
    WriteCensus.All.allEntries.all fun row => row.1.toNat != pc ||
      match row.2 with
      | .none => true
      | .regDisp reg disp w =>
          decide (reg = 3) && decide (0x44e040 + disp.toNat + w < 2 ^ 64) &&
            decide (0x44e040 + disp.toNat + w ≤ 0x5510e0 ∨ 0x5510e0 < 0x44e040 + disp.toNat)
      | _ => false

set_option maxRecDepth 100000 in
theorem rbx_ok : [0x402c02, 0x4033f6].all rbxOK = true := by decide +kernel

/-- Copy of `Pid1Entries.State.stateRbxOK_keeps` with `Session.Src.rbx_at`. -/
theorem rbxOK_keeps {pc : Nat} (ok : rbxOK pc = true) : KeepS pc := by
  intro h s w i u es inv src active at_ step
  unfold rbxOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨⟨reach, span⟩, entries⟩ := ok
  obtain ⟨p, pmem, pok⟩ := List.any_eq_true.mp span
  rw [Bool.and_eq_true, List.isEmpty_iff, Span.has_iff] at pok
  obtain ⟨nil, lo, hi⟩ := pok
  subst at_
  have rb : (ctxOf s).get .rbx = 0x44e040 :=
    Session.Src.rbx_at _ (Nat.le_refl _) inv src (ctxOf s) (here_of active)
      ⟨p, pmem, lo, hi, by rw [nil]; exact List.nil_prefix⟩
  obtain ⟨wk, row, spec⟩ := WriteCensus.All.writeSpec_of_reached (pc := s.RIP) reach
  have e := List.all_eq_true.mp entries _ row
  simp only [bne_self_eq_false, Bool.false_or] at e
  refine (spec inv active rfl step).1 0x5510e0 ?_
  cases wk with
  | none => exact fun may => may
  | regDisp reg disp wd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨r3, nowrap⟩, miss⟩ := e
    subst r3
    rintro ⟨j, hj, eq⟩
    have g : WriteCensus.gpr64 s 3 = 0x44e040 := rb
    rw [g] at eq
    have addrEq : ((0x44e040 : BitVec 64) + disp + BitVec.ofNat 64 j).toNat =
        0x44e040 + disp.toNat + j := by
      have k : (0x44e040 : BitVec 64).toNat = 0x44e040 := rfl
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, k]
      omega
    rw [addrEq] at eq
    omega
  | _ => simp at e

/-! ### The failure-lane clear -/

/-- `rbx` from `mov %rdi,%rbx` at `0x4011b1` to the failure-lane clear `0x4039a1`. (a copy of
`Pid1Entries.State.failLaneRbxRow`.) -/
def failLaneRbxRow : Row where
  anchors := [Span.at 0x4011b1 []]
  live := [
    ⟨0x4011b4, 0x4011ba, []⟩,
    ⟨0x4012ad, 0x4012b3, []⟩,
    ⟨0x402bdf, 0x402d1b, []⟩,
    ⟨0x4032c7, 0x403415, []⟩,
    ⟨0x4036a8, 0x40375b, []⟩,
    ⟨0x40398d, 0x4039a1, []⟩,
    ⟨0x4066d0, 0x406714, [0x402bfc]⟩,
    ⟨0x400100, 0x400117, [0x402c16]⟩,
    ⟨0x400100, 0x400117, [0x402c2e]⟩,
    ⟨0x400100, 0x400117, [0x402c3f]⟩,
    ⟨0x4066d0, 0x406714, [0x402c62]⟩,
    ⟨0x400160, 0x400170, [0x403379]⟩,
    ⟨0x400220, 0x400234, [0x403409]⟩,
    ⟨0x400310, 0x40032a, [0x4036db]⟩,
    ⟨0x400280, 0x400297, [0x40399c]⟩]
  regs := [.rbx]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem failLaneRbx_closed : failLaneRbxRow.closed = true := by kept_closed failLaneRbxRow

/-- `rbx` is the session pointer at `0x4039a1`. (a copy of `Pid1Entries.State.failLaneRbx_holds`
on source facts.) -/
theorem failLane_rbx {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP.toNat = 0x4039a1) : s.regValue .rbx = 0x44e040 := by
  have onLive : ∃ p ∈ failLaneRbxRow.live, onSpan h (ctxOf s) p := by
    refine ⟨⟨0x40398d, 0x4039a1, []⟩, by simp [failLaneRbxRow], ?_, ?_, List.nil_prefix⟩
    · show 0x40398d ≤ s.RIP.toNat
      omega
    · show s.RIP.toNat ≤ 0x4039a1
      omega
  obtain ⟨h0, e0, w0, rest, i, eq, inv0, dec, sel0, anch, regs, _⟩ :=
    Row.holds_regs_src failLaneRbxRow failLaneRbx_closed
      (fun _ mem => by simp [failLaneRbxRow] at mem) rfl
      (fun _ mem => by simp [failLaneRbxRow] at mem) inv src (ctxOf s) (here_of sel) onLive
  show (ctxOf s).get .rbx = 0x44e040
  rw [regs .rbx (by simp [failLaneRbxRow])]
  have step := anchor_step inv eq dec
  rcases anch with ⟨_, p, pmem, lo, hi, _⟩ | ⟨p, pmem, _⟩
  · simp only [failLaneRbxRow, List.mem_singleton] at pmem
    subst pmem
    have rip : e0.before.RIP = 0x4011b1 := pc_of_at rfl rfl lo hi
    have ripN : e0.before.RIP.toNat = 0x4011b1 := by rw [rip]; rfl
    show e0.after.regValue .rbx = 0x44e040
    rw [rbx_of_mov inv0 sel0 step rip]
    exact rdi_at inv0 (src_prefix src eq) (here_of sel0) ⟨⟨0x4011a0, 0x4011b1, []⟩,
      by simp [rdiRow], by show 0x4011a0 ≤ e0.before.RIP.toNat; omega,
      by show e0.before.RIP.toNat ≤ 0x4011b1; omega, List.nil_prefix⟩
  · simp [failLaneRbxRow] at pmem

/-- `movq $0, 0x3058(%rbx)` at `0x4039a1` writes `[0x451098, 0x4510a0)`. -/
theorem keep_4039a1 : KeepS 0x4039a1 := by
  intro h s w i u es inv src sel ip step
  have rb := failLane_rbx inv src sel ip
  have g : (WriteCensus.gpr64 s 3).toNat = 0x44e040 := by
    show (s.regValue .rbx).toNat = 0x44e040
    rw [rb]; rfl
  have d : (0x3058 : BitVec 64).toNat = 0x3058 := rfl
  refine keep_regDisp WriteCensus.W4011a0P10.write4039a1 inv sel (BitVec.eq_of_toNat_eq ip) step ?_ ?_
  · rw [g, d]; omega
  · rw [g, d]; omega

/-! ### All by-hand stores -/

def handPCs : List Nat :=
  LibStores.repStorePCs ++ [0x40042e, 0x400487] ++ bodyWipeStores ++ PhaseLoops.Decrypt.storePCs ++
    SlotLoose.wipeStorePCs ++ [0x402c02, 0x4033f6, 0x4039a1, 0x403a1a]

theorem hand_keep : ∀ pc ∈ handPCs, KeepS pc := by
  intro pc mem
  unfold handPCs at mem
  rcases List.mem_append.mp mem with mem | last
  · rcases List.mem_append.mp mem with mem | exit
    · rcases List.mem_append.mp mem with mem | dec
      · rcases List.mem_append.mp mem with mem | wipe
        · rcases List.mem_append.mp mem with lib | clean
          · exact lib_keep pc lib
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at clean
            rcases clean with rfl | rfl
            · exact keep_40042e
            · exact keep_400487
        · exact wipe_keep pc wipe
      · exact decrypt_keep pc dec
    · exact exit_keep pc exit
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at last
    rcases last with rfl | rfl | rfl | rfl
    · exact rbxOK_keeps (List.all_eq_true.mp rbx_ok _ (by simp))
    · exact rbxOK_keeps (List.all_eq_true.mp rbx_ok _ (by simp))
    · exact keep_4039a1
    · exact keep_403a1a

/-! ## Positions PID 1 never takes -/

def reqChain : List Nat := [0x400020, 0x400e9d]
def repChain : List Nat := [0x400020, 0x400eca]

/-- Under the REQ caller, `gate_phase` stays on its prologue and the REQ/END handler. Copy of
`ReqAtFormat.deadExits` for any PC off both. -/
theorem req_never {pc : Nat} (npro : proPCs.contains pc = false)
    (nreq : reqPCs.contains pc = false) (reached : ReleasePC.reached pc = true) :
    Never (Span.at pc reqChain) := by
  intro h s w inv parts past ctx here on
  obtain ⟨lo, hi, pre⟩ := on
  have rip : ctx.RIP.toNat = pc := Nat.le_antisymm hi lo
  obtain ⟨tail, eq⟩ := pre
  cases cs : callStack h with
  | nil => simp [reqChain, callSites, cs] at eq
  | cons g r1 =>
    cases r1 with
    | nil => simp [reqChain, callSites, cs] at eq
    | cons f rest =>
      simp only [reqChain, callSites, cs, List.map_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at eq
      obtain ⟨pg, pf, _⟩ := eq
      have top := fnTop_of_parts inv parts past
      obtain ⟨b, rfl⟩ := ChildSetup.ReqAtFormat.stack_three inv top cs pf.symm
      have rinv := rinv_of_parts inv parts past (fun {front x back} split => by
        obtain ⟨v, inv'⟩ := Receive.inv_step_source inv split
        exact fun active atPC noChild => ChildSetup.ReqAtFormat.kindAtRequest inv'
          (fun {pre' x' tail'} split' =>
            past (tail := tail' ++ x :: back) (by rw [split, split']; simp))
          active atPC noChild)
      rcases rinv.phase g f b cs pg.symm pf.symm ctx here (rip ▸ reached) with tag | inReq
      · have m : proPCs.contains pc = true := List.contains_iff_mem.mpr (rip ▸ tag.mem)
        rw [m] at npro
        cases npro
      · have m : reqPCs.contains pc = true := List.contains_iff_mem.mpr (rip ▸ inReq)
        rw [m] at nreq
        cases nreq

/-- A span position at `pc` that PID 1 never takes. -/
def excluded (p : Span) (pc : Nat) : Bool :=
  (p.chain == reqChain && !proPCs.contains pc && !reqPCs.contains pc) ||
    (p.chain == repChain && covers otherArms.live pc repChain)

theorem never_excluded {h s w ctx} {p : Span} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (here : Here s ctx) (reached : ReleasePC.reached ctx.RIP.toNat = true)
    (on : onSpan h ctx p) (ex : excluded p ctx.RIP.toNat = true) : False := by
  obtain ⟨_, _, pre⟩ := on
  unfold excluded at ex
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ex
  rcases ex with ⟨⟨ch, npro⟩, nreq⟩ | ⟨ch, cov⟩
  · rw [ch] at pre
    exact req_never npro nreq reached inv (parts_of_src src) (past_of_src src) ctx here
      ⟨Nat.le_refl _, Nat.le_refl _, pre⟩
  · rw [ch] at pre
    exact otherArms_covers_never_src cov src inv (parts_of_src src) (past_of_src src) ctx here
      ⟨Nat.le_refl _, Nat.le_refl _, pre⟩

/-! ## The census -/

abbrev replySpans : List Span := Pid1Entries.State.sendReply.live ++ Pid1Entries.State.sendReply.anchors

/-- The state byte as the bytes of a row. -/
def tagRow : Row where
  anchors := []
  live := []
  bytes := [(0x5510e0, 0x5510e1)]

/-- A store of the census off the row's spans, bounded away from the byte, by hand, or at a
position PID 1 never takes under every span that holds it. -/
def safe (row : BitVec 64 × WriteCensus.WriteKind) : Bool :=
  !replySpans.any (fun p => p.has row.1.toNat) || writeOK tagRow row.1.toNat row.2 ||
    handPCs.contains row.1.toNat ||
    replySpans.all (fun p => !p.has row.1.toNat || excluded p row.1.toNat)

/-! One kernel check per census region. -/

set_option maxRecDepth 100000 in
theorem writes_SpecialRows : WriteCensus.SpecialRows.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400000 : WriteCensus.W400000.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400014 : WriteCensus.W400014.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400047 : WriteCensus.W400047.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400083 : WriteCensus.W400083.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4000c0 : WriteCensus.W4000c0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4000e0 : WriteCensus.W4000e0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400100 : WriteCensus.W400100.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400120 : WriteCensus.W400120.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400140 : WriteCensus.W400140.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400160 : WriteCensus.W400160.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400180 : WriteCensus.W400180.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4001a0 : WriteCensus.W4001a0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4001c0 : WriteCensus.W4001c0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4001e0 : WriteCensus.W4001e0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400200 : WriteCensus.W400200.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400220 : WriteCensus.W400220.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400240 : WriteCensus.W400240.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400260 : WriteCensus.W400260.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400280 : WriteCensus.W400280.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4002a0 : WriteCensus.W4002a0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4002c0 : WriteCensus.W4002c0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4002e0 : WriteCensus.W4002e0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400310 : WriteCensus.W400310.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400330 : WriteCensus.W400330.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400350 : WriteCensus.W400350.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400370 : WriteCensus.W400370.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400390 : WriteCensus.W400390.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4003b0 : WriteCensus.W4003b0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4003d0 : WriteCensus.W4003d0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4003f0 : WriteCensus.W4003f0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400400 : WriteCensus.W400400.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400510 : WriteCensus.W400510.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400560 : WriteCensus.W400560.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4005f0 : WriteCensus.W4005f0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400980P0 : WriteCensus.W400980P0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400980P1 : WriteCensus.W400980P1.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W400980P2 : WriteCensus.W400980P2.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P00 : WriteCensus.W4011a0P00.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P01 : WriteCensus.W4011a0P01.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P02 : WriteCensus.W4011a0P02.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P03 : WriteCensus.W4011a0P03.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P04 : WriteCensus.W4011a0P04.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P05 : WriteCensus.W4011a0P05.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P06 : WriteCensus.W4011a0P06.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P07 : WriteCensus.W4011a0P07.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P08 : WriteCensus.W4011a0P08.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P09 : WriteCensus.W4011a0P09.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P10 : WriteCensus.W4011a0P10.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P11 : WriteCensus.W4011a0P11.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P12 : WriteCensus.W4011a0P12.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P13 : WriteCensus.W4011a0P13.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P14 : WriteCensus.W4011a0P14.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P15 : WriteCensus.W4011a0P15.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P16 : WriteCensus.W4011a0P16.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P17 : WriteCensus.W4011a0P17.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P18 : WriteCensus.W4011a0P18.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P19 : WriteCensus.W4011a0P19.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4011a0P20 : WriteCensus.W4011a0P20.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W405e1f : WriteCensus.W405e1f.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W405e30 : WriteCensus.W405e30.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W405e40 : WriteCensus.W405e40.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W405e49 : WriteCensus.W405e49.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W405e60 : WriteCensus.W405e60.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W405e70 : WriteCensus.W405e70.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406010 : WriteCensus.W406010.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406060 : WriteCensus.W406060.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4062b0 : WriteCensus.W4062b0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406310 : WriteCensus.W406310.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4063b0 : WriteCensus.W4063b0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406410 : WriteCensus.W406410.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406520 : WriteCensus.W406520.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406578 : WriteCensus.W406578.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406580 : WriteCensus.W406580.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4065d0 : WriteCensus.W4065d0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4066d0 : WriteCensus.W4066d0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406720 : WriteCensus.W406720.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W4067f0 : WriteCensus.W4067f0.entries.all safe = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem writes_W406820 : WriteCensus.W406820.entries.all safe = true := by decide +kernel

/-- Every store of the write census is safe for the byte. -/
theorem writes : WriteCensus.All.allEntries.all safe = true := by
  rw [WriteCensus.All.allEntries, List.all_flatten]
  simp only [WriteCensus.All.allRegions, List.all_cons, List.all_nil, Bool.and_true,
    writes_SpecialRows, writes_W400000, writes_W400014, writes_W400047, writes_W400083, writes_W4000c0, writes_W4000e0, writes_W400100, writes_W400120, writes_W400140, writes_W400160, writes_W400180, writes_W4001a0, writes_W4001c0, writes_W4001e0, writes_W400200, writes_W400220, writes_W400240, writes_W400260, writes_W400280, writes_W4002a0, writes_W4002c0, writes_W4002e0, writes_W400310, writes_W400330, writes_W400350, writes_W400370, writes_W400390, writes_W4003b0, writes_W4003d0, writes_W4003f0, writes_W400400, writes_W400510, writes_W400560, writes_W4005f0, writes_W400980P0, writes_W400980P1, writes_W400980P2, writes_W4011a0P00, writes_W4011a0P01, writes_W4011a0P02, writes_W4011a0P03, writes_W4011a0P04, writes_W4011a0P05, writes_W4011a0P06, writes_W4011a0P07, writes_W4011a0P08, writes_W4011a0P09, writes_W4011a0P10, writes_W4011a0P11, writes_W4011a0P12, writes_W4011a0P13, writes_W4011a0P14, writes_W4011a0P15, writes_W4011a0P16, writes_W4011a0P17, writes_W4011a0P18, writes_W4011a0P19, writes_W4011a0P20, writes_W405e1f, writes_W405e30, writes_W405e40, writes_W405e49, writes_W405e60, writes_W405e70, writes_W406010, writes_W406060, writes_W4062b0, writes_W406310, writes_W4063b0, writes_W406410, writes_W406520, writes_W406578, writes_W406580, writes_W4065d0, writes_W4066d0, writes_W406720, writes_W4067f0, writes_W406820]

/-! ## The step -/

/-- **The state byte along the row.** Every edge whose PID-1 step stays on `sendReply`'s spans keeps
the state byte. -/
theorem tag_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (run : Engine.step P s d = .next u es)
    (stays : ∀ i, d = .run i → Control.selected s → ReleasePC.reached s.RIP.toNat = true →
      ∃ p ∈ replySpans, onSpan h (ThreadContext.capture s) p) :
    Control.gateByte u 0x5510e0 = Control.gateByte s 0x5510e0 := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i, rfl, on⟩ := own
    rcases inv.endpoint.refined.machine.control on with gate | crypto
    case inr =>
      exact (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhaseByte
        ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase.crypto_state) inv src crypto on run
    have reached := gate_reached_of_gateInstruction gate
    by_cases hand : s.RIP.toNat ∈ handPCs
    · exact hand_keep _ hand inv src on rfl run
    obtain ⟨p, m, onp⟩ := stays i rfl on reached
    have hasP : p.has s.RIP.toNat = true := has_of_on onp
    have inAny : replySpans.any (fun q => q.has s.RIP.toNat) = true := List.any_eq_true.mpr ⟨p, m, hasP⟩
    by_cases ex : excluded p s.RIP.toNat = true
    · exact (never_excluded inv src (here_of on) reached onp ex).elim
    refine own_bytes_of_ok (r := tagRow) inv (parts_of_src src) (past_of_src src) on reached
      (fun wk row => ?_) run 0x5510e0 ⟨_, List.mem_cons_self, by decide, by decide⟩
    have ok := List.all_eq_true.mp writes _ row
    dsimp only [safe] at ok
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at ok
    rcases ok with ((off | ok) | hd) | all
    · rw [inAny] at off
      cases off
    · exact ok
    · exact absurd (List.contains_iff_mem.mp hd) hand
    · have e := List.all_eq_true.mp all p m
      simp only [hasP, Bool.not_true, Bool.false_or] at e
      exact absurd e ex
  · have issue : CallsCarrier.IssueBounds Pid1Entries.State.StateByte :=
      fun prior facts on site step => Pid1Entries.State.Calls.stateBounds_at_issue
        ⟨SlotCalls.ioctlRbx_src, Pid1Prov.outputSpill⟩ prior facts on site step
    exact peer_step_bytes (Q := Pid1Entries.State.StateByte) (fun _ q => q ▸ ⟨by decide, by decide⟩)
      inv (parts_of_src src) run (fun i d on => own ⟨i, d, on⟩)
      (fun c => CallsCarrier.pendingCall_q issue inv src c)
      (fun _ _ _ got ph => CallsCarrier.blocked_q issue inv src got ph) _ rfl

/-- One byte from `gateByte`. -/
theorem tag_bytes {h s} (m : Control.MachineControl h s) (sel : Control.selected s)
    (tag : Control.gateByte s 0x5510e0 = some 3) : bytesAt s 0x5510e0 (octets [3]) := by
  apply Receive.bytesAt_of_gateBytes m sel
  intro k
  obtain ⟨k, lt⟩ := k
  have lt1 : k < 1 := lt
  obtain rfl : k = 0 := by omega
  exact tag

end Sub.SealSite.TagSrc

namespace Sub.SealSite
open Sub.Kept TagSrc

/-- **The serving tag** at the write setup `0x400f76`: the state byte is 3. PID 1's last anchor step
of `sendReply` is at the REQ/END marker `0x400e89`, where the walk gives 3 (`ReqAt`), and every
edge since keeps the byte (`tag_step`). -/
theorem rep_tag_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76) : bytesAt s 0x5510e0 (octets [3]) := by
  have hpc : s.RIP.toNat = 0x400f76 := by rw [pc]; rfl
  have live : ∃ p ∈ Pid1Entries.State.sendReply.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e90, 0x400fa9, []⟩, List.mem_cons_self, by change 0x400e90 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x400fa9; omega, List.nil_prefix⟩
  obtain ⟨g, e, _, tail, i, cut, prior, dec, active, anchor, _, _, stay, _⟩ :=
    Row.holds_regs_src Pid1Entries.State.sendReply Pid1Entries.State.sendReply_closed
      (fun _ m => nomatch m) rfl (fun _ m => nomatch m) inv src _ (here_capture sel) live
  rcases anchor with ⟨_, p, mem, lo, hi, _⟩ | ⟨_, never, _⟩
  · obtain rfl : p = Span.at 0x400e89 := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x400e89 := Nat.le_antisymm hi lo
    have srcE := Pid1FdSources.src_at src cut
    have state0 : Control.gateByte e.before 0x5510e0 = some 3 := by
      have vis := (Pid1Entries.walk_src prior srcE).live active
      rw [ip] at vis
      unfold Pid1Entries.Vis at vis
      rw [show Pid1Entries.locTable.lookup 0x400e89 = some .request from by decide] at vis
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, state⟩ := vis.1
      exact state
    have start : Control.gateByte e.after 0x5510e0 = some 3 := by
      rw [tag_step prior srcE (Pid1FdSources.step_at inv cut) (fun _ _ _ _ =>
        ⟨Span.at 0x400e89, List.mem_append_right _ List.mem_cons_self,
          by change 0x400e89 ≤ e.before.RIP.toNat; omega,
          by change e.before.RIP.toNat ≤ 0x400e89; omega, List.nil_prefix⟩), state0]
    apply tag_bytes inv.endpoint.refined.machine sel
    exact Pid1FdSources.after_anchor (C := fun _ k => Control.gateByte k 0x5510e0 = some 3)
      inv cut start (fun q x post split old => by
        show Control.gateByte x.after 0x5510e0 = some 3
        have atX : h = (g ++ e :: q) ++ x :: post := by rw [cut, split]; simp
        obtain ⟨_, ix⟩ := Pid1FdSources.inv_at inv atX
        rw [tag_step ix (Pid1FdSources.src_at src atX) (Pid1FdSources.step_at inv atX)
          (fun _ _ selX reached => stay q x post split _ (here_capture selX) reached)]
        exact (old : Control.gateByte x.before 0x5510e0 = some 3))
  · cases never

end Sub.SealSite

end ProvableZdr.Gate.Proof
