import ProvableZdr.Gate.Contracts.Receive.MainRowsB
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Contracts.Receive.ReqEndRows
import ProvableZdr.Gate.Proof.ReceiveRunSilent
import ProvableZdr.Gate.Contracts.Receive.WeightsHeader
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Forward main-stack invariant for `gate_main` (`0x400980 .. 0x401190`)

Proves `MainStackInv` by forward induction on every reached invariant history:
- At `0x40000a` (`call 0x400980`), `RSP = 0x44c000` (from `0x400003: lea 0x4bff6(%rip), %rsp`).
- Across the 7 prologue instructions `0x400980 .. 0x40098a`, `RSP` descends from `0x44bff8` to `0x44bfa0`.
- Throughout the body of `gate_main` (`MainRows.InMainBody`, covering `0x400b5d`, `0x400da8`, `0x400fb8`),
  `RSP = 0x44bfa0`, and every outstanding call frame returning into `MainRows.InMainBody` has
  `slot = 0x44bf98`.

Exports:
- `gateMain_body_rsp`: at any selected `MainRows.InMainBody` PC (in particular `0x400b5d`,
  `0x400da8`, `0x400fb8`), `s.regValue .rsp = 0x44bfa0`.
- `mainStackInv_boot`, `mainStackInv_step_at`: the boot state and one edge, from premises at the edge's
  source (for inductions along one history).
- `loadMainStack_of_premises` is in `MainStackLoad` (it needs `LoadCryptoStep`). -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Machine X86.UserProcess
open X86Proofs X86Proofs.Lift CallSetup CryptoBridge

/-! ### Static control-flow tables for `MainStackInv` -/

private def WatchedPC (pc : BitVec 64) : Prop :=
  pc = 0x40000a ∨ (0x400980 ≤ pc.toNat ∧ pc.toNat ≤ 0x40098a) ∨ MainRows.InMainBody pc.toNat

set_option maxRecDepth 16384 in
private theorem no_syscall_ret_watched :
    syscallPCs.all (fun p =>
      let n := (BitVec.add p 2).toNat
      n != 0x40000a && !(0x400980 ≤ n && n < 0x4011a0)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem no_crypto_ret_watched :
    ReleasePC.cryptoCalls.all (fun r =>
      r.2.2 != 0x40000a && !(0x400980 ≤ r.2.2 && r.2.2 < 0x4011a0)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem no_call_cont_start_or_prol :
    gateCallSites.all (fun r =>
      let c := (BitVec.add r.pc (BitVec.ofNat 64 r.form.length)).toNat
      c != 0x40000a && !(0x400980 ≤ c && c ≤ 0x40098a)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem call_outside_main_cont :
    gateCallSites.all (fun r =>
      if 0x400980 ≤ r.pc.toNat && r.pc.toNat < 0x4011a0 then true
      else let c := (BitVec.add r.pc (BitVec.ofNat 64 r.form.length)).toNat
           c < 0x400980 || 0x4011a0 ≤ c) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem no_call_in_prol_or_epil :
    gateCallSites.all (fun r =>
      let p := r.pc.toNat
      !(0x400980 ≤ p && p < 0x40098e) && !(0x4009a6 ≤ p && p ≤ 0x4009b4)) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem start_call_arrival_props :
    previousStart 0x40000a == some 0x400003 &&
    !(0x40000a ∈ ReleasePC.repeatString) &&
    !(0x40000a ∈ indirectTargets) &&
    !savedContinuation 0x40000a &&
    !markedBranchTarget 0x40000a = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem indirect_cannot_hit_start_or_prol :
    [0x400bd7, 0x400c02, 0x400d21].all (fun src =>
      (relativeBranchAt src).isNone &&
      (0x40000a :: (List.range 11).map (0x400980 + ·)).all (fun dst =>
        previousStart dst != some src &&
        !(dst ∈ ReleasePC.repeatString) &&
        !(dst ∈ indirectTargets) &&
        !savedContinuation dst)) = true := by
  decide +kernel

/-! ### Helper lemmas for context preservation and arrival elimination -/

private theorem reached_of_gateAt {h s} (m : Control.MachineControl h s)
    (sel : Control.selected s) (lo : 0x400000 ≤ s.RIP.toNat) (hi : s.RIP.toNat < 0x407000) :
    ReleasePC.reached s.RIP.toNat = true := by
  obtain ⟨loc, located, _⟩ := (m.gateAt sel lo hi).location
  cases ok : ReleasePC.reached s.RIP.toNat with
  | true => rfl
  | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at located

private theorem ctxFrame_not_watched_from_none {s u ctx}
    (old : Coverage.Pid1Ctx s) (frame : Coverage.CtxFrame s u)
    (noneS : Control.scrubContext s = none)
    (foundU : Control.scrubContext u = some ctx) :
    ¬ WatchedPC ctx.RIP := by
  have checkSource {src : Machine.ThreadContext} (held : Coverage.Source s src)
      (rip : ctx.RIP = src.RIP) : ¬ WatchedPC ctx.RIP := by
    rcases held with ⟨sel, rfl⟩ | ⟨task, lookup, ph⟩ | ⟨task, entry, v, lookup, carries, rfl⟩
    · have h := Control.activeContext sel.1 sel.2
      rw [noneS] at h; cases h
    · have h : Control.scrubContext s = some src := by simp [Control.scrubContext, lookup, ph]
      rw [noneS] at h; cases h
    · obtain ⟨pc, ret, regs, _, _⟩ := Coverage.MeasuredEntry.of_carries (old.2 task lookup) carries
      have noSys := List.all_eq_true.mp no_syscall_ret_watched pc regs.site
      have eqRip : ctx.RIP = BitVec.add pc 2 := rip.trans ret
      rw [← eqRip] at noSys
      rintro (hS | ⟨lo, hi⟩ | ⟨lo, hi, _⟩)
      · rw [hS] at noSys; simp at noSys
      · simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at noSys
        rcases noSys.2 with h1 | h2 <;> omega
      · simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not] at noSys
        rcases noSys.2 with h1 | h2 <;> omega
  cases lookup : u.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at foundU
  | some task =>
    cases ph : task.phase with
    | user =>
      by_cases cur : u.external.current = some pid1
      · have selU : Control.selected u := ⟨cur, by simp [lookup, ph, Task.Phase.isUser]⟩
        have live := Control.activeContext selU.1 selU.2
        have eqCtx : ctx = Machine.ThreadContext.capture u :=
          (Option.some.inj (live.symm.trans foundU)).symm
        obtain ⟨src, held, rip, _⟩ := frame.live selU
        exact checkSource held ((congrArg Machine.ThreadContext.RIP eqCtx).trans rip)
      · simp [Control.scrubContext, lookup, ph, cur, guard, bind, Option.bind] at foundU
    | parked saved =>
      have eqSaved : saved = ctx := by simpa [Control.scrubContext, lookup, ph] using foundU
      obtain ⟨prev, was, kept | ⟨sel, parked⟩⟩ := frame.task task lookup
      · rw [ph] at kept
        rcases kept with same | ⟨entry, v, carries, rfl⟩
        · exact checkSource (.inr (.inl ⟨prev, was, same⟩)) (congrArg Machine.ThreadContext.RIP eqSaved.symm)
        · exact checkSource (.inr (.inr ⟨prev, entry, v, was, carries, rfl⟩))
            (congrArg Machine.ThreadContext.RIP eqSaved.symm)
      · have eqCap : ctx = Machine.ThreadContext.capture s :=
          eqSaved.symm.trans (Task.Phase.parked.inj (ph.symm.trans parked))
        exact checkSource (.inl ⟨sel, rfl⟩) (congrArg Machine.ThreadContext.RIP eqCap)
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, ph] at foundU

private theorem arrival_40000a_only_400003
    {h s w i u es} (coverage : GateTransferAt h ⟨s, .run i, u, es⟩) (inv : Invariant installed h s w) (sel : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) (_ne : s.RIP ≠ 0x40000a)
    (nePrev : s.RIP ≠ 0x400003) (arrived : parentAt u 0x40000a) : False := by
  have props := start_call_arrival_props
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at props
  obtain ⟨⟨⟨⟨hPrev, hRep⟩, hInd⟩, hSav⟩, hBr⟩ := props
  by_cases live : Control.LiveCrypto h s
  · rcases live_gate_arrival live step arrived (by decide) (by decide) with
      ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
    · simp [parentInstruction, sel.1, sel.2] at quiet
    · have noC := List.all_eq_true.mp no_crypto_ret_watched _ call.call
      simp at noC
  · have arr := coverage live
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) (by decide) (by decide) arrived
    cases arr with
    | idle quiet _ => simp [parentInstruction, sel.1, sel.2] at quiet
    | next src ran _ adj _ =>
      have hsrc : s.RIP = src := by
        simpa [parentInstruction, sel.1, sel.2] using ran
      have eqPrev : src.toNat = 0x400003 := Option.some.inj (adj.symm.trans hPrev)
      exact nePrev (BitVec.toNat_inj.mp (hsrc ▸ eqPrev))
    | direct lo hi enc =>
      have mk := relative_branch_marked lo hi enc (by decide) (by decide)
      exact (decide_eq_false_iff_not.mp hBr) mk
    | repeated mem => exact (decide_eq_false_iff_not.mp hRep) mem
    | indirect mem => exact (decide_eq_false_iff_not.mp hInd) mem
    | continuation sav =>
      change savedContinuation 0x40000a = true at sav
      rw [hSav] at sav; cases sav

private theorem indirect_not_start_or_prol
    {h s w i u es} (coverage : GateTransferAt h ⟨s, .run i, u, es⟩) (inv : Invariant installed h s w) (sel : Control.selected s)
    (hInd : s.RIP ∈ [0x400bd7, 0x400c02, 0x400d21])
    (step : Engine.step P s (.run i) = .next u es) (selU : Control.selected u) :
    u.RIP ≠ 0x40000a ∧ ¬ (0x400980 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x40098a) := by
  have srcMem : s.RIP.toNat ∈ [0x400bd7, 0x400c02, 0x400d21] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hInd ⊢
    rcases hInd with h | h | h <;> rw [h] <;> decide
  have notLive : ¬ Control.LiveCrypto h s := fun lc =>
    lc.outside_gate sel (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hInd
      rcases hInd with h | h | h <;> rw [h] <;> decide)
      (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hInd
      rcases hInd with h | h | h <;> rw [h] <;> decide)
  have row := List.all_eq_true.mp indirect_cannot_hit_start_or_prol s.RIP.toNat srcMem
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at row
  have checkDst {dst : BitVec 64} (hdst : dst.toNat ∈ 0x40000a :: (List.range 11).map (0x400980 + ·))
      (lo : 0x400000 < dst.toNat) (hi : dst.toNat < 0x407000) (eq : u.RIP = dst) : False := by
    have drow := List.all_eq_true.mp row.2 dst.toNat hdst
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at drow
    obtain ⟨⟨⟨hPrev, hRep⟩, hIndT⟩, hSav⟩ := drow
    have arr := coverage notLive
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) lo hi
      ⟨_, Control.activeContext selU.1 selU.2, eq⟩
    cases arr with
    | idle quiet _ => simp [parentInstruction, sel.1, sel.2] at quiet
    | next src ran _ adj _ =>
      have hsrc : s.RIP = src := by simpa [parentInstruction, sel.1, sel.2] using ran
      exact hPrev (adj.trans (congrArg some (congrArg BitVec.toNat hsrc.symm)))
    | direct _ _ enc => rw [row.1] at enc; cases enc
    | repeated mem => exact (Bool.eq_false_iff.mp hRep) (by simpa using mem)
    | indirect mem => exact (Bool.eq_false_iff.mp hIndT) (by simpa using mem)
    | continuation sav => rw [hSav] at sav; cases sav
  refine ⟨fun eq => checkDst List.mem_cons_self (by decide) (by decide) eq, fun ⟨lo, hi⟩ => ?_⟩
  apply checkDst (dst := u.RIP) _ (by omega) (by omega) rfl
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u.RIP.toNat - 0x400980,
    List.mem_range.mpr (by omega), by omega⟩)

/-! ### The joint forward invariant `MainStackInv` -/

def MainStackInv (h : List Edge) (s : KernelState) : Prop :=
  (∀ ctx, Control.scrubContext s = some ctx →
    (ctx.RIP = 0x40000a → ctx.get .rsp = 0x44c000) ∧
    (ctx.RIP = 0x400980 → ctx.get .rsp = 0x44bff8) ∧
    (ctx.RIP = 0x400981 → ctx.get .rsp = 0x44bff0) ∧
    (ctx.RIP = 0x400983 → ctx.get .rsp = 0x44bfe8) ∧
    (ctx.RIP = 0x400985 → ctx.get .rsp = 0x44bfe0) ∧
    (ctx.RIP = 0x400987 → ctx.get .rsp = 0x44bfd8) ∧
    (ctx.RIP = 0x400989 → ctx.get .rsp = 0x44bfd0) ∧
    (ctx.RIP = 0x40098a → ctx.get .rsp = 0x44bfc8) ∧
    (MainRows.InMainBody ctx.RIP.toNat → ctx.get .rsp = 0x44bfa0)) ∧
  (∀ f ∈ callStack h, MainRows.InMainBody f.continuation.toNat → f.slot = 0x44bf98)

private theorem mainStackInv_vacuous {s : KernelState}
    (hNone : ∀ ctx, Control.scrubContext s = some ctx → ¬ WatchedPC ctx.RIP) :
    ∀ ctx, Control.scrubContext s = some ctx →
      (ctx.RIP = 0x40000a → ctx.get .rsp = 0x44c000) ∧
      (ctx.RIP = 0x400980 → ctx.get .rsp = 0x44bff8) ∧
      (ctx.RIP = 0x400981 → ctx.get .rsp = 0x44bff0) ∧
      (ctx.RIP = 0x400983 → ctx.get .rsp = 0x44bfe8) ∧
      (ctx.RIP = 0x400985 → ctx.get .rsp = 0x44bfe0) ∧
      (ctx.RIP = 0x400987 → ctx.get .rsp = 0x44bfd8) ∧
      (ctx.RIP = 0x400989 → ctx.get .rsp = 0x44bfd0) ∧
      (ctx.RIP = 0x40098a → ctx.get .rsp = 0x44bfc8) ∧
      (MainRows.InMainBody ctx.RIP.toNat → ctx.get .rsp = 0x44bfa0) := by
  intro ctx found
  have nw := hNone ctx found
  refine ⟨fun h => (nw (.inl h)).elim,
    fun h => (nw (.inr (.inl ⟨by rw [h]; decide, by rw [h]; decide⟩))).elim,
    fun h => (nw (.inr (.inl ⟨by rw [h]; decide, by rw [h]; decide⟩))).elim,
    fun h => (nw (.inr (.inl ⟨by rw [h]; decide, by rw [h]; decide⟩))).elim,
    fun h => (nw (.inr (.inl ⟨by rw [h]; decide, by rw [h]; decide⟩))).elim,
    fun h => (nw (.inr (.inl ⟨by rw [h]; decide, by rw [h]; decide⟩))).elim,
    fun h => (nw (.inr (.inl ⟨by rw [h]; decide, by rw [h]; decide⟩))).elim,
    fun h => (nw (.inr (.inl ⟨by rw [h]; decide, by rw [h]; decide⟩))).elim,
    fun h => (nw (.inr (.inr h))).elim⟩

private theorem mainStackInv_of_selected_body {u : KernelState} (sel : Control.selected u)
    (hsp : u.regValue .rsp = 0x44bfa0) (hNotStart : u.RIP ≠ 0x40000a)
    (hNotProl : ¬ (0x400980 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x40098a)) :
    ∀ ctx, Control.scrubContext u = some ctx →
      (ctx.RIP = 0x40000a → ctx.get .rsp = 0x44c000) ∧
      (ctx.RIP = 0x400980 → ctx.get .rsp = 0x44bff8) ∧
      (ctx.RIP = 0x400981 → ctx.get .rsp = 0x44bff0) ∧
      (ctx.RIP = 0x400983 → ctx.get .rsp = 0x44bfe8) ∧
      (ctx.RIP = 0x400985 → ctx.get .rsp = 0x44bfe0) ∧
      (ctx.RIP = 0x400987 → ctx.get .rsp = 0x44bfd8) ∧
      (ctx.RIP = 0x400989 → ctx.get .rsp = 0x44bfd0) ∧
      (ctx.RIP = 0x40098a → ctx.get .rsp = 0x44bfc8) ∧
      (MainRows.InMainBody ctx.RIP.toNat → ctx.get .rsp = 0x44bfa0) := by
  intro ctx found
  cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans found)
  refine ⟨fun h => (hNotStart h).elim,
    fun h => (hNotProl ⟨by change u.RIP = _ at h; rw [h]; decide, by change u.RIP = _ at h; rw [h]; decide⟩).elim,
    fun h => (hNotProl ⟨by change u.RIP = _ at h; rw [h]; decide, by change u.RIP = _ at h; rw [h]; decide⟩).elim,
    fun h => (hNotProl ⟨by change u.RIP = _ at h; rw [h]; decide, by change u.RIP = _ at h; rw [h]; decide⟩).elim,
    fun h => (hNotProl ⟨by change u.RIP = _ at h; rw [h]; decide, by change u.RIP = _ at h; rw [h]; decide⟩).elim,
    fun h => (hNotProl ⟨by change u.RIP = _ at h; rw [h]; decide, by change u.RIP = _ at h; rw [h]; decide⟩).elim,
    fun h => (hNotProl ⟨by change u.RIP = _ at h; rw [h]; decide, by change u.RIP = _ at h; rw [h]; decide⟩).elim,
    fun h => (hNotProl ⟨by change u.RIP = _ at h; rw [h]; decide, by change u.RIP = _ at h; rw [h]; decide⟩).elim,
    fun _ => hsp⟩

private theorem mainStackInv_of_selected_exact {u : KernelState} {pc sp : BitVec 64}
    (sel : Control.selected u) (hpc : u.RIP = pc) (hsp : u.regValue .rsp = sp)
    (hCheck :
      (pc = 0x40000a → sp = 0x44c000) ∧
      (pc = 0x400980 → sp = 0x44bff8) ∧
      (pc = 0x400981 → sp = 0x44bff0) ∧
      (pc = 0x400983 → sp = 0x44bfe8) ∧
      (pc = 0x400985 → sp = 0x44bfe0) ∧
      (pc = 0x400987 → sp = 0x44bfd8) ∧
      (pc = 0x400989 → sp = 0x44bfd0) ∧
      (pc = 0x40098a → sp = 0x44bfc8) ∧
      (MainRows.InMainBody pc.toNat → sp = 0x44bfa0)) :
    ∀ ctx, Control.scrubContext u = some ctx →
      (ctx.RIP = 0x40000a → ctx.get .rsp = 0x44c000) ∧
      (ctx.RIP = 0x400980 → ctx.get .rsp = 0x44bff8) ∧
      (ctx.RIP = 0x400981 → ctx.get .rsp = 0x44bff0) ∧
      (ctx.RIP = 0x400983 → ctx.get .rsp = 0x44bfe8) ∧
      (ctx.RIP = 0x400985 → ctx.get .rsp = 0x44bfe0) ∧
      (ctx.RIP = 0x400987 → ctx.get .rsp = 0x44bfd8) ∧
      (ctx.RIP = 0x400989 → ctx.get .rsp = 0x44bfd0) ∧
      (ctx.RIP = 0x40098a → ctx.get .rsp = 0x44bfc8) ∧
      (MainRows.InMainBody ctx.RIP.toNat → ctx.get .rsp = 0x44bfa0) := by
  intro ctx found
  cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans found)
  have hrip : (Machine.ThreadContext.capture u).RIP = pc := hpc
  have hrsp : (Machine.ThreadContext.capture u).get .rsp = sp := hsp
  rw [hrip, hrsp]; exact hCheck

theorem mainStackInv_boot {b s} (loaded : sBoot installed gateElf b = some s) :
    MainStackInv [] s := by
  have entry := (boot_machine (img := Img.image) rfl loaded).entry
  obtain ⟨_, found, ph⟩ := (boot_pid1_process loaded).2
  refine ⟨mainStackInv_vacuous fun ctx hctx => ?_, fun f hf => by simp [callStack] at hf⟩
  cases cur : s.external.current with
  | none => simp [Control.scrubContext, found, ph, cur, guard, bind, Option.bind] at hctx
  | some tid =>
    by_cases hpid : tid = pid1
    · subst hpid
      have sel : Control.selected s := ⟨cur, by simp [found, ph, Task.Phase.isUser]⟩
      cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans hctx)
      rintro (hS | ⟨lo, _⟩ | ⟨lo, _, _⟩)
      · change s.RIP = 0x40000a at hS; rw [entry] at hS; cases hS
      · change 0x400980 ≤ s.RIP.toNat at lo; rw [entry] at lo; exact absurd lo (by decide)
      · change 0x40098e ≤ s.RIP.toNat at lo; rw [entry] at lo; exact absurd lo (by decide)
    · simp [Control.scrubContext, found, ph, cur, hpid, guard, bind, Option.bind] at hctx

set_option maxRecDepth 16384 in
/-- One edge of `MainStackInv`, from the premises at its source state and its own transfer. -/
theorem mainStackInv_step_at
    {h s w d u es}
    (coverage : GateTransferAt h ⟨s, d, u, es⟩)
    (onlyStart : Pid1OnlyStartAt h s)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : LiveFramesAt h s) (retAligned : Pid1RetAlignedAt h s)
    (visibleKept : Pid1VisibleKept)
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (ih : MainStackInv h s) :
    MainStackInv (h ++ [⟨s, d, u, es⟩]) u := by
  let e : Edge := ⟨s, d, u, es⟩
  have keepNonRun (hKeep : stackChange e = .keep)
      (hScrub : ∀ ctx, Control.scrubContext s = some ctx → Control.scrubContext u = some ctx)
      (hFromNone : Control.scrubContext s = none → ∀ ctx, Control.scrubContext u = some ctx → ¬ WatchedPC ctx.RIP) :
      MainStackInv (h ++ [e]) u := by
    refine ⟨?_, by rw [callStack_snoc, hKeep]; exact ih.2⟩
    cases hs : Control.scrubContext s with
    | some ctx0 =>
      have hu := hScrub ctx0 hs
      intro ctx found
      cases Option.some.inj (hu.symm.trans found)
      exact ih.1 ctx0 hs
    | none => exact mainStackInv_vacuous (hFromNone hs)
  cases d with
  | network id a =>
    exact keepNonRun (stackChange_of_nonrun fun _ h => by cases h)
      (fun ctx h => (scrubContext_network step).trans h)
      (fun hNone ctx h => by rw [scrubContext_network step, hNone] at h; cases h)
  | trigger file answers =>
    exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    exact (Pid1Phase.reapExternal inv mi step).elim
  | schedule tid =>
    exact keepNonRun (stackChange_of_nonrun fun _ h => by cases h)
      (fun _ h => schedule_keeps_scrub inv mi step h)
      (fun hNone _ h => ctxFrame_not_watched_from_none mi.pid1Ctx (Pid1Phase.schedule inv mi step) hNone h)
  | reply answers =>
    exact keepNonRun (stackChange_of_nonrun fun _ h => by cases h)
      (fun _ h => visibleKept inv mi (.inl ⟨answers, rfl⟩) step h)
      (fun hNone _ h => ctxFrame_not_watched_from_none mi.pid1Ctx (replyFrame inv mi step) hNone h)
  | resume tid answers =>
    exact keepNonRun (stackChange_of_nonrun fun _ h => by cases h)
      (fun _ h => visibleKept inv mi (.inr ⟨tid, answers, rfl⟩) step h)
      (fun hNone _ h => ctxFrame_not_watched_from_none mi.pid1Ctx (resumeFrame inv mi step) hNone h)
  | run i =>
    by_cases sel : Control.selected s
    · have m := inv.endpoint.refined.machine
      have hScrubS := Control.activeContext sel.1 sel.2
      have ihS := ih.1 _ hScrubS
      by_cases h400003 : s.RIP = 0x400003
      · obtain ⟨selU, ripU, spU, hKeep⟩ := MainRows.step_400003 m sel h400003 step
        refine ⟨mainStackInv_of_selected_exact selU ripU spU
          (by simp only [MainRows.InMainBody]; decide),
          by rw [callStack_snoc, hKeep]; exact ih.2⟩
      · by_cases h40000a : s.RIP = 0x40000a
        · have spS : s.regValue .rsp = 0x44c000 := ihS.1 h40000a
          obtain ⟨esNil, selU, ripU, spU, _, _, _, stkU⟩ :=
            direct_call_with_slot (dest := 0x400980) m sel
              (by rw [h40000a]; decide +kernel) (by rw [h40000a]; decide +kernel) step
          subst esNil
          have spU' : u.regValue .rsp = 0x44bff8 := by rw [spU, spS]; decide
          refine ⟨mainStackInv_of_selected_exact selU ripU spU'
            (by simp only [MainRows.InMainBody]; decide), ?_⟩
          intro f hf hBody
          rw [stkU] at hf
          rcases List.mem_cons.mp hf with rfl | mem
          · unfold CallFrame.continuation at hBody
            change MainRows.InMainBody (BitVec.add s.RIP 5).toNat at hBody
            rw [h40000a] at hBody
            exact absurd hBody.1 (by decide)
          · exact ih.2 f mem hBody
        · by_cases hProl : 0x400980 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x40098e
          · have rch := reached_of_gateAt m sel (by omega) (by omega)
            have hmem := List.all_eq_true.mp MainRows.prologue_reached_pcs (s.RIP.toNat - 0x400980)
              (List.mem_range.mpr (by omega))
            simp only [Nat.add_sub_of_le hProl.1, rch, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at hmem
            have hProlSp :
                (s.RIP = 0x400980 ∧ s.regValue .rsp = 0x44bff8) ∨
                (s.RIP = 0x400981 ∧ s.regValue .rsp = 0x44bff0) ∨
                (s.RIP = 0x400983 ∧ s.regValue .rsp = 0x44bfe8) ∨
                (s.RIP = 0x400985 ∧ s.regValue .rsp = 0x44bfe0) ∨
                (s.RIP = 0x400987 ∧ s.regValue .rsp = 0x44bfd8) ∨
                (s.RIP = 0x400989 ∧ s.regValue .rsp = 0x44bfd0) ∨
                (s.RIP = 0x40098a ∧ s.regValue .rsp = 0x44bfc8) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h | h | h | h | h | h
              · have pc : s.RIP = 0x400980 := BitVec.eq_of_toNat_eq h; exact .inl ⟨pc, ihS.2.1 pc⟩
              · have pc : s.RIP = 0x400981 := BitVec.eq_of_toNat_eq h; exact .inr (.inl ⟨pc, ihS.2.2.1 pc⟩)
              · have pc : s.RIP = 0x400983 := BitVec.eq_of_toNat_eq h; exact .inr (.inr (.inl ⟨pc, ihS.2.2.2.1 pc⟩))
              · have pc : s.RIP = 0x400985 := BitVec.eq_of_toNat_eq h; exact .inr (.inr (.inr (.inl ⟨pc, ihS.2.2.2.2.1 pc⟩)))
              · have pc : s.RIP = 0x400987 := BitVec.eq_of_toNat_eq h; exact .inr (.inr (.inr (.inr (.inl ⟨pc, ihS.2.2.2.2.2.1 pc⟩))))
              · have pc : s.RIP = 0x400989 := BitVec.eq_of_toNat_eq h; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨pc, ihS.2.2.2.2.2.2.1 pc⟩)))))
              · have pc : s.RIP = 0x40098a := BitVec.eq_of_toNat_eq h; exact .inr (.inr (.inr (.inr (.inr (.inr ⟨pc, ihS.2.2.2.2.2.2.2.1 pc⟩)))))
            obtain ⟨selU, hKeep, hNext⟩ := MainRows.step_prologue m sel step hProlSp
            refine ⟨?_, by rw [callStack_snoc, hKeep]; exact ih.2⟩
            rcases hNext with ⟨r, sp⟩ | ⟨r, sp⟩ | ⟨r, sp⟩ | ⟨r, sp⟩ | ⟨r, sp⟩ | ⟨r, sp⟩ | ⟨r, sp⟩ <;>
              exact mainStackInv_of_selected_exact selU r sp (by simp only [MainRows.InMainBody]; decide)
          · by_cases hBody : MainRows.InMainBody s.RIP.toNat
            · have spS : s.regValue .rsp = 0x44bfa0 := ihS.2.2.2.2.2.2.2.2 hBody
              have rch := reached_of_gateAt m sel (by have := hBody.1; omega) (by have := hBody.2.1; omega)
              have part := List.all_eq_true.mp MainRows.mainBody_partition (s.RIP.toNat - 0x40098e)
                (List.mem_range.mpr (by have := hBody.1; have := hBody.2.1; omega))
              have notEpBool : (decide (0x4009a6 ≤ s.RIP.toNat) && decide (s.RIP.toNat ≤ 0x4009b4)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                by_cases h1 : 0x4009a6 ≤ s.RIP.toNat
                · exact .inr fun h2 => hBody.2.2 ⟨h1, h2⟩
                · exact .inl h1
              simp only [Nat.add_sub_of_le hBody.1, rch, Bool.not_true, notEpBool, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at part
              rcases part with ((hStr | hInd) | hCall) | hJmp
              · have hMem : s.RIP ∈ MainRows.bodyStraightPCs := by
                  obtain ⟨x, hx, heq⟩ := List.mem_map.mp hStr
                  exact (BitVec.toNat_inj.mp heq) ▸ hx
                obtain ⟨selU, spU, hKeep, hNS, hNP⟩ := MainRows.step_body_straight m sel hMem step
                exact ⟨mainStackInv_of_selected_body selU (spU.trans spS) hNS hNP,
                  by rw [callStack_snoc, hKeep]; exact ih.2⟩
              · have hIndBV : s.RIP ∈ [0x400bd7, 0x400c02, 0x400d21] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hInd ⊢
                  rcases hInd with h | h | h
                  · exact .inl (BitVec.toNat_inj.mp h)
                  · exact .inr (.inl (BitVec.toNat_inj.mp h))
                  · exact .inr (.inr (BitVec.toNat_inj.mp h))
                obtain ⟨selU, spU, hKeep⟩ := MainRows.step_body_indirect m sel hIndBV step
                obtain ⟨hNS, hNP⟩ := indirect_not_start_or_prol coverage inv sel hIndBV step selU
                exact ⟨mainStackInv_of_selected_body selU (spU.trans spS) hNS hNP,
                  by rw [callStack_snoc, hKeep]; exact ih.2⟩
              · have safe := List.all_eq_true.mp MainRows.mainBody_calls_safe (s.RIP.toNat - 0x40098e)
                  (List.mem_range.mpr (by have := hBody.1; have := hBody.2.1; omega))
                simp only [Nat.add_sub_of_le hBody.1, rch, Bool.not_true, notEpBool, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, hCall, bne_self_eq_false] at safe
                cases hTgt : relativeBranchAt s.RIP.toNat with
                | none => rw [hTgt] at safe; simp at safe
                | some tgt =>
                  rw [hTgt] at safe
                  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at safe
                  obtain ⟨esNil, selU, ripU, _, _, _, _, stkU⟩ :=
                    direct_call_with_slot (dest := tgt) m sel hCall hTgt step
                  subst esNil
                  refine ⟨mainStackInv_vacuous fun ctx found => ?_, ?_⟩
                  · cases Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans found)
                    rintro (hS | ⟨lo, hi⟩ | ⟨lo, hi, _⟩)
                    · change u.RIP = 0x40000a at hS; rw [ripU] at hS; exact safe.2 (congrArg BitVec.toNat hS)
                    · change 0x400980 ≤ u.RIP.toNat at lo; change u.RIP.toNat ≤ 0x40098a at hi
                      rw [ripU] at lo hi; rcases safe.1 with h1 | h2 <;> omega
                    · change 0x40098e ≤ u.RIP.toNat at lo; change u.RIP.toNat < 0x4011a0 at hi
                      rw [ripU] at lo hi; rcases safe.1 with h1 | h2 <;> omega
                  · intro f hf hFBody
                    rw [stkU] at hf
                    rcases List.mem_cons.mp hf with rfl | mem
                    · change s.regValue .rsp - 8 = 0x44bf98; rw [spS]; decide
                    · exact ih.2 f mem hFBody
              · obtain ⟨jf, hjf⟩ := Option.isSome_iff_exists.mp hJmp
                have safe := List.all_eq_true.mp MainRows.mainBody_jumps_safe (s.RIP.toNat - 0x40098e)
                  (List.mem_range.mpr (by have := hBody.1; have := hBody.2.1; omega))
                simp only [Nat.add_sub_of_le hBody.1, rch, Bool.not_true, notEpBool, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, hjf, BitVec.ofNat_toNat,
                  Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
                  decide_eq_false_iff_not] at safe
                obtain ⟨⟨⟨⟨⟨hChk, hKp⟩, hT1⟩, hT2⟩, hF1⟩, hF2⟩ := safe
                obtain ⟨ext, gpr, dest⟩ := jf.step m sel (by have := hBody.1; omega) (by have := hBody.2.1; omega) hChk step
                have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
                have spU : u.regValue .rsp = 0x44bfa0 := by
                  have hreg : u.regValue .rsp = s.regValue .rsp := by simp [X86.State.regValue, gpr]
                  exact hreg.trans spS
                have hKeep : stackChange ⟨s, .run i, u, es⟩ = .keep := stackChange_of_keepPC hKp
                have hOut : u.RIP ≠ 0x40000a ∧ ¬ (0x400980 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x40098a) := by
                  rcases dest with hTaken | ⟨_, hFall⟩
                  · refine ⟨fun h => hT1 (congrArg BitVec.toNat (hTaken.symm.trans h)), fun ⟨lo, hi⟩ => ?_⟩
                    rw [hTaken] at lo hi; exact hT2.elim (fun h => h lo) (fun h => h hi)
                  · refine ⟨fun h => hF1 (congrArg BitVec.toNat (hFall.symm.trans h)), fun ⟨lo, hi⟩ => ?_⟩
                    rw [hFall] at lo hi; exact hF2.elim (fun h => h lo) (fun h => h hi)
                exact ⟨mainStackInv_of_selected_body selU spU hOut.1 hOut.2,
                  by rw [callStack_snoc, hKeep]; exact ih.2⟩
            · -- Outside `{0x400003, 0x40000a} ∪ prologue ∪ InMainBody` (includes epilogue `0x4009a6..0x4009b4`)
              by_cases hEpilNonRet : 0x4009a6 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4009b3
              · have rch := reached_of_gateAt m sel (by omega) (by omega)
                have hmem := List.all_eq_true.mp MainRows.epilogue_reached_pcs (s.RIP.toNat - 0x4009a6)
                  (List.mem_range.mpr (by omega))
                simp only [Nat.add_sub_of_le hEpilNonRet.1, rch, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  decide_eq_true_eq] at hmem
                have hInList : s.RIP ∈ [0x4009a6, 0x4009aa, 0x4009ab, 0x4009ad, 0x4009af, 0x4009b1, 0x4009b3] := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
                  rcases hmem with h | h | h | h | h | h | h | h
                  · exact .inl (BitVec.eq_of_toNat_eq h)
                  · exact .inr (.inl (BitVec.eq_of_toNat_eq h))
                  · exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))
                  · exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))
                  · exact .inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))))
                  · exact .inr (.inr (.inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h))))))
                  · exact .inr (.inr (.inr (.inr (.inr (.inr (BitVec.eq_of_toNat_eq h))))))
                  · omega
                obtain ⟨selU, hKeep, loU, hiU⟩ := MainRows.step_epilogue_nonret m sel hInList step
                refine ⟨mainStackInv_vacuous fun ctx found => ?_, by rw [callStack_snoc, hKeep]; exact ih.2⟩
                cases Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans found)
                rintro (hS | ⟨_, hi⟩ | ⟨_, _, notEp⟩)
                · change u.RIP = 0x40000a at hS; rw [hS] at loU; exact absurd loU (by decide)
                · change u.RIP.toNat ≤ 0x40098a at hi; omega
                · exact notEp ⟨loU, hiU⟩
              · -- Either `s.RIP = 0x4009b4` (`ret`) or completely outside `[0x400980, 0x4011a0)`!
                have hOutOrRet : (s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat) ∨ s.RIP = 0x4009b4 := by
                  by_cases hIn : 0x400980 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x4011a0
                  · right
                    exact Classical.byContradiction fun hne => by
                      by_cases hEp : 0x4009a6 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4009b4
                      · exact hEpilNonRet ⟨hEp.1, by
                          have : s.RIP.toNat ≠ 0x4009b4 := fun eq => hne (BitVec.toNat_inj.mp eq)
                          omega⟩
                      · exact hBody ⟨by omega, hIn.2, hEp⟩
                  · left; omega
                cases hSc : stackChange e with
                | retire =>
                  have notMainS : s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat := by
                    rcases hOutOrRet with out | hRet
                    · exact out
                    · exfalso
                      classical
                      unfold stackChange at hSc
                      dsimp only [e] at hSc
                      split at hSc <;> try contradiction
                      have hNe : ((s.RIP.toNat == 0x400083) = false) := by rw [hRet]; decide
                      simp [hNe] at hSc
                      split at hSc <;> try contradiction
                      split at hSc <;> contradiction
                  refine ⟨mainStackInv_vacuous fun ctx found => ?_, by rw [callStack_snoc, hSc]; simp [adjustStack]⟩
                  rintro (hS | ⟨lo, hi⟩ | ⟨lo, hi, _⟩)
                  · exact arrival_40000a_only_400003 coverage inv sel step h40000a h400003 ⟨ctx, found, hS⟩
                  · have hAt := onlyStart inv mi sel step notMainS (by rw [hSc]; intro h; cases h)
                      ⟨ctx, found, lo, by omega⟩
                    exact h40000a hAt
                  · have hAt := onlyStart inv mi sel step notMainS (by rw [hSc]; intro h; cases h)
                      ⟨ctx, found, by omega, hi⟩
                    exact h40000a hAt
                | keep =>
                  have notMainS : s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat := by
                    rcases hOutOrRet with out | hRet
                    · exact out
                    · exfalso
                      have hPop := (gate_ret_execution m sel (by rw [hRet]; decide) (by rw [hRet]; decide)
                        (by rw [hRet]; decide +kernel) step).2.1
                      rw [hPop] at hSc; cases hSc
                  refine ⟨mainStackInv_vacuous fun ctx found => ?_, by rw [callStack_snoc, hSc]; exact ih.2⟩
                  rintro (hS | ⟨lo, hi⟩ | ⟨lo, hi, _⟩)
                  · exact arrival_40000a_only_400003 coverage inv sel step h40000a h400003 ⟨ctx, found, hS⟩
                  · exact h40000a (onlyStart inv mi sel step notMainS (by rw [hSc]; intro h; cases h) ⟨ctx, found, lo, by omega⟩)
                  · exact h40000a (onlyStart inv mi sel step notMainS (by rw [hSc]; intro h; cases h) ⟨ctx, found, by omega, hi⟩)
                | push f =>
                  have hOrigin : f ∈ callStack [e] := by change f ∈ adjustStack [] (stackChange e); rw [hSc]; exact List.mem_cons_self
                  obtain ⟨memE, _, _, _, _, len⟩ := callStack_origin hOrigin
                  have eqE : f.edge = e := List.mem_singleton.mp memE
                  rw [eqE] at len
                  obtain ⟨row, listed, ip, rlen⟩ := gateCallSite_of_length len
                  have notMainS : s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat := by
                    rcases hOutOrRet with out | hRet
                    · exact out
                    · have hNoCall := List.all_eq_true.mp no_call_in_prol_or_epil row listed
                      rw [← ip, hRet] at hNoCall; simp at hNoCall
                  refine ⟨mainStackInv_vacuous fun ctx found => ?_, ?_⟩
                  · rintro (hS | ⟨lo, hi⟩ | ⟨lo, hi, _⟩)
                    · exact arrival_40000a_only_400003 coverage inv sel step h40000a h400003 ⟨ctx, found, hS⟩
                    · exact h40000a (onlyStart inv mi sel step notMainS (by rw [hSc]; intro h; cases h) ⟨ctx, found, lo, by omega⟩)
                    · exact h40000a (onlyStart inv mi sel step notMainS (by rw [hSc]; intro h; cases h) ⟨ctx, found, by omega, hi⟩)
                  · intro g hg hGBody
                    rw [callStack_snoc, hSc] at hg
                    rcases List.mem_cons.mp hg with hgf | mem
                    · rw [hgf] at hGBody
                      have hOutCont := List.all_eq_true.mp call_outside_main_cont row listed
                      have hNotInBool : (decide (0x400980 ≤ row.pc.toNat) && decide (row.pc.toNat < 0x4011a0)) = false := by
                        rw [← ip]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                        rcases notMainS with h1 | h2
                        · exact .inl (Nat.not_le.mpr h1)
                        · exact .inr (Nat.not_lt.mpr h2)
                      rw [hNotInBool] at hOutCont
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hOutCont
                      have contEq : f.continuation = BitVec.add row.pc (BitVec.ofNat 64 row.form.length) := by
                        unfold CallFrame.continuation; rw [eqE, ip, rlen]
                      rw [contEq] at hGBody
                      have := hGBody.1; have := hGBody.2.1; rcases hOutCont with h1 | h2 <;> omega
                    · exact ih.2 g mem hGBody
                | pop =>
                  refine ⟨?_, ?_⟩
                  · intro ctx found
                    by_cases hW : WatchedPC ctx.RIP
                    · by_cases live : Control.LiveCrypto h s
                      · exfalso
                        have hBnd : 0x400000 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat < 0x407000 := by
                          rcases hW with hS | ⟨lo, hi⟩ | ⟨lo, hi, _⟩
                          · rw [hS]; decide
                          · omega
                          · omega
                        rcases live_gate_arrival live step ⟨ctx, found, rfl⟩ hBnd.1 hBnd.2 with
                          ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
                        · simp [parentInstruction, sel.1, sel.2] at quiet
                        · have noC := List.all_eq_true.mp no_crypto_ret_watched _ call.call
                          simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
                            decide_eq_false_iff_not] at noC
                          rcases hW with hS | ⟨lo, hi⟩ | ⟨lo, hi, _⟩
                          · exact noC.1 (congrArg BitVec.toNat hS)
                          · rcases noC.2 with h1 | h2 <;> omega
                          · rcases noC.2 with h1 | h2 <;> omega
                      · have gate : Control.GateInstruction s := (m.control sel).resolve_right live
                        obtain ⟨loc, located, _⟩ := gate.location
                        have rch : ReleasePC.reached s.RIP.toNat = true := by
                          cases ok : ReleasePC.reached s.RIP.toNat with
                          | true => rfl
                          | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at located
                        have opC3 : Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 :=
                          Classical.byContradiction fun hNotC3 => by
                            have hNe83 : s.RIP.toNat ≠ 0x400083 := fun h83 => by
                              have hsc := hSc
                              classical
                              unfold stackChange at hsc
                              dsimp only [e] at hsc
                              split at hsc
                              · simp [h83] at hsc
                              · cases hsc
                            have hNoCall : (gateCallLength s.RIP.toNat).isNone = true := by
                              cases hcl : gateCallLength s.RIP.toNat with
                              | none => rfl
                              | some n =>
                                exfalso
                                have hsc := hSc
                                classical
                                unfold stackChange at hsc
                                dsimp only [e] at hsc
                                split at hsc
                                · split at hsc
                                  · cases hsc
                                  · simp [hcl] at hsc
                                · cases hsc
                            have hKeepPC : gateKeepsFrames s.RIP.toNat = true := by
                              unfold gateKeepsFrames
                              simp only [rch, Bool.true_and, Bool.and_eq_true, bne_iff_ne, hNoCall]
                              refine ⟨⟨hNe83, trivial⟩, ?_⟩
                              change Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000) + 0) ≠ 0xc3
                              rw [Nat.add_zero]
                              exact hNotC3
                            have hEqKeep : stackChange e = .keep := stackChange_of_keepPC hKeepPC
                            rw [hEqKeep] at hSc; cases hSc
                        have bnds := reached_bounds rch
                        obtain ⟨f, tail, head, top⟩ := retAligned inv sel bnds.1 bnds.2 opC3
                        have saved : SlotSaved s f := liveFrames inv f (head ▸ List.mem_cons_self)
                        obtain ⟨ripU, spU, ext⟩ := gate_ret_step m sel bnds.1 bnds.2 opC3 step
                        have selU : Control.selected u := by simpa only [Control.selected, ext] using sel
                        cases Option.some.inj ((Control.activeContext selU.1 selU.2).symm.trans found)
                        have eqRip : u.RIP = f.continuation := ripU.trans (saved.stackTop_eq sel top)
                        have fMem : f ∈ callStack h := head ▸ List.mem_cons_self
                        obtain ⟨_, _, _, _, _, flen⟩ := callStack_origin fMem
                        obtain ⟨row, listed, ip, rlen⟩ := gateCallSite_of_length flen
                        have hNoSP := List.all_eq_true.mp no_call_cont_start_or_prol row listed
                        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff,
                          decide_eq_false_iff_not] at hNoSP
                        have contEq : f.continuation = BitVec.add row.pc (BitVec.ofNat 64 row.form.length) := by
                          unfold CallFrame.continuation; rw [ip, rlen]
                        have hNS : u.RIP ≠ 0x40000a := fun h => hNoSP.1 (by rw [← contEq, ← eqRip, h]; rfl)
                        have hNP : ¬ (0x400980 ≤ u.RIP.toNat ∧ u.RIP.toNat ≤ 0x40098a) := fun ⟨lo, hi⟩ => by
                          rw [eqRip, contEq] at lo hi; exact hNoSP.2.elim (fun h => h lo) (fun h => h hi)
                        have hBodyU : MainRows.InMainBody u.RIP.toNat := by
                          rcases hW with hS | hP | hB
                          · exact (hNS hS).elim
                          · exact (hNP hP).elim
                          · exact hB
                        have slotEq : f.slot = 0x44bf98 := ih.2 f fMem (eqRip ▸ hBodyU)
                        have spVal : u.regValue .rsp = 0x44bfa0 := by
                          change stackPtr u = 0x44bfa0; rw [spU, top, slotEq]; decide
                        exact mainStackInv_of_selected_body selU spVal hNS hNP _ (Control.activeContext selU.1 selU.2)
                    · exact mainStackInv_vacuous (fun c hc => by
                        cases Option.some.inj (found.symm.trans hc); exact hW) ctx found
                  · intro g hg hGBody
                    rw [callStack_snoc, hSc] at hg
                    exact ih.2 g (List.mem_of_mem_tail hg) hGBody
    · -- Non-PID-1 `.run i`
      have hKeep : stackChange e = .keep := by
        classical
        simp [stackChange, e, sel]
      refine keepNonRun hKeep ?_ (fun hNone _ h =>
        ctxFrame_not_watched_from_none mi.pid1Ctx (Pid1Phase.run_other inv mi sel step) hNone h)
      intro ctx hScrub
      have hParked : (∃ t, s.external.task? pid1 = some t ∧ t.phase = .parked ctx) ∧
          s.external.current ≠ some pid1 := by
        cases hf : s.external.task? pid1 with
        | none => simp [Control.scrubContext, hf] at hScrub
        | some t =>
          cases hph : t.phase with
          | parked c =>
            have hc : c = ctx := by simpa [Control.scrubContext, hf, hph] using hScrub
            refine ⟨⟨t, rfl, by rw [hph, hc]⟩, ?_⟩
            intro hcur
            have hstep := step
            simp [Engine.step, hcur, KernelData.userExecution?, KernelData.taskAt?,
              KernelData.TaskAt.task, hf, hph, Task.Phase.isUser] at hstep
          | user =>
            by_cases hcur : s.external.current = some pid1
            · exact (sel ⟨hcur, by simp [hf, hph, Task.Phase.isUser]⟩).elim
            · simp [Control.scrubContext, hf, hph, hcur, guard, bind, Option.bind] at hScrub
          | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
            simp [Control.scrubContext, hf, hph] at hScrub
      obtain ⟨⟨t', ft', pht'⟩, _⟩ := run_other_keeps_parked inv mi hParked.1 hParked.2 step
      simp [Control.scrubContext, ft', pht']

/-- `MainStackInv` holds at every reached invariant state. -/
theorem mainStackInv_of_inv
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) : MainStackInv h s := by
  have go : ∀ (n : Nat) {h s w}, h.length = n → Invariant installed h s w → MainStackInv h s := by
    intro n
    induction n with
    | zero =>
      intro h s w hlen inv'
      have empty : h = [] := List.eq_nil_of_length_eq_zero hlen
      cases inv'.reached with
      | boot _ loaded => exact mainStackInv_boot loaded
      | snoc => simp at empty
    | succ n ih =>
      intro h s w hlen inv'
      cases inv'.reached with
      | boot => simp at hlen
      | @snoc pre s0 d _ es _ step =>
        obtain ⟨prior, snap⟩ := inv'.prefix pre.length ⟨s0, d, s, es⟩ (by simp)
        have invPrev : Invariant installed pre s0 prior := by simpa using snap
        exact mainStackInv_step_at (coverage invPrev step) onlyStart replyFrame resumeFrame
          liveFrames retAligned visibleKept invPrev (machine invPrev) step (ih (by simpa using hlen) invPrev)
  exact go h.length rfl inv

/-- At any selected PC in `gate_main`'s body (including `0x400b5d`, `0x400da8`, `0x400fb8`),
PID 1's stack pointer is `0x44bfa0`. -/
theorem gateMain_body_rsp
    (coverage : GateTransferCoverage)
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (hBody : MainRows.InMainBody s.RIP.toNat) :
    s.regValue .rsp = 0x44bfa0 :=
  ((mainStackInv_of_inv coverage onlyStart replyFrame resumeFrame liveFrames retAligned
    visibleKept machine inv).1 _ (Control.activeContext sel.1 sel.2)).2.2.2.2.2.2.2.2 hBody

end ProvableZdr.Gate.Proof.Receive
