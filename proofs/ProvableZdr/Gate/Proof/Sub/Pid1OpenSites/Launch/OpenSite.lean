import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenSiteWalk

/-! # No non-truncating `open` at the cleanup site (C1)

At the SYSCALLs `0x400386`, `0x4003a6` and `0x4003c6` of the three non-truncating `open`
wrappers, the site is not `.cleanup`: each wrapper runs only under the frame of its one CALL, which
lies in the boot region (`.boot`) or the LOAD arm (`.load`), and no site marker other than
`gate_stop` (`0x400083`) can be reached under those frames.

`OInv` is the forward invariant (method of `ReqArm.RInv`, O1):
* `boot`, `bootFrame`: in `bootPCs` the site is `.boot`; while a CALL of `bootMain` is live it stays
  `.boot`, or `.cleanup` with PID 1 at `0x400083`;
* `arm`, `armRdx`, `frame`: in the LOAD arm the site is `.load` and `rdx = 4` at `0x400fcb`,
  `0x400fce`; while the CALL `0x400fce` or `0x400fdc` is live it stays `.load` (or `gate_stop`);
* `record`, `phase`, `callee`: `record_phase` called from `0x400fce` carries `rdx = 4`; `gate_phase`
  called from there is on its kind-4 dispatch (`PTag4`) or in row 3's ranges (`inH4`), and frames
  above it start at CALLs in those ranges. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.Pid1OpenSites.Launch.OpenSite

open Sub.Kept Receive
open Sub.Pid1Stack (callPC)
open LinuxUser.Machine (ThreadContext)
open ReqArm (enterSite_none_here enterSite_stop site_keep next_mem
  here_nonOwn retire_of_stop rec_call rec_next rec_rdx pc_eq' capture_get capture_rip
  siteAt_snoc siteAt_of_enter enterSite_selected)

/-- The site `x` holds, or the cleanup site with PID 1 at `gate_stop`. -/
def Stay (x : Site) (h : List Edge) (s : KernelState) : Prop :=
  siteAt h s = x ∨ (siteAt h s = .cleanup ∧ ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400083)

/-- The CALLs whose frames keep the site. -/
def Watched (p : Nat) : Prop := p ∈ bootMain ∨ p = 0x400fce ∨ p = 0x400fdc

def PhaseC (h : List Edge) (s : KernelState) : Prop :=
  ∀ g f b, callStack h = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400fce →
    ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag4 ctx ∨ inH4 ctx.RIP.toNat = true

def CalleeC (h : List Edge) : Prop :=
  ∀ pre k g f b, callStack h = pre ++ [k, g, f, b] → callPC g = 0x400020 → callPC f = 0x400fce →
    inH4 (callPC k) = true

/-- The forward invariant behind `OpenSiteNotCleanup`. -/
structure OInv (h : List Edge) (s : KernelState) : Prop where
  boot : ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ bootPCs → siteAt h s = .boot
  bootFrame : ∀ f ∈ callStack h, callPC f ∈ bootMain → Stay .boot h s
  arm : ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ larmPCs → siteAt h s = .load
  armRdx : ∀ ctx, Here s ctx → (ctx.RIP.toNat = 0x400fcb ∨ ctx.RIP.toNat = 0x400fce) →
    ctx.get .rdx = 4
  frame : ∀ f ∈ callStack h, (callPC f = 0x400fce ∨ callPC f = 0x400fdc) → Stay .load h s
  record : ∀ f b, callStack h = [f, b] → callPC f = 0x400fce →
    ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ ReqArm.recPCs → ctx.get .rdx = 4
  phase : PhaseC h s
  callee : CalleeC h

/-! ## Sites -/

theorem enterSite_load {s : KernelState} (sel : Control.selected s) (pc : s.RIP.toNat = 0x400fb8) :
    enterSite s = some .load := by
  simp [enterSite, sel.1, sel.2, pc, ReleasePC.failHeaders]

theorem fce_larm : (0x400fce : Nat) ∈ larmPCs := by decide
theorem fcb_larm : (0x400fcb : Nat) ∈ larmPCs := by decide

theorem rdx_larm {pc : Nat} (h : pc = 0x400fcb ∨ pc = 0x400fce) : pc ∈ larmPCs := by
  rcases h with rfl | rfl
  · exact fcb_larm
  · exact fce_larm

theorem watched_consts {p : Nat} (ok : Watched p) : p ≠ 0x40000a ∧ p ≠ 0x400020 ∧ p ≠ 0x403af3 := by
  rcases ok with m | rfl | rfl
  · exact ⟨(main_ok m).1, (main_ok m).2.1, (main_ok m).2.2.1⟩
  all_goals exact ⟨by decide, by decide, by decide⟩

theorem watched_rec {p : Nat} (ok : Watched p) (t : Sub.Kept.callTarget p = some 0x400014) :
    p = 0x400fce := by
  rcases ok with m | e | e
  · exact absurd t (main_ok m).2.2.2
  · exact e
  · rw [e, call_targets.1] at t
    cases t

/-- Under a watched frame, the only site marker PID 1 reaches is `gate_stop`. -/
theorem marker_stop {h : List Edge} {U : KernelState} {x : Site} (top : FnTop h U)
    (phase : PhaseC h U) (callee : CalleeC h) (mark : enterSite U = some x) {f : CallFrame}
    (member : f ∈ callStack h) (ok : Watched (callPC f)) : U.RIP.toNat = 0x400083 := by
  obtain ⟨sel, mm⟩ := enterSite_selected mark
  have okM := List.all_eq_true.mp ReqArm.marker_fns _ mm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at okM
  obtain ⟨reached, fns⟩ := okM
  have at_ := top.selected sel reached
  have consts := watched_consts ok
  rcases fns with fns | stop
  · have fns' : fnOf U.RIP.toNat = 0x400980 ∨ fnOf U.RIP.toNat = 0x4011a0 ∨
        fnOf U.RIP.toNat = 0x406580 := by simpa using fns
    exfalso
    rcases fns' with e | e | e
    · rw [e] at at_
      obtain ⟨a, cs, pca⟩ := ReqArm.stack_main at_ top.linked
      rw [cs, List.mem_singleton] at member
      subst member
      exact consts.1 pca
    · rw [e] at at_
      obtain ⟨g, a, b, cs, pg, ta, pb⟩ := stack_phase' at_ top.linked
      rw [cs] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact consts.2.1 pg
      · have pf := watched_rec ok ta
        rcases phase g f b cs pg pf _ (here_capture sel) reached with tag | inH
        · exact not_marker_of_region (region_of_pro tag.mem) mm
        · exact not_marker_of_h4 inH mm
      · exact consts.1 pb
    · rw [e] at at_
      obtain ⟨k, g, a, b, cs, pk, pg, ta, pb⟩ := stack_seal' at_ top.linked
      rw [cs] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact consts.2.2 pk
      · exact consts.2.1 pg
      · have pf := watched_rec ok ta
        have inH := callee [] k g f b (by simpa using cs) pg pf
        rw [pk] at inH
        exact absurd inH (by decide)
      · exact consts.1 pb
  · exact stop

/-- After a step from a source at site `x`, with a watched frame live. -/
theorem frame_stay {h' : List Edge} {u : KernelState} {site x : Site} (top : FnTop h' u)
    (phase : PhaseC h' u) (callee : CalleeC h') {f : CallFrame} (member : f ∈ callStack h')
    (ok : Watched (callPC f)) (fold : siteAt h' u = (enterSite u).getD site) (was : site = x) :
    Stay x h' u := by
  cases mark : enterSite u with
  | none => left; rw [fold, mark]; exact was
  | some y =>
    have stop := marker_stop top phase callee mark member ok
    have sel := (enterSite_selected mark).1
    right
    refine ⟨?_, fun ctx here => by rw [here_selected sel here]; exact stop⟩
    rw [fold, enterSite_stop sel stop]
    rfl

/-- The same, from a source that may itself be at `gate_stop` under the cleanup site. -/
theorem stay_step {h' : List Edge} {u : KernelState} {site x : Site} (top : FnTop h' u)
    (phase : PhaseC h' u) (callee : CalleeC h') {f : CallFrame} (member : f ∈ callStack h')
    (ok : Watched (callPC f)) (fold : siteAt h' u = (enterSite u).getD site)
    (old : site = x ∨ (site = .cleanup ∧ ∀ ctx, Here u ctx → ctx.RIP.toNat = 0x400083)) :
    Stay x h' u := by
  rcases old with was | ⟨cleanup, allU⟩
  · exact frame_stay top phase callee member ok fold was
  · right
    refine ⟨?_, allU⟩
    rw [fold]
    cases mark : enterSite u with
    | none => exact cleanup
    | some y =>
      have sel := (enterSite_selected mark).1
      rw [enterSite_stop sel (allU _ (here_capture sel))] at mark
      cases mark
      rfl

theorem stay_src {x : Site} {h : List Edge} {s : KernelState} (st : Stay x h s)
    (sel : Control.selected s) (not83 : s.RIP.toNat ≠ 0x400083) : siteAt h s = x := by
  rcases st with e | ⟨_, a⟩
  · exact e
  · exact absurd (a _ (here_capture sel)) not83

/-! ## Census helpers -/

theorem sys_row_of {pc c : Nat} (mem : (pc, Flow.syscall c) ∈ successors) :
    pc ∉ regionPCs ∧ c ∉ regionPCs ∧ inH4 pc = false ∧ pc ≠ 0x400083 := by
  have ok := List.all_eq_true.mp sys_rows _ mem
  simp only [sysRowOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at ok
  exact ⟨not_mem_of_contains ok.1.1.1.1.1, not_mem_of_contains ok.1.1.1.1.2, ok.1.1.1.2, ok.1.2⟩

theorem sys_cov_of {pc nr : Nat} (mem : (pc, nr) ∈ Coverage.syscallRows) :
    pc ∉ regionPCs ∧ pc + 2 ∉ regionPCs ∧ inH4 pc = false ∧ pc ≠ 0x400083 := by
  have ok := List.all_eq_true.mp sys_coverage _ mem
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at ok
  exact ⟨not_mem_of_contains ok.1.1.1, not_mem_of_contains ok.1.1.2, ok.1.2, ok.2⟩

theorem boot_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts)
    (qb : q ∈ bootPCs) : p ∈ bootPCs := by
  have ok := List.all_eq_true.mp boot_entry _ mem
  unfold bootEntryOk at ok
  have r := List.all_eq_true.mp ok q qm
  rw [Bool.or_eq_true] at r
  rcases r with r | r
  · simp at r
    exact absurd qb r
  · exact List.contains_iff_mem.mp r

theorem boot_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) :
    (t ∈ bootPCs → p ∈ bootPCs) ∧ (c ∈ bootPCs → p ∈ bootMain) := by
  have ok := List.all_eq_true.mp boot_entry _ mem
  unfold bootEntryOk at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨o1, o2⟩ := ok
  refine ⟨fun tb => ?_, fun cb => ?_⟩
  · rcases o1 with x | x
    · rw [List.contains_iff_mem.mpr tb] at x; cases x
    · exact List.contains_iff_mem.mp x
  · rcases o2 with x | x
    · rw [List.contains_iff_mem.mpr cb] at x; cases x
    · exact List.contains_iff_mem.mp x

theorem larm_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts) :
    (q ∈ larmPCs → p = 0x400fb8 ∨ p ∈ larmPCs) ∧ (q = 0x400fcb → p = 0x400fc6) ∧
      (q = 0x400fce → p = 0x400fcb) := by
  have ok := List.all_eq_true.mp larm_entry _ mem
  unfold larmEntryOk at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨h1, _⟩, _⟩, h3⟩, h4⟩, _⟩, _⟩ := ok
  have hit := List.contains_iff_mem.mpr qm
  have pick : ∀ {a b : Nat}, ((!ts.contains b) = true ∨ (p == a) = true) → q = b → p = a := by
    intro a b hh e
    subst e
    rcases hh with x | x
    · rw [hit] at x; cases x
    · exact beq_iff_eq.mp x
  refine ⟨fun ql => ?_, fun e => pick h3 e, fun e => pick h4 e⟩
  have r := List.all_eq_true.mp h1 q qm
  rw [Bool.or_eq_true, Bool.or_eq_true] at r
  rcases r with (r | r) | r
  · simp at r
    exact absurd ql r
  · exact .inl (beq_iff_eq.mp r)
  · exact .inr (List.contains_iff_mem.mp r)

theorem larm_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) :
    t ∉ larmPCs ∧ (c ∈ larmPCs → p = 0x400fce ∨ p = 0x400fdc) := by
  have ok := List.all_eq_true.mp larm_entry _ mem
  unfold larmEntryOk at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨h1, h2⟩ := ok
  refine ⟨not_mem_of_contains (by simpa using h1), fun cl => ?_⟩
  rcases h2 with (x | ⟨_, x⟩) | ⟨_, x⟩
  · rw [List.contains_iff_mem.mpr cl] at x; cases x
  · exact .inl x
  · exact .inr x

theorem larm_call_rdx {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors)
    (pc : c = 0x400fcb ∨ c = 0x400fce) : False := by
  have ok := List.all_eq_true.mp larm_entry _ mem
  unfold larmEntryOk at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  rcases ok.2 with (x | ⟨e, _⟩) | ⟨e, _⟩
  · rw [List.contains_iff_mem.mpr (rdx_larm pc)] at x; cases x
  · rcases pc with rfl | rfl <;> cases e
  · rcases pc with rfl | rfl <;> cases e

theorem h4_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts)
    (ph : inH4 p = true) : inH4 q = true := by
  have ok := List.all_eq_true.mp h4_step _ mem
  simp only [h4StepOk, ph, Bool.not_true, Bool.false_or] at ok
  exact List.all_eq_true.mp ok q qm

theorem h4_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) (ph : inH4 p = true) :
    inH4 c = true := by
  have ok := List.all_eq_true.mp h4_step _ mem
  simpa [h4StepOk, ph] using ok

/-! ## The step: an edge that is not PID 1's own instruction -/

theorem oinv_nonOwn {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (topU : FnTop (h ++ [⟨s, d, u, es⟩]) u) (old : OInv h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    OInv (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have csEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]
    rfl
  have back := fun {ctx} (here : Here u ctx) => here_nonOwn mi frame here
  have syscallOff : ∀ {ctx : ThreadContext} {sctx : ThreadContext} {nr : Nat},
      (sctx.RIP.toNat, nr) ∈ Coverage.syscallRows → ctx.RIP.toNat = sctx.RIP.toNat + 2 →
      ctx.RIP.toNat ∉ regionPCs := by
    intro ctx sctx nr row rip
    have off := (sys_cov_of row).2.1
    rw [← rip] at off
    exact off
  have phaseU : PhaseC (h ++ [⟨s, d, u, es⟩]) u := by
    intro g f b cs pg pf ctx here reached
    rw [csEq] at cs
    rcases back here with prev | ⟨sctx, nr, hs, row, _⟩
    · exact old.phase g f b cs pg pf ctx prev reached
    · obtain ⟨reachedS, _, _⟩ := syscall_fn (pc := sctx.RIP) row
      exfalso
      have off := sys_cov_of row
      rcases old.phase g f b cs pg pf sctx hs reachedS with tag | inH
      · exact off.1 (region_of_pro tag.mem)
      · rw [off.2.2.1] at inH; cases inH
  have calleeU : CalleeC (h ++ [⟨s, d, u, es⟩]) := by
    intro pre k g f b cs
    rw [csEq] at cs
    exact old.callee pre k g f b cs
  have fold : siteAt (h ++ [⟨s, d, u, es⟩]) u = (enterSite u).getD (siteAt h s) := siteAt_snoc _ _ _
  have keepStay : ∀ {x : Site}, Stay x h s →
      siteAt h s = x ∨ (siteAt h s = .cleanup ∧ ∀ ctx, Here u ctx → ctx.RIP.toNat = 0x400083) := by
    intro x st
    rcases st with e | ⟨cleanup, at83⟩
    · exact .inl e
    · refine .inr ⟨cleanup, fun ctx here => ?_⟩
      rcases back here with prev | ⟨sctx, nr, hs, row, _⟩
      · exact at83 ctx prev
      · exact absurd (at83 sctx hs) (sys_cov_of row).2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, phaseU, calleeU⟩
  · intro ctx here inB
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · rw [site_keep (enterSite_none_here here
        (fun m => not_marker_of_region (region_of_boot inB) m))]
      exact old.boot ctx prev inB
    · exact (syscallOff row rip (region_of_boot inB)).elim
  · intro f member pf
    have memS : f ∈ callStack h := by rw [← csEq]; exact member
    exact stay_step topU phaseU calleeU member (.inl pf) fold (keepStay (old.bootFrame f memS pf))
  · intro ctx here inL
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · rw [site_keep (enterSite_none_here here
        (fun m => not_marker_of_region (region_of_larm inL) m))]
      exact old.arm ctx prev inL
    · exact (syscallOff row rip (region_of_larm inL)).elim
  · intro ctx here pc
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · exact old.armRdx ctx prev pc
    · exact (syscallOff row rip (region_of_larm (rdx_larm pc))).elim
  · intro f member pf
    have memS : f ∈ callStack h := by rw [← csEq]; exact member
    exact stay_step topU phaseU calleeU member (.inr pf) fold (keepStay (old.frame f memS pf))
  · intro f b cs pf ctx here inRec
    rw [csEq] at cs
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · exact old.record f b cs pf ctx prev inRec
    · exact (syscallOff row rip (region_of_rec inRec)).elim

/-! ## The step: a crypto instruction of PID 1 -/

theorem oinv_crypto {h s w i u es} (inv : Invariant installed h s w)
    (topU : FnTop (h ++ [⟨s, .run i, u, es⟩]) u) (old : OInv h s)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    OInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨notS, _, selU, stack⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
  have hereU := fun {ctx} (here : Here u ctx) => here_selected selU here
  have notStop : s.RIP.toNat ≠ 0x400083 := by
    intro e
    rw [e] at notS
    exact absurd notS (by decide +kernel)
  have fold : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = (enterSite u).getD (siteAt h s) :=
    siteAt_snoc _ _ _
  rcases stack with ⟨notR, _, keep⟩ | ⟨pre, e, suffix, im, ret, split, call, cs, cont, slot8,
    urip, ursp, _, lo, hi, pop⟩
  · have csEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, keep]
      rfl
    have unreached : ∀ ctx, Here u ctx → ReleasePC.reached ctx.RIP.toNat = false := by
      intro ctx here
      rw [hereU here, capture_rip]
      exact notR
    have offRegion : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ regionPCs := by
      intro ctx here m
      have r := unreached ctx here
      rw [reached_of_region m] at r
      cases r
    have phaseU : PhaseC (h ++ [⟨s, .run i, u, es⟩]) u := by
      intro _ _ _ _ _ _ ctx here r
      rw [unreached ctx here] at r
      cases r
    have calleeU : CalleeC (h ++ [⟨s, .run i, u, es⟩]) := by
      intro pre k g f b cs
      rw [csEq] at cs
      exact old.callee pre k g f b cs
    refine ⟨fun ctx here m => (offRegion ctx here (region_of_boot m)).elim,
      fun f member pf => ?_, fun ctx here m => (offRegion ctx here (region_of_larm m)).elim,
      fun ctx here pc => (offRegion ctx here (region_of_larm (rdx_larm pc))).elim,
      fun f member pf => ?_, fun f b _ _ ctx here m => (offRegion ctx here (region_of_rec m)).elim,
      phaseU, calleeU⟩
    · have memS : f ∈ callStack h := by rw [← csEq]; exact member
      exact frame_stay topU phaseU calleeU member (.inl pf) fold
        (stay_src (old.bootFrame f memS pf) active notStop)
    · have memS : f ∈ callStack h := by rw [← csEq]; exact member
      exact frame_stay topU phaseU calleeU member (.inr pf) fold
        (stay_src (old.frame f memS pf) active notStop)
  · have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack pre := by
      rw [callStack_snoc, pop, cs]
      rfl
    have uN : u.RIP.toNat = ret := by
      rw [urip]
      simp [Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]
    have ok := List.all_eq_true.mp crypto_calls _ call.call
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
    obtain ⟨⟨⟨⟨notL, notRec⟩, notB⟩, h4Ret⟩, _⟩ := ok
    have ctxRip : ∀ ctx, Here u ctx → ctx.RIP.toNat = ret := by
      intro ctx here
      rw [hereU here, capture_rip, uN]
    have retL : ret ∉ larmPCs := not_mem_of_contains notL
    have retRec : ret ∉ ReqArm.recPCs := not_mem_of_contains notRec
    have retB : ret ∉ bootPCs := not_mem_of_contains notB
    have phaseU : PhaseC (h ++ [⟨s, .run i, u, es⟩]) u := by
      intro g f b cs' pg pf ctx here _
      rw [csU] at cs'
      have inH := old.callee [] ⟨e, 5⟩ g f b (by rw [cs, cs']; rfl) pg pf
      right
      rw [ctxRip ctx here]
      rcases h4Ret with no | yes
      · exact absurd inH (by simpa using no)
      · exact yes
    have calleeU : CalleeC (h ++ [⟨s, .run i, u, es⟩]) := by
      intro pre' k g f b cs'
      rw [csU] at cs'
      exact old.callee (⟨e, 5⟩ :: pre') k g f b (by rw [cs, cs']; rfl)
    have memOf : ∀ {f}, f ∈ callStack (h ++ [⟨s, .run i, u, es⟩]) → f ∈ callStack h := by
      intro f member
      rw [csU] at member
      rw [cs]
      exact List.mem_cons_of_mem _ member
    refine ⟨fun ctx here m => absurd (ctxRip ctx here ▸ m) retB,
      fun f member pf => frame_stay topU phaseU calleeU member (.inl pf) fold
        (stay_src (old.bootFrame f (memOf member) pf) active notStop),
      fun ctx here m => absurd (ctxRip ctx here ▸ m) retL,
      fun ctx here pc => absurd (ctxRip ctx here ▸ rdx_larm pc) retL,
      fun f member pf => frame_stay topU phaseU calleeU member (.inr pf) fold
        (stay_src (old.frame f (memOf member) pf) active notStop),
      fun f b _ _ ctx here m => absurd (ctxRip ctx here ▸ m) retRec, phaseU, calleeU⟩

/-! ## The step: PID 1's own gate instruction -/

set_option maxHeartbeats 1000000 in
theorem oinv_gate_of_parts {h s w i u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (topU : FnTop (h ++ [⟨s, .run i, u, es⟩]) u) (old : OInv h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    OInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have okF := rowFn_of_mem mem
  have hereS : Here s (ThreadContext.capture s) := here_capture active
  have fold : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = (enterSite u).getD (siteAt h s) :=
    siteAt_snoc _ _ _
  have notStopOf : ReqArm.isRetire kind = false → s.RIP.toNat ≠ 0x400083 := fun nr e => by
    rw [retire_of_stop mem e] at nr
    cases nr
  have rdxS : (ThreadContext.capture s).get .rdx = s.regValue .rdx := capture_get s .rdx
  cases kind with
  | sys =>
    obtain ⟨task, entry, found, phase, issued, _, _⟩ := spec
    have okR := List.all_eq_true.mp Sub.Pid1Stack.allEntries_rspOk _ mem
    simp only [Sub.Pid1Stack.entryRspOk, Bool.and_eq_true] at okR
    have csEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, stackChange_of_keepPC (e := ⟨s, .run i, u, es⟩) okR.2]
      rfl
    have scrubNone : Control.scrubContext u = none := by
      simp [Control.scrubContext, found, phase, bind, Option.bind]
    have hereU : ∀ ctx, Here u ctx → ctx.RIP = s.RIP := by
      intro ctx here
      rcases here with shown | ⟨t, e', f', c', rfl⟩
      · rw [scrubNone] at shown
        cases shown
      · cases Option.some.inj (found.symm.trans f')
        rw [phase] at c'
        rcases c' with eq | ⟨_, bad⟩ | ⟨_, bad⟩
        · cases eq
          change entry.returnPoint.rip - (2 : BitVec 64) = s.RIP
          rw [issued.ret]
          exact BitVec.add_sub_cancel _ _
        · cases bad
        · cases bad
    have noMark : enterSite u = none := by
      cases mark : enterSite u with
      | none => rfl
      | some x =>
        have usr := (enterSite_selected mark).1.2
        simp [found, phase, Task.Phase.isUser] at usr
    have sysRow := sys_row_of (c := s.RIP.toNat + 2) (ReqArm.flowAt_mem (flow_of_row mem))
    have offU : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ regionPCs := by
      intro ctx here
      rw [hereU ctx here]
      exact sysRow.1
    have phaseU : PhaseC (h ++ [⟨s, .run i, u, es⟩]) u := by
      intro g f b cs pg pf _ _ _
      rw [csEq] at cs
      exfalso
      rcases old.phase g f b cs pg pf _ hereS reached with tag | inH
      · exact sysRow.1 (region_of_pro tag.mem)
      · rw [capture_rip, sysRow.2.2.1] at inH; cases inH
    have calleeU : CalleeC (h ++ [⟨s, .run i, u, es⟩]) := by
      intro pre k g f b cs
      rw [csEq] at cs
      exact old.callee pre k g f b cs
    refine ⟨fun ctx here m => (offU ctx here (region_of_boot m)).elim, fun f member pf => ?_,
      fun ctx here m => (offU ctx here (region_of_larm m)).elim,
      fun ctx here pc => (offU ctx here (region_of_larm (rdx_larm pc))).elim, fun f member pf => ?_,
      fun f b _ _ ctx here m => (offU ctx here (region_of_rec m)).elim, phaseU, calleeU⟩
    · rw [csEq] at member
      exact .inl ((site_keep noMark).trans (stay_src (old.bootFrame f member pf) active sysRow.2.2.2))
    · rw [csEq] at member
      exact .inl ((site_keep noMark).trans (stay_src (old.frame f member pf) active sysRow.2.2.2))
  | ord se np =>
    obtain ⟨row, holds, next⟩ := spec
    have selU : Control.selected u :=
      ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
    have hereU := fun {ctx} (here : Here u ctx) => here_selected selU here
    have ripU : ∀ ctx, Here u ctx → ctx.RIP.toNat = u.RIP.toNat := fun ctx here => by
      rw [hereU here]
      rfl
    have rdxU : ∀ ctx, Here u ctx → ctx.get .rdx = u.regValue .rdx := fun ctx here => by
      rw [hereU here]
      exact capture_get u .rdx
    cases se with
    | retPop =>
      have okT := List.all_eq_true.mp Sub.Pid1Stack.allEntries_topOk _ mem
      simp only [Sub.Pid1Stack.entryTopOk, Sub.Pid1Stack.rowTopOk, Bool.and_eq_true,
        beq_iff_eq] at okT
      obtain ⟨rfl, rt⟩ := okT
      have chain := parts.frames.2.2.1
      have at_ : Sub.Pid1Stack.TopAt (Sub.Pid1Stack.topSpec s.RIP.toNat) (callStack h)
          (stackPtr s).toNat := chain.visible _ (Control.activeContext active.1 active.2)
      unfold Sub.Pid1Stack.retTop at rt
      cases hT : Sub.Pid1Stack.topSpec s.RIP.toNat with
      | free => rw [hT] at rt; cases rt
      | empty => rw [hT] at rt; cases rt
      | offs ds =>
        rw [hT] at rt at_
        obtain ⟨f0, tail, hcs, d, dm, slot⟩ := at_
        have d0 : d = 0 := by
          simp only [List.all_eq_true, beq_iff_eq] at rt
          exact rt d dm
        subst d0
        have hrsp : stackPtr s = f0.slot := BitVec.eq_of_toNat_eq (by omega)
        have member : f0 ∈ callStack h := hcs ▸ List.mem_cons_self
        have topEq : stackTop s = f0.continuation :=
          (parts.liveFrames f0 member).stackTop_eq active hrsp
        have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = tail := by
          rw [callStack_snoc, holds.2, hcs]
          rfl
        have urip : u.RIP = f0.continuation := next.2.trans topEq
        obtain ⟨t, _, cflow⟩ := frame_flow inv member
        obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
        have qEq : u.RIP.toNat = callPC f0 + f0.length := by rw [urip, contEq]
        rw [qEq] at ripU
        have not83 : s.RIP.toNat ≠ 0x400083 := notStopOf rfl
        have phaseU : PhaseC (h ++ [⟨s, .run i, u, es⟩]) u := by
          intro g f b cs pg pf ctx here _
          rw [csU] at cs
          have inH := old.callee [] f0 g f b (by rw [hcs, cs]; rfl) pg pf
          right
          rw [ripU ctx here]
          exact h4_call cflow inH
        have calleeU : CalleeC (h ++ [⟨s, .run i, u, es⟩]) := by
          intro pre k g f b cs
          rw [csU] at cs
          exact old.callee (f0 :: pre) k g f b (by rw [hcs, cs]; rfl)
        have memOf : ∀ {f}, f ∈ callStack (h ++ [⟨s, .run i, u, es⟩]) → f ∈ callStack h := by
          intro f m
          rw [csU] at m
          rw [hcs]
          exact List.mem_cons_of_mem _ m
        have keepU : ∀ ctx, Here u ctx → ctx.RIP.toNat ∈ regionPCs → enterSite u = none :=
          fun ctx here m => enterSite_none_here here (fun mm => not_marker_of_region m mm)
        refine ⟨fun ctx here inB => ?_, fun f m pf => frame_stay topU phaseU calleeU m (.inl pf) fold
            (stay_src (old.bootFrame f (memOf m) pf) active not83),
          fun ctx here inL => ?_, fun ctx here pc => ?_,
          fun f m pf => frame_stay topU phaseU calleeU m (.inr pf) fold
            (stay_src (old.frame f (memOf m) pf) active not83),
          fun f b _ _ ctx here inRec => ?_, phaseU, calleeU⟩
        · have pm := (boot_call cflow).2 (by rw [← ripU ctx here]; exact inB)
          rw [site_keep (keepU ctx here (region_of_boot inB))]
          exact stay_src (old.bootFrame f0 member pm) active not83
        · have pw := (larm_call cflow).2 (by rw [← ripU ctx here]; exact inL)
          rw [site_keep (keepU ctx here (region_of_larm inL))]
          exact stay_src (old.frame f0 member pw) active not83
        · exact (larm_call_rdx cflow (by rw [← ripU ctx here]; exact pc)).elim
        · rw [ripU ctx here] at inRec
          exact absurd inRec (rec_call cflow)
    | callPush n =>
      obtain ⟨t, shape, target, _⟩ := call_row mem
      have urip : u.RIP = t := by
        rcases shape with rfl | rfl
        · exact next.1
        · exact next.1
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) =
          ⟨⟨s, .run i, u, es⟩, n⟩ :: callStack h := by
        rw [callStack_snoc, holds.2]
        rfl
      have cflow : (s.RIP.toNat, Flow.call t.toNat (s.RIP.toNat + n)) ∈ successors := by
        have m := ReqArm.flowAt_mem (flow_of_row mem)
        rcases shape with rfl | rfl <;> exact m
      have newPC : callPC (⟨⟨s, .run i, u, es⟩, n⟩ : CallFrame) = s.RIP.toNat := rfl
      rw [urip] at ripU
      have not83 : s.RIP.toNat ≠ 0x400083 := notStopOf rfl
      have phaseU : PhaseC (h ++ [⟨s, .run i, u, es⟩]) u := by
        intro g f b cs pg pf ctx here _
        rw [csU] at cs
        obtain ⟨rfl, cs'⟩ := List.cons.inj cs
        rw [newPC] at pg
        have inRec : s.RIP.toNat ∈ ReqArm.recPCs := by rw [pg]; decide
        have tt : t.toNat = 0x4011a0 := by
          rw [pg, ReqArm.phase_target] at target
          exact (Option.some.inj target).symm
        have rdxK := old.record f b cs' pf _ hereS inRec
        rw [rdxS] at rdxK
        have keep := rec_rdx inv active inRec step
        left
        left
        refine ⟨by rw [ripU ctx here, tt]; decide, ?_⟩
        rw [rdxU ctx here, keep]
        exact rdxK
      have calleeU : CalleeC (h ++ [⟨s, .run i, u, es⟩]) := by
        intro pre k g f b cs pg pf
        rw [csU] at cs
        cases pre with
        | nil =>
          obtain ⟨rfl, cs'⟩ := List.cons.inj cs
          rw [newPC]
          rcases old.phase g f b cs' pg pf _ hereS reached with tag | inH
          · exfalso
            have pn := List.all_eq_true.mp ReqArm.pro_next _ tag.mem
            rw [capture_rip, flowAt_of_mem cflow] at pn
            cases pn
          · rw [capture_rip] at inH
            exact inH
        | cons x pre' =>
          obtain ⟨_, cs'⟩ := List.cons.inj cs
          exact old.callee pre' k g f b cs' pg pf
      have newStay : ∀ {f : CallFrame} {x : Site}, f ∈ callStack (h ++ [⟨s, .run i, u, es⟩]) →
          Watched (callPC f) → (f = ⟨⟨s, .run i, u, es⟩, n⟩ → siteAt h s = x) →
          (f ∈ callStack h → Stay x h s) → Stay x (h ++ [⟨s, .run i, u, es⟩]) u := by
        intro f x member ok here' there
        have m := member
        rw [csU] at m
        rcases List.mem_cons.mp m with rfl | memS
        · exact frame_stay topU phaseU calleeU member ok fold (here' rfl)
        · exact frame_stay topU phaseU calleeU member ok fold (stay_src (there memS) active not83)
      refine ⟨fun ctx here inB => ?_, fun f member pf => ?_, fun ctx here inL => ?_,
        fun ctx here pc => ?_, fun f member pf => ?_, fun f b cs pf ctx here _ => ?_, phaseU, calleeU⟩
      · have ps := (boot_call cflow).1 (by rw [← ripU ctx here]; exact inB)
        rw [site_keep (enterSite_none_here here (fun mm =>
          not_marker_of_region (region_of_boot inB) mm))]
        exact old.boot _ hereS (by rw [capture_rip]; exact ps)
      · refine newStay member (.inl pf) (fun e => ?_) (fun memS => old.bootFrame f memS pf)
        subst e
        rw [newPC] at pf
        exact old.boot _ hereS (by rw [capture_rip]; exact boot_of_main pf)
      · have tL := (larm_call cflow).1
        rw [← ripU ctx here] at tL
        exact absurd inL tL
      · have tL := (larm_call cflow).1
        rw [← ripU ctx here] at tL
        exact absurd (rdx_larm pc) tL
      · refine newStay member (.inr pf) (fun e => ?_) (fun memS => old.frame f memS pf)
        subst e
        rw [newPC] at pf
        exact old.arm _ hereS (by
          rw [capture_rip]
          rcases pf with e | e <;> rw [e] <;> decide)
      · rw [csU] at cs
        obtain ⟨rfl, _⟩ := List.cons.inj cs
        rw [newPC] at pf
        have rdxK := old.armRdx _ hereS (.inr (by rw [capture_rip]; exact pf))
        rw [rdxS] at rdxK
        have keep := fce_rdx inv active (pc_eq' pf) step
        rw [rdxU ctx here, keep]
        exact rdxK
    | retireConst v =>
      have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := okF
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      have same := next_sameFn parts.stack.toSS active next ok.2
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = [] := by
        rw [callStack_snoc, holds.2]
        rfl
      rw [ok.1] at same
      simp only [sameFn, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at same
      have fnU : fnOf u.RIP.toNat = 0x400083 := by
        rcases same with eq | ⟨bad, _⟩
        · rw [eq]; decide
        · cases bad
      have offU : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ regionPCs := by
        intro ctx here m
        have ok := List.all_eq_true.mp region_not_stop _ m
        rw [ripU ctx here, fnU] at ok
        cases ok
      refine ⟨fun ctx here m => (offU ctx here (region_of_boot m)).elim,
        fun f member _ => (by rw [csU] at member; cases member),
        fun ctx here m => (offU ctx here (region_of_larm m)).elim,
        fun ctx here pc => (offU ctx here (region_of_larm (rdx_larm pc))).elim,
        fun f member _ => (by rw [csU] at member; cases member),
        fun f b cs => (by rw [csU] at cs; cases cs),
        fun g f b cs => (by rw [csU] at cs; cases cs),
        fun pre k g f b cs => (by rw [csU] at cs; exact absurd cs.symm (by simp))⟩
    | keep | add _ | setConst _ | fromR12 =>
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
        rw [callStack_snoc, holds.2]
        rfl
      obtain ⟨ts, inS, qmem⟩ := next_mem parts.stack.toSS active mem next okF
      have notStop : s.RIP.toNat ≠ 0x400083 := notStopOf rfl
      have phaseU : PhaseC (h ++ [⟨s, .run i, u, es⟩]) u := by
        intro g f b cs pg pf ctx here _
        rw [csU] at cs
        rw [hereU here]
        rcases old.phase g f b cs pg pf _ hereS reached with tag | inH
        · rcases pro_step4 inv active tag step with t | q
          · exact .inl t
          · exact .inr (by rw [capture_rip, q]; exact dispatch.2)
        · rw [capture_rip] at inH
          exact .inr (by rw [capture_rip]; exact h4_next inS qmem inH)
      have calleeU : CalleeC (h ++ [⟨s, .run i, u, es⟩]) := by
        intro pre k g f b cs
        rw [csU] at cs
        exact old.callee pre k g f b cs
      have memOf : ∀ {f}, f ∈ callStack (h ++ [⟨s, .run i, u, es⟩]) → f ∈ callStack h := by
        intro f m
        rw [← csU]
        exact m
      have entry := larm_next inS qmem
      refine ⟨fun ctx here inB => ?_, fun f m pf => frame_stay topU phaseU calleeU m (.inl pf) fold
          (stay_src (old.bootFrame f (memOf m) pf) active notStop),
        fun ctx here inL => ?_, fun ctx here pc => ?_,
        fun f m pf => frame_stay topU phaseU calleeU m (.inr pf) fold
          (stay_src (old.frame f (memOf m) pf) active notStop),
        fun f b cs pf ctx here inRec => ?_, phaseU, calleeU⟩
      · rw [site_keep (enterSite_none_here here (fun mm =>
          not_marker_of_region (region_of_boot inB) mm))]
        rw [ripU ctx here] at inB
        exact old.boot _ hereS (by rw [capture_rip]; exact boot_next inS qmem inB)
      · rw [site_keep (enterSite_none_here here (fun mm =>
          not_marker_of_region (region_of_larm inL) mm))]
        rw [ripU ctx here] at inL
        rcases entry.1 inL with fb8 | pL
        · exact siteAt_of_enter (enterSite_load active fb8)
        · exact old.arm _ hereS (by rw [capture_rip]; exact pL)
      · rw [rdxU ctx here]
        rw [ripU ctx here] at pc
        rcases pc with pc | pc
        · exact fc6_rdx inv active (pc_eq' (entry.2.1 pc)) step
        · have pa := entry.2.2 pc
          have k := old.armRdx _ hereS (.inl (by rw [capture_rip]; exact pa))
          rw [rdxS] at k
          rw [fcb_rdx inv active (pc_eq' pa) step]
          exact k
      · rw [csU] at cs
        rw [rdxU ctx here]
        rw [ripU ctx here] at inRec
        have pr := rec_next inS qmem inRec
        have k := old.record f b cs pf _ hereS (by rw [capture_rip]; exact pr)
        rw [rdxS] at k
        rw [rec_rdx inv active pr step]
        exact k

/-! ## Boot, the induction, and the theorem -/

theorem oinv_boot {b s} (loaded : sBoot installed gateElf b = some s) : OInv [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  have ripS : ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400000 := fun ctx here => by
    rw [here_selected sel here, capture_rip, bm.entry]
    rfl
  have cs0 : callStack ([] : List Edge) = [] := rfl
  refine ⟨fun ctx here _ => ?_, fun f member _ => (by rw [cs0] at member; cases member),
    fun ctx here m => absurd (ripS ctx here ▸ m) (by decide),
    fun ctx here pc => absurd (ripS ctx here ▸ rdx_larm pc) (by decide),
    fun f member _ => (by rw [cs0] at member; cases member),
    fun f b cs => (by rw [cs0] at cs; cases cs),
    fun g f b cs => (by rw [cs0] at cs; cases cs),
    fun pre k g f b cs => (by rw [cs0] at cs; exact absurd cs.symm (by simp))⟩
  have none : enterSite s = none :=
    enterSite_none_here here (by rw [ripS ctx here]; decide)
  simp [siteAt, none]

theorem oinv_step_of_parts {hist src d s es v} (prior : Invariant installed hist src v)
    (parts : Parts hist src) (topU : FnTop (hist ++ [⟨src, d, s, es⟩]) s) (old : OInv hist src)
    (step : Engine.step P src d = .next s es) : OInv (hist ++ [⟨src, d, s, es⟩]) s := by
  by_cases own : ∃ i, d = .run i ∧ Control.selected src
  · obtain ⟨i, rfl, active⟩ := own
    rcases prior.endpoint.refined.machine.control active with gate | liveC
    · exact oinv_gate_of_parts prior parts topU old active gate step
    · exact oinv_crypto prior topU old liveC active step
  · exact oinv_nonOwn prior parts.machine topU old step
      (fun i hd sel => own ⟨i, hd, sel⟩)

/-- The open-site invariant from the current kept parts and their earlier source archive. -/
theorem oinv_of_parts {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) : OInv h s := by
  have key : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → OInv h s := by
    intro n
    induction n with
    | zero =>
      intro h s w len inv _ _
      cases hreach : inv.reached with
      | boot _ loaded => exact oinv_boot loaded
      | snoc => simp at len
    | succ n ih =>
      intro h s w len inv parts past
      cases hreach : inv.reached with
      | boot _ loaded => exact oinv_boot loaded
      | @snoc hist src d _ es _ step =>
        have short : hist.length ≤ n := by simp at len; omega
        obtain ⟨v, arch⟩ := inv.prefix hist.length ⟨src, d, s, es⟩ (by simp)
        have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
        have srcParts : Parts hist src := past (tail := []) rfl
        have srcPast : ∀ {pre x tail}, hist = pre ++ x :: tail → Parts pre x.before :=
          fun {pre x tail} split => past (tail := tail ++ [⟨src, d, s, es⟩])
            (by simp [split])
        exact oinv_step_of_parts prior srcParts (fnTop_of_parts inv parts past)
          (ih short prior srcParts srcPast) step
  exact key h.length (Nat.le_refl _) inv parts past

theorem oinv_of_inv (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) {h s w}
    (inv : Invariant installed h s w) : OInv h s :=
  oinv_of_parts inv (partsOf inv) (ReqArm.past_of partsOf inv)

end Sub.Pid1OpenSites.Launch.OpenSite

namespace Sub.Pid1OpenSites.Launch

/-- At the SYSCALL of a non-truncating `open` wrapper, the site is not `.cleanup`. -/
def OpenSiteNotCleanup : Prop := ∀ {h s w}, Invariant installed h s w → Control.selected s →
  (s.RIP.toNat = 0x400386 ∨ s.RIP.toNat = 0x4003a6 ∨ s.RIP.toNat = 0x4003c6) → siteAt h s ≠ .cleanup

theorem openSiteNotCleanup_of (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s) :
    OpenSiteNotCleanup := by
  intro h s w inv sel pcs
  have oinv := OpenSite.oinv_of_inv parts inv
  have top := Sub.Kept.fnTop_of_parts inv (parts inv) (ReqArm.past_of parts inv)
  have reached : ReleasePC.reached s.RIP.toNat = true := by
    rcases pcs with e | e | e <;> rw [e] <;> decide +kernel
  have at_ := top.selected sel reached
  obtain ⟨f, rest, cs, ok⟩ := OpenSite.stack_wrap pcs at_
  have member : f ∈ callStack h := by rw [cs]; exact List.mem_cons_self
  have not83 : s.RIP.toNat ≠ 0x400083 := by rcases pcs with e | e | e <;> rw [e] <;> decide
  rcases ok with b | l
  · rw [OpenSite.stay_src (oinv.bootFrame f member b) sel not83]
    decide
  · rw [OpenSite.stay_src (oinv.frame f member (.inr l)) sel not83]
    decide

end Sub.Pid1OpenSites.Launch
end ProvableZdr.Gate.Proof
