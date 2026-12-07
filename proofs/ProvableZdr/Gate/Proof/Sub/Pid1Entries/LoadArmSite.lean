import ProvableZdr.Gate.Proof.Sub.Pid1Entries.LoadArmStatic

/-! # The site in the LOAD arm

At every PC of the LOAD arm `0x400fbf .. 0x400fe5`, in particular at the creating open's CALL
`0x400fdc`, the site is `.load` (`loadArmSite`).

While the CALL `0x400fce` is live, PID 1 runs `record_phase` and, from its CALL `0x400020`,
`gate_phase` with `edx = 4`, which dispatches to the LOAD handler: from there it stays in `inLd`
and its callees. While the CALL `0x400fdc` is live, PID 1 runs the wrapper `0x4003b0`. None of
these PCs is a site marker. The only marker PID 1 can reach under either frame is `gate_stop`
(`0x400083`), through a panic, and the step from there retires the stack.

`LInv` carries this as a forward invariant over the history, as `Sub.WeightsArm.WInv` does for
the WEIGHTS arm:
* `arm`: at an arm PC the site is `.load`;
* `armRdx`: `rdx = 4` at `0x400fcb` and `0x400fce`;
* `frame`: while the CALL `0x400fce` or `0x400fdc` is live the site is `.load`, or `.cleanup`
  with PID 1 at `0x400083`;
* `record`: in `record_phase` called from `0x400fce`, up to its CALL, `rdx = 4`;
* `phase`: in `gate_phase` called from there, PID 1 is on the dispatch with its facts (`PTag`) or
  in `inLd`;
* `callee`: the frames above that `gate_phase` frame start at CALLs in `inLd`.

Under the frame of `0x400fdc`, a marker in `gate_phase` or `gcm_seal` would need the frame below
`gate_phase`'s to call `record_phase`, and `0x400fdc` calls `0x4003b0`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Pid1Entries.LoadArm

open Sub.Kept
open Sub.Pid1Stack (callPC)
open LinuxUser.Machine (ThreadContext)
open Sub.WeightsArm (markerPCs recPCs proPCs noRetFns flowAt_mem enterSite_none_here
  enterSite_stop site_keep enterSite_selected siteAt_snoc siteAt_of_enter stack_main stack_phase
  stack_seal here_nonOwn next_mem retire_of_stop isRetire rec_call rec_next ret_fn_ok pc_eq' rec_rdx
  marker_fns pro_next capture_rip)

/-- The two CALLs of the arm. -/
def ArmCall (f : CallFrame) : Prop := callPC f = 0x400fce ∨ callPC f = 0x400fdc

/-- The forward invariant behind `loadArmSite`. -/
structure LInv (h : List Edge) (s : KernelState) : Prop where
  arm : ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ armPCs → siteAt h s = .load
  armRdx : ∀ ctx, Here s ctx → (ctx.RIP.toNat = 0x400fcb ∨ ctx.RIP.toNat = 0x400fce) →
    ctx.get .rdx = 4
  frame : ∀ f ∈ callStack h, ArmCall f →
    siteAt h s = .load ∨ (siteAt h s = .cleanup ∧ ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400083)
  record : ∀ f b, callStack h = [f, b] → callPC f = 0x400fce →
    ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ recPCs → ctx.get .rdx = 4
  phase : ∀ g f b, callStack h = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400fce →
    ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ inLd ctx.RIP.toNat = true
  callee : ∀ pre k g f b, callStack h = pre ++ [k, g, f, b] → callPC g = 0x400020 →
    callPC f = 0x400fce → inLd (callPC k) = true

/-! ## Regions -/

theorem pro_not_marker {pc : Nat} (mem : pc ∈ proPCs) : pc ∉ markerPCs :=
  Sub.WeightsArm.not_marker_of_region (Sub.WeightsArm.region_of_pro mem)

theorem rec_reached {pc : Nat} (mem : pc ∈ recPCs) : ReleasePC.reached pc = true :=
  Sub.WeightsArm.reached_of_region (Sub.WeightsArm.region_of_rec mem)

theorem fcb_arm : 0x400fcb ∈ armPCs := by decide
theorem fce_arm : 0x400fce ∈ armPCs := by decide

theorem armCall_arm {f : CallFrame} (c : ArmCall f) : callPC f ∈ armPCs := by
  rcases c with p | p <;> rw [p] <;> decide

theorem enterSite_load {s : KernelState} (sel : Control.selected s) (pc : s.RIP = 0x400fb8) :
    enterSite s = some .load := by
  have n : s.RIP.toNat = 0x400fb8 := by rw [pc]; rfl
  simp [enterSite, sel.1, sel.2, n, ReleasePC.failHeaders]

/-! ## The only marker under the arm's frames -/

/-- The frame below `gate_phase`'s calls `record_phase`, so it is not the CALL `0x400fdc`. -/
theorem fdc_not_rec {g a : CallFrame} {rest : List CallFrame}
    (at_ : FnAt (a :: rest) (fnOf (callPC g))) (pg : callPC g = 0x400020) : callPC a ≠ 0x400fdc := by
  intro pa
  have t : Sub.Kept.callTarget (callPC a) = some (fnOf (callPC g)) := at_
  rw [pa, pg, Sub.WeightsArm.fn_facts.2.1, fn_facts.2.2.1] at t
  exact absurd (Option.some.inj t) (by decide)

/-- Under the frame of an arm CALL, the only site marker PID 1 reaches is `0x400083`. -/
theorem marker_stop {h : List Edge} {U : KernelState} {x : Site} (top : FnTop h U)
    (phase : ∀ g f b, callStack h = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400fce →
      ∀ ctx, Here U ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ inLd ctx.RIP.toNat = true)
    (callee : ∀ pre k g f b, callStack h = pre ++ [k, g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400fce → inLd (callPC k) = true)
    (mark : enterSite U = some x) {f : CallFrame} (member : f ∈ callStack h)
    (pcf : ArmCall f) : U.RIP.toNat = 0x400083 := by
  obtain ⟨sel, mm⟩ := enterSite_selected mark
  have ok := List.all_eq_true.mp marker_fns _ mm
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
  obtain ⟨reached, fns⟩ := ok
  have at_ := top.selected sel reached
  rcases fns with fns | stop
  · have fns' : fnOf U.RIP.toNat = 0x400980 ∨ fnOf U.RIP.toNat = 0x4011a0 ∨
        fnOf U.RIP.toNat = 0x406580 := by simpa using fns
    exfalso
    rcases fns' with e | e | e
    · rw [e] at at_
      obtain ⟨a, cs, pca⟩ := stack_main at_ top.linked
      rw [cs, List.mem_singleton] at member
      subst member
      rcases pcf with p | p <;> rw [pca] at p <;> exact absurd p (by decide)
    · rw [e] at at_
      obtain ⟨g, a, b, cs, pg, _, pb⟩ := stack_phase at_ top.linked
      have lk := top.linked
      rw [cs] at lk
      have fa : f = a := by
        rw [cs] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · rcases pcf with p | p <;> rw [pg] at p <;> exact absurd p (by decide)
        · rfl
        · rcases pcf with p | p <;> rw [pb] at p <;> exact absurd p (by decide)
      subst fa
      rcases pcf with pf | pf
      · rcases phase g f b cs pg pf _ (here_capture sel) reached with tag | ld
        · exact pro_not_marker tag.mem mm
        · exact ld_not_marker ld mm
      · exact fdc_not_rec lk.1 pg pf
    · rw [e] at at_
      obtain ⟨k, g, a, b, cs, pk, pg, _, pb⟩ := stack_seal at_ top.linked
      have lk := top.linked
      rw [cs] at lk
      have fa : f = a := by
        rw [cs] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        · rcases pcf with p | p <;> rw [pk] at p <;> exact absurd p (by decide)
        · rcases pcf with p | p <;> rw [pg] at p <;> exact absurd p (by decide)
        · rfl
        · rcases pcf with p | p <;> rw [pb] at p <;> exact absurd p (by decide)
      subst fa
      rcases pcf with pf | pf
      · have inL := callee [] k g f b (by simpa using cs) pg pf
        rw [pk] at inL
        exact absurd inL (by decide +kernel)
      · exact fdc_not_rec lk.2.1 pg pf
  · exact stop

/-- After a step from a source at site `.load`, with an arm CALL's frame still live. -/
theorem frame_finish {h' : List Edge} {u : KernelState} {site : Site} (top : FnTop h' u)
    (phase : ∀ g f b, callStack h' = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400fce →
      ∀ ctx, Here u ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ inLd ctx.RIP.toNat = true)
    (callee : ∀ pre k g f b, callStack h' = pre ++ [k, g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400fce → inLd (callPC k) = true)
    {f : CallFrame} (member : f ∈ callStack h') (pcf : ArmCall f)
    (fold : siteAt h' u = (enterSite u).getD site) (was : site = .load) :
    siteAt h' u = .load ∨ (siteAt h' u = .cleanup ∧ ∀ ctx, Here u ctx → ctx.RIP.toNat = 0x400083) := by
  cases mark : enterSite u with
  | none => left; rw [fold, mark, was]; rfl
  | some x =>
    have stop := marker_stop top phase callee mark member pcf
    have sel := (enterSite_selected mark).1
    right
    refine ⟨?_, fun ctx here => by rw [here_selected sel here]; exact stop⟩
    rw [fold, enterSite_stop sel stop]
    rfl

/-! ## Census edges into the arm -/

theorem arm_entry_of {pc : Nat} {fl : Flow} (mem : (pc, fl) ∈ successors) : armEntryOk (pc, fl) = true :=
  List.all_eq_true.mp arm_entry _ mem

theorem arm_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts) :
    (q ∈ armPCs → p = 0x400fb8 ∨ p ∈ armPCs) ∧ (q = 0x400fcb → p = 0x400fc6) ∧
      (q = 0x400fce → p = 0x400fcb) := by
  have ok := arm_entry_of mem
  unfold armEntryOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Bool.or_eq_true] at ok
  obtain ⟨⟨h1, h2⟩, h3⟩ := ok
  refine ⟨fun qa => ?_, fun e => ?_, fun e => ?_⟩
  · rcases h1 with (a | a) | a
    · exact .inl (beq_iff_eq.mp a)
    · exact .inr (List.contains_iff_mem.mp a)
    · exact absurd qa (of_decide_eq_true (List.all_eq_true.mp a q qm))
  · subst e
    rcases h2 with a | a
    · rw [List.contains_iff_mem.mpr qm] at a; cases a
    · exact beq_iff_eq.mp a
  · subst e
    rcases h3 with a | a
    · rw [List.contains_iff_mem.mpr qm] at a; cases a
    · exact beq_iff_eq.mp a

theorem arm_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) :
    t ∉ armPCs ∧ (c ∈ armPCs → c = 0x400fd3 ∨ c = 0x400fe1) := by
  have ok := arm_entry_of mem
  unfold armEntryOk at ok
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at ok
  obtain ⟨h1, h2⟩ := ok
  refine ⟨not_mem_of_contains (by simpa using h1), fun ca => ?_⟩
  rcases h2 with (a | a) | a
  · rw [List.contains_iff_mem.mpr ca] at a; cases a
  · exact .inl (beq_iff_eq.mp a)
  · exact .inr (beq_iff_eq.mp a)

theorem arm_ret_pc {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors)
    (ret : c = 0x400fd3 ∨ c = 0x400fe1) : p = 0x400fce ∨ p = 0x400fdc := by
  have ok := List.all_eq_true.mp arm_return _ mem
  simp only [armReturnOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ok
  rcases ret with rfl | rfl
  · rcases ok.1 with bad | e
    · exact absurd rfl bad
    · exact .inl e
  · rcases ok.2 with bad | e
    · exact absurd rfl bad
    · exact .inr e

/-! ## The step: an edge that is not PID 1's own instruction -/

theorem linv_nonOwn {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (topU : FnTop (h ++ [⟨s, d, u, es⟩]) u) (old : LInv h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    LInv (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have csEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]
    rfl
  have back := fun {ctx} (here : Here u ctx) => here_nonOwn mi frame here
  have phaseU : ∀ g f b, callStack (h ++ [⟨s, d, u, es⟩]) = [g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400fce → ∀ ctx, Here u ctx → ReleasePC.reached ctx.RIP.toNat = true →
      PTag ctx ∨ inLd ctx.RIP.toNat = true := by
    intro g f b cs pg pf ctx here reached
    rw [csEq] at cs
    rcases back here with prev | ⟨sctx, nr, hs, row, _⟩
    · exact old.phase g f b cs pg pf ctx prev reached
    · obtain ⟨reachedS, _, _⟩ := syscall_fn (pc := sctx.RIP) row
      exfalso
      have off := (Sub.WeightsArm.sys_cov_of row).1
      rw [Sub.WeightsArm.regionPCs_def] at off
      rcases old.phase g f b cs pg pf sctx hs reachedS with tag | ld
      · exact off (Sub.WeightsArm.region_of_pro tag.mem)
      · rw [(sys_cov_of row).2.2.1] at ld; cases ld
  have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, d, u, es⟩]) = pre ++ [k, g, f, b] →
      callPC g = 0x400020 → callPC f = 0x400fce → inLd (callPC k) = true := by
    intro pre k g f b cs
    rw [csEq] at cs
    exact old.callee pre k g f b cs
  refine ⟨?_, ?_, ?_, ?_, phaseU, calleeU⟩
  · intro ctx here inArm
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · rw [site_keep (enterSite_none_here here (fun m => arm_not_marker inArm m))]
      exact old.arm ctx prev inArm
    · exfalso
      have off := (sys_cov_of row).2.1
      rw [← rip] at off
      exact off inArm
  · intro ctx here pc
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · exact old.armRdx ctx prev pc
    · exfalso
      have off := (sys_cov_of row).2.1
      rw [← rip] at off
      rcases pc with pc | pc <;> rw [pc] at off
      · exact off fcb_arm
      · exact off fce_arm
  · intro f member pcf
    have memS : f ∈ callStack h := by rw [← csEq]; exact member
    have fold : siteAt (h ++ [⟨s, d, u, es⟩]) u = (enterSite u).getD (siteAt h s) := siteAt_snoc _ _ _
    rcases old.frame f memS pcf with load | ⟨cleanup, at83⟩
    · exact frame_finish topU phaseU calleeU member pcf fold load
    · have allU : ∀ ctx, Here u ctx → ctx.RIP.toNat = 0x400083 := by
        intro ctx here
        rcases back here with prev | ⟨sctx, nr, hs, row, _⟩
        · exact at83 ctx prev
        · exact absurd (at83 sctx hs) (Sub.WeightsArm.sys_cov_of row).2.2
      right
      refine ⟨?_, allU⟩
      rw [fold]
      cases mark : enterSite u with
      | none => exact cleanup
      | some x =>
        have sel := (enterSite_selected mark).1
        rw [enterSite_stop sel (allU _ (here_capture sel))] at mark
        cases mark
        rfl
  · intro f b cs pf ctx here inRec
    rw [csEq] at cs
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · exact old.record f b cs pf ctx prev inRec
    · exfalso
      have off := (Sub.WeightsArm.sys_cov_of row).2.1
      rw [Sub.WeightsArm.regionPCs_def, ← rip] at off
      exact off (Sub.WeightsArm.region_of_rec inRec)

/-! ## The step: a crypto instruction of PID 1 -/

theorem linv_crypto {h s w i u es} (inv : Invariant installed h s w)
    (topU : FnTop (h ++ [⟨s, .run i, u, es⟩]) u) (old : LInv h s)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    LInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  obtain ⟨notS, _, selU, stack⟩ := LiveCryptoDF.liveCrypto_step_stack inv liveC active step
  have hereU := fun {ctx} (here : Here u ctx) => here_selected selU here
  have notStop : ¬ (∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400083) := by
    intro at83
    have e : s.RIP.toNat = 0x400083 := at83 _ (here_capture active)
    rw [e] at notS
    exact absurd notS (by decide +kernel)
  rcases stack with ⟨notR, _, keep⟩ | ⟨pre, e, suffix, im, ret, split, call, cs, cont, slot8,
    urip, ursp, _, lo, hi, pop⟩
  · have csEq : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
      rw [callStack_snoc, keep]
      rfl
    have noMark : enterSite u = none := by
      cases mark : enterSite u with
      | none => rfl
      | some x =>
        have m := (enterSite_selected mark).2
        have r := (List.all_eq_true.mp marker_fns _ m)
        simp only [Bool.and_eq_true] at r
        rw [r.1] at notR
        cases notR
    have unreached : ∀ ctx, Here u ctx → ReleasePC.reached ctx.RIP.toNat = false := by
      intro ctx here
      rw [hereU here, capture_rip]
      exact notR
    have offArm : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs := by
      intro ctx here m
      have r := unreached ctx here
      rw [reached_of_arm m] at r
      cases r
    have offRec : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ recPCs := by
      intro ctx here m
      have r := unreached ctx here
      rw [rec_reached m] at r
      cases r
    refine ⟨fun ctx here m => (offArm ctx here m).elim,
      fun ctx here pc => ?_, fun f member pcf => ?_,
      fun f b cs _ ctx here m => (offRec ctx here m).elim,
      fun g f b _ _ _ ctx here r => ?_, fun pre k g f b cs => ?_⟩
    · exfalso
      rcases pc with pc | pc
      · exact offArm ctx here (pc ▸ fcb_arm)
      · exact offArm ctx here (pc ▸ fce_arm)
    · rw [csEq] at member
      rw [site_keep noMark]
      rcases old.frame f member pcf with load | ⟨_, at83⟩
      · exact .inl load
      · exact (notStop at83).elim
    · rw [unreached ctx here] at r
      cases r
    · rw [csEq] at cs
      exact old.callee pre k g f b cs
  · have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack pre := by
      rw [callStack_snoc, pop, cs]
      rfl
    have uN : u.RIP.toNat = ret := by
      rw [urip]
      simp [Nat.mod_eq_of_lt (by omega : ret < 2 ^ 64)]
    have okW := List.all_eq_true.mp Sub.WeightsArm.crypto_calls _ call.call
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at okW
    obtain ⟨⟨⟨_, notRec⟩, _⟩, _⟩ := okW
    obtain ⟨retArm, ldRet⟩ := crypto_of call.call
    have ctxRip : ∀ ctx, Here u ctx → ctx.RIP.toNat = ret := by
      intro ctx here
      rw [hereU here, capture_rip, uN]
    have retRec : ret ∉ recPCs := not_mem_of_contains notRec
    have phaseU : ∀ g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = [g, f, b] →
        callPC g = 0x400020 → callPC f = 0x400fce → ∀ ctx, Here u ctx →
        ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ inLd ctx.RIP.toNat = true := by
      intro g f b cs' pg pf ctx here _
      rw [csU] at cs'
      have inL := old.callee [] ⟨e, 5⟩ g f b (by rw [cs, cs']; rfl) pg pf
      right
      rw [ctxRip ctx here]
      exact ldRet inL
    have calleeU : ∀ pre' k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre' ++ [k, g, f, b] →
        callPC g = 0x400020 → callPC f = 0x400fce → inLd (callPC k) = true := by
      intro pre' k g f b cs'
      rw [csU] at cs'
      exact old.callee (⟨e, 5⟩ :: pre') k g f b (by rw [cs, cs']; rfl)
    refine ⟨fun ctx here m => absurd (ctxRip ctx here ▸ m) retArm,
      fun ctx here pc => ?_, fun f member pcf => ?_,
      fun f b _ _ ctx here m => absurd (ctxRip ctx here ▸ m) retRec, phaseU, calleeU⟩
    · exfalso
      rcases pc with pc | pc <;> rw [ctxRip ctx here] at pc <;> rw [pc] at retArm
      · exact retArm fcb_arm
      · exact retArm fce_arm
    · have memS : f ∈ callStack h := by
        rw [csU] at member
        rw [cs]
        exact List.mem_cons_of_mem _ member
      have fold : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = (enterSite u).getD (siteAt h s) :=
        siteAt_snoc _ _ _
      rcases old.frame f memS pcf with load | ⟨_, at83⟩
      · exact frame_finish topU phaseU calleeU member pcf fold load
      · exact (notStop at83).elim

/-! ## The step: PID 1's own gate instruction -/

set_option maxHeartbeats 1000000 in
theorem linv_gate {h s w i u es} (inv : Invariant installed h s w) (topS : FnTop h s)
    (topU : FnTop (h ++ [⟨s, .run i, u, es⟩]) u) (old : LInv h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    LInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  have parts := parts_of_inv inv
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have okF := rowFn_of_mem mem
  have hereS : Here s (ThreadContext.capture s) := here_capture active
  have fold : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = (enterSite u).getD (siteAt h s) :=
    siteAt_snoc _ _ _
  have srcLoad : ∀ f ∈ callStack h, ArmCall f → s.RIP.toNat ≠ 0x400083 →
      siteAt h s = .load := by
    intro f member pcf not83
    rcases old.frame f member pcf with ld | ⟨_, at83⟩
    · exact ld
    · exact absurd (at83 _ hereS) not83
  have notStopOf : isRetire kind = false → s.RIP.toNat ≠ 0x400083 := fun nr e => by
    rw [retire_of_stop mem e] at nr
    cases nr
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
    have flowS := flowAt_mem (flow_of_row mem)
    have wRow := Sub.WeightsArm.sys_row_of (c := s.RIP.toNat + 2) flowS
    have lRow := sys_row_of (c := s.RIP.toNat + 2) flowS
    have offW : s.RIP.toNat ∉ Sub.WeightsArm.armPCs ++ recPCs ++ proPCs ++ Sub.WeightsArm.rwPCs :=
      wRow.1
    have offArm : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs := by
      intro ctx here
      rw [hereU ctx here]
      exact lRow.2.2.1
    have offRec : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ recPCs := by
      intro ctx here m
      rw [hereU ctx here] at m
      exact offW (Sub.WeightsArm.region_of_rec m)
    refine ⟨fun ctx here m => (offArm ctx here m).elim, fun ctx here pc => ?_,
      fun f member pcf => ?_, fun f b _ _ ctx here m => (offRec ctx here m).elim,
      fun g f b cs pg pf ctx here _ => ?_, fun pre k g f b cs => ?_⟩
    · exfalso
      rcases pc with pc | pc
      · exact offArm ctx here (pc ▸ fcb_arm)
      · exact offArm ctx here (pc ▸ fce_arm)
    · rw [csEq] at member
      rw [site_keep noMark]
      exact .inl (srcLoad f member pcf wRow.2.2.1)
    · rw [csEq] at cs
      exfalso
      rcases old.phase g f b cs pg pf _ hereS reached with tag | ld
      · exact offW (Sub.WeightsArm.region_of_pro tag.mem)
      · rw [capture_rip, lRow.1] at ld; cases ld
    · rw [csEq] at cs
      exact old.callee pre k g f b cs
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
    have rdxS : (ThreadContext.capture s).get .rdx = s.regValue .rdx := capture_get s .rdx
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
        have topEq : stackTop s = f0.continuation := (parts.liveFrames f0 member).stackTop_eq active hrsp
        have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = tail := by
          rw [callStack_snoc, holds.2, hcs]
          rfl
        have urip : u.RIP = f0.continuation := next.2.trans topEq
        obtain ⟨t, target, cflow⟩ := frame_flow inv member
        obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
        have qEq : u.RIP.toNat = callPC f0 + f0.length := by rw [urip, contEq]
        have atS := topS.selected active reached
        rw [hcs] at atS
        have tEq : t = fnOf s.RIP.toNat := Option.some.inj (target.symm.trans atS)
        have retRow : (s.RIP.toNat, Flow.ret) ∈ successors := flowAt_mem (flow_of_row mem)
        have noRetP := ret_fn_ok retRow
        rw [qEq] at ripU
        have phaseU : ∀ g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = [g, f, b] →
            callPC g = 0x400020 → callPC f = 0x400fce → ∀ ctx, Here u ctx →
            ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ inLd ctx.RIP.toNat = true := by
          intro g f b cs pg pf ctx here _
          rw [csU] at cs
          have inL := old.callee [] f0 g f b (by rw [hcs, cs]; rfl) pg pf
          right
          rw [ripU ctx here]
          exact ld_call cflow inL (tEq ▸ noRetP)
        have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
            callPC g = 0x400020 → callPC f = 0x400fce → inLd (callPC k) = true := by
          intro pre k g f b cs
          rw [csU] at cs
          exact old.callee (f0 :: pre) k g f b (by rw [hcs, cs]; rfl)
        refine ⟨fun ctx here inArm => ?_, fun ctx here pc => ?_, fun f member' pcf => ?_,
          fun f b _ _ ctx here inRec => ?_, phaseU, calleeU⟩
        · have inArm' := inArm
          rw [ripU ctx here] at inArm
          have retPC := (arm_call cflow).2 inArm
          have pc0 : ArmCall f0 := arm_ret_pc cflow retPC
          rw [site_keep (enterSite_none_here here (fun m => arm_not_marker inArm' m))]
          exact srcLoad f0 member pc0 (notStopOf rfl)
        · exfalso
          have inArm : callPC f0 + f0.length ∈ armPCs := by
            rw [← ripU ctx here]
            rcases pc with pc | pc <;> rw [pc]
            · exact fcb_arm
            · exact fce_arm
          have retPC := (arm_call cflow).2 inArm
          rcases pc with pc | pc <;> rw [ripU ctx here] at pc <;> rcases retPC with e | e <;>
            rw [e] at pc <;> cases pc
        · rw [csU] at member'
          have memS : f ∈ callStack h := by rw [hcs]; exact List.mem_cons_of_mem _ member'
          exact frame_finish topU phaseU calleeU (csU ▸ member') pcf fold
            (srcLoad f memS pcf (notStopOf rfl))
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
        have m := flowAt_mem (flow_of_row mem)
        rcases shape with rfl | rfl <;> exact m
      have newPC : callPC (⟨⟨s, .run i, u, es⟩, n⟩ : CallFrame) = s.RIP.toNat := rfl
      rw [urip] at ripU
      have phaseU : ∀ g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = [g, f, b] →
          callPC g = 0x400020 → callPC f = 0x400fce → ∀ ctx, Here u ctx →
          ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ inLd ctx.RIP.toNat = true := by
        intro g f b cs pg pf ctx here _
        rw [csU] at cs
        obtain ⟨rfl, cs'⟩ := List.cons.inj cs
        rw [newPC] at pg
        have inRec : s.RIP.toNat ∈ recPCs := by rw [pg]; decide
        have rdx4 := old.record f b cs' pf _ hereS inRec
        rw [rdxS] at rdx4
        have keep := rec_rdx inv active inRec step
        have tt : t.toNat = 0x4011a0 := by
          rw [pg, Sub.WeightsArm.phase_target] at target
          exact (Option.some.inj target).symm
        left
        left
        refine ⟨by rw [ripU ctx here, tt]; decide, ?_⟩
        rw [rdxU ctx here, keep, rdx4]
      have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
          callPC g = 0x400020 → callPC f = 0x400fce → inLd (callPC k) = true := by
        intro pre k g f b cs pg pf
        rw [csU] at cs
        cases pre with
        | nil =>
          obtain ⟨rfl, cs'⟩ := List.cons.inj cs
          rw [newPC]
          rcases old.phase g f b cs' pg pf _ hereS reached with tag | ld
          · exfalso
            have pn := List.all_eq_true.mp pro_next _ tag.mem
            rw [capture_rip, flowAt_of_mem cflow] at pn
            cases pn
          · exact ld
        | cons x pre' =>
          obtain ⟨_, cs'⟩ := List.cons.inj cs
          exact old.callee pre' k g f b cs' pg pf
      refine ⟨fun ctx here inArm => ?_, fun ctx here pc => ?_, fun f member pcf => ?_,
        fun f b cs pf ctx here _ => ?_, phaseU, calleeU⟩
      · rw [ripU ctx here] at inArm
        exact absurd inArm (arm_call cflow).1
      · exfalso
        have tArm := (arm_call cflow).1
        rcases pc with pc | pc <;> rw [ripU ctx here] at pc <;> rw [pc] at tArm
        · exact tArm fcb_arm
        · exact tArm fce_arm
      · rw [csU] at member
        rcases List.mem_cons.mp member with rfl | memS
        · have src := old.arm _ hereS (by rw [capture_rip, ← newPC]; exact armCall_arm pcf)
          exact frame_finish topU phaseU calleeU (csU ▸ member) pcf fold src
        · exact frame_finish topU phaseU calleeU (csU ▸ List.mem_cons_of_mem _ memS) pcf fold
            (srcLoad f memS pcf (notStopOf rfl))
      · rw [csU] at cs
        obtain ⟨rfl, _⟩ := List.cons.inj cs
        rw [newPC] at pf
        have rdx4 := old.armRdx _ hereS (.inr pf)
        rw [rdxS] at rdx4
        have keep := fce_rdx inv active (pc_eq' pf) step
        rw [rdxU ctx here, keep, rdx4]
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
      have offArm : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs := by
        intro ctx here m
        have ne := arm_fn_not_stop m
        rw [ripU ctx here, fnU] at ne
        exact ne rfl
      have offRec : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ recPCs := by
        intro ctx here m
        have ok := List.all_eq_true.mp Sub.WeightsArm.region_not_stop _ (Sub.WeightsArm.region_of_rec m)
        rw [ripU ctx here, fnU] at ok
        cases ok
      refine ⟨fun ctx here m => (offArm ctx here m).elim, fun ctx here pc => ?_,
        fun f member _ => ?_, fun f b cs => ?_, fun g f b cs => ?_, fun pre k g f b cs => ?_⟩
      · exfalso
        rcases pc with pc | pc
        · exact offArm ctx here (pc ▸ fcb_arm)
        · exact offArm ctx here (pc ▸ fce_arm)
      · rw [csU] at member; cases member
      · rw [csU] at cs; cases cs
      · rw [csU] at cs; cases cs
      · rw [csU] at cs
        exact absurd cs.symm (by simp)
    | keep | add _ | setConst _ | fromR12 =>
      have csU : callStack (h ++ [⟨s, .run i, u, es⟩]) = callStack h := by
        rw [callStack_snoc, holds.2]
        rfl
      obtain ⟨ts, inS, qmem⟩ := next_mem parts.stack.toSS active mem next okF
      have notStop : s.RIP.toNat ≠ 0x400083 := notStopOf rfl
      have phaseU : ∀ g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = [g, f, b] →
          callPC g = 0x400020 → callPC f = 0x400fce → ∀ ctx, Here u ctx →
          ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ inLd ctx.RIP.toNat = true := by
        intro g f b cs pg pf ctx here _
        rw [csU] at cs
        rw [hereU here]
        rcases old.phase g f b cs pg pf _ hereS reached with tag | ld
        · rcases pro_step inv active tag step with t | q
          · exact .inl t
          · exact .inr (by rw [capture_rip, q]; exact ld_entry)
        · exact .inr (ld_next inS qmem ld)
      have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
          callPC g = 0x400020 → callPC f = 0x400fce → inLd (callPC k) = true := by
        intro pre k g f b cs
        rw [csU] at cs
        exact old.callee pre k g f b cs
      refine ⟨fun ctx here inArm => ?_, fun ctx here pc => ?_, fun f member pcf => ?_,
        fun f b cs pf ctx here inRec => ?_, phaseU, calleeU⟩
      · rw [site_keep (enterSite_none_here here (fun m => arm_not_marker inArm m))]
        rw [ripU ctx here] at inArm
        rcases (arm_next inS qmem).1 inArm with fb8 | pArm
        · exact siteAt_of_enter (enterSite_load active (pc_eq' fb8))
        · exact old.arm _ hereS pArm
      · rw [rdxU ctx here]
        rw [ripU ctx here] at pc
        rcases pc with pc | pc
        · exact fc6_rdx inv active (pc_eq' ((arm_next inS qmem).2.1 pc)) step
        · have pb := (arm_next inS qmem).2.2 pc
          have rdx4 := old.armRdx _ hereS (.inl pb)
          rw [rdxS] at rdx4
          rw [fcb_rdx inv active (pc_eq' pb) step, rdx4]
      · have memS : f ∈ callStack h := by rw [← csU]; exact member
        exact frame_finish topU phaseU calleeU member pcf fold (srcLoad f memS pcf notStop)
      · rw [csU] at cs
        rw [rdxU ctx here]
        rw [ripU ctx here] at inRec
        have pr := rec_next inS qmem inRec
        have rdx4 := old.record f b cs pf _ hereS pr
        rw [rdxS] at rdx4
        rw [rec_rdx inv active pr step, rdx4]

/-! ## Boot, the induction, and the theorem -/

theorem linv_boot {b s} (loaded : sBoot installed gateElf b = some s) : LInv [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  have ripS : ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400000 := fun ctx here => by
    rw [here_selected sel here, capture_rip, bm.entry]
    rfl
  have cs0 : callStack ([] : List Edge) = [] := rfl
  refine ⟨fun ctx here m => absurd (ripS ctx here ▸ m) (by decide), fun ctx here pc => ?_,
    fun f member _ => (by rw [cs0] at member; cases member),
    fun f b cs => (by rw [cs0] at cs; cases cs),
    fun g f b cs => (by rw [cs0] at cs; cases cs), fun pre k g f b cs => ?_⟩
  · rcases pc with pc | pc <;> rw [ripS ctx here] at pc <;> exact absurd pc (by decide)
  · rw [cs0] at cs
    exact absurd cs.symm (by simp)

theorem linv_step {hist src d s es v w} (prior : Invariant installed hist src v)
    (inv : Invariant installed (hist ++ [⟨src, d, s, es⟩]) s w) (old : LInv hist src)
    (step : Engine.step P src d = .next s es) : LInv (hist ++ [⟨src, d, s, es⟩]) s := by
  have topS := fnTop_of_parts prior (parts_of_inv prior) (past_of_inv prior)
  have topU := fnTop_of_parts inv (parts_of_inv inv) (past_of_inv inv)
  by_cases own : ∃ i, d = .run i ∧ Control.selected src
  · obtain ⟨i, rfl, active⟩ := own
    rcases prior.endpoint.refined.machine.control active with gate | liveC
    · exact linv_gate prior topS topU old active gate step
    · exact linv_crypto prior topU old liveC active step
  · exact linv_nonOwn prior (parts_of_inv prior).machine topU old step
      (fun i hd sel => own ⟨i, hd, sel⟩)

theorem linv_of_inv {h s w} (inv : Invariant installed h s w) : LInv h s := by
  have key : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → LInv h s := by
    intro n
    induction n with
    | zero =>
      intro h s w len inv
      cases hreach : inv.reached with
      | boot _ loaded => exact linv_boot loaded
      | snoc => simp at len
    | succ n ih =>
      intro h s w len inv
      cases hreach : inv.reached with
      | boot _ loaded => exact linv_boot loaded
      | @snoc hist src d _ es _ step =>
        have short : hist.length ≤ n := by simp at len; omega
        obtain ⟨v, arch⟩ := inv.prefix hist.length ⟨src, d, s, es⟩ (by simp)
        have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
        exact linv_step prior inv (ih short prior) step
  exact key h.length (Nat.le_refl _) inv

/-- At `0x400fdc`, the creating open's CALL, the site is `.load`. -/
theorem loadArmSite : ∀ {h s w}, Invariant installed h s w → Control.selected s →
    s.RIP = 0x400fdc → siteAt h s = .load := by
  intro h s w inv sel pc
  exact (linv_of_inv inv).arm _ (here_capture sel) (by rw [capture_rip, pc]; decide)

end Pid1Entries.LoadArm
end ProvableZdr.Gate.Proof
