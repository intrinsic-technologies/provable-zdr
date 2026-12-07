import ProvableZdr.Gate.Proof.Sub.WeightsArm.Walk

/-! # `WeightsArmSite`: the site after the WEIGHTS arm

At `0x400e2a`, the last instruction of the WEIGHTS arm, the site is `.weights`.

The arm `0x400daf .. 0x400e2a` is entered from its marker `0x400da8`, or by the RET to `0x400dc3`
of its CALL `0x400dbe`. While that CALL's frame is live, PID 1 runs `record_phase` and, from its
CALL `0x400020`, `gate_phase` with `edx = 3`, which dispatches to the WEIGHTS handler: from there
it stays in `rwPCs` and its callees. None of these PCs is a site marker. The only marker PID 1
can reach under the frame is `gate_stop` (`0x400083`), through a panic, and the step from there
retires the stack, so no RET reaches `0x400dc3` afterwards.

`WInv` carries this as a forward invariant over the history:
* `arm`: at an arm PC the site is `.weights`;
* `armRdx`: `rdx = 3` at `0x400dbb` and `0x400dbe`;
* `frame`: while the CALL `0x400dbe` is live the site is `.weights`, or `.cleanup` with PID 1 at
  `0x400083`;
* `record`: in `record_phase` called from `0x400dbe`, up to its CALL, `rdx = 3`;
* `phase`: in `gate_phase` called from there, PID 1 is on the dispatch with its facts (`PTag`) or
  in `rwPCs`;
* `callee`: the frames above that `gate_phase` frame start at CALLs in `rwPCs`.

`marker_stop` reads the stack below a marker off `FnTop` (`Sub.Kept`): under the frame of
`0x400dbe`, a marker in `gate_main` has the wrong stack, one in `gate_phase` contradicts `phase`
and one in `gcm_seal` (called only from `0x403af3`) contradicts `callee`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.WeightsArm

open Sub.Kept
open Sub.Pid1Stack (callPC)
open LinuxUser.Machine (ThreadContext)

/-- The forward invariant behind `WeightsArmSite`. -/
structure WInv (h : List Edge) (s : KernelState) : Prop where
  arm : ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ armPCs → siteAt h s = .weights
  armRdx : ∀ ctx, Here s ctx → (ctx.RIP.toNat = 0x400dbb ∨ ctx.RIP.toNat = 0x400dbe) →
    ctx.get .rdx = 3
  frame : ∀ f ∈ callStack h, callPC f = 0x400dbe →
    siteAt h s = .weights ∨ (siteAt h s = .cleanup ∧ ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400083)
  record : ∀ f b, callStack h = [f, b] → callPC f = 0x400dbe →
    ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ recPCs → ctx.get .rdx = 3
  phase : ∀ g f b, callStack h = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400dbe →
    ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ rwPCs
  callee : ∀ pre k g f b, callStack h = pre ++ [k, g, f, b] → callPC g = 0x400020 →
    callPC f = 0x400dbe → callPC k ∈ rwPCs

/-! ## Contexts and sites -/

theorem here_selected {u : KernelState} {ctx : ThreadContext} (sel : Control.selected u)
    (here : Here u ctx) : ctx = ThreadContext.capture u := by
  rcases here with shown | ⟨task, entry, found, carries, rfl⟩
  · exact (Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)).symm
  · exact (Sub.Pid1Stack.noCarries_of_selected sel found carries).elim

theorem here_capture {u : KernelState} (sel : Control.selected u) :
    Here u (ThreadContext.capture u) :=
  .inl (Control.activeContext sel.1 sel.2)

theorem enterSite_none_here {u : KernelState} {ctx : ThreadContext} (here : Here u ctx)
    (off : ctx.RIP.toNat ∉ markerPCs) : enterSite u = none := by
  cases mark : enterSite u with
  | none => rfl
  | some x =>
    obtain ⟨sel, m⟩ := enterSite_selected mark
    rw [here_selected sel here] at off
    exact absurd m off

theorem enterSite_stop {u : KernelState} (sel : Control.selected u) (pc : u.RIP.toNat = 0x400083) :
    enterSite u = some .cleanup := by
  simp [enterSite, sel.1, sel.2, pc, ReleasePC.failHeaders]

theorem site_keep {h : List Edge} {s : KernelState} {d u es} (none : enterSite u = none) :
    siteAt (h ++ [⟨s, d, u, es⟩]) u = siteAt h s := by
  rw [siteAt_snoc, none]
  rfl

theorem region_of_arm {pc : Nat} (mem : pc ∈ armPCs) : pc ∈ armPCs ++ recPCs ++ proPCs ++ rwPCs := by
  simp [mem]

theorem region_of_rec {pc : Nat} (mem : pc ∈ recPCs) : pc ∈ armPCs ++ recPCs ++ proPCs ++ rwPCs := by
  simp [mem]

theorem region_of_pro {pc : Nat} (mem : pc ∈ proPCs) : pc ∈ armPCs ++ recPCs ++ proPCs ++ rwPCs := by
  simp [mem]

theorem region_of_rw {pc : Nat} (mem : pc ∈ rwPCs) : pc ∈ armPCs ++ recPCs ++ proPCs ++ rwPCs := by
  simp [mem]

theorem reached_of_region {pc : Nat} (mem : pc ∈ armPCs ++ recPCs ++ proPCs ++ rwPCs) :
    ReleasePC.reached pc = true :=
  List.all_eq_true.mp region_reached pc mem

theorem dbb_arm : 0x400dbb ∈ armPCs := by decide
theorem dbe_arm : 0x400dbe ∈ armPCs := by decide

/-! ## The only marker under the frame of `0x400dbe` -/

/-- Under the frame of the CALL `0x400dbe`, the only site marker PID 1 reaches is `0x400083`. -/
theorem marker_stop {h : List Edge} {U : KernelState} {x : Site} (top : FnTop h U)
    (phase : ∀ g f b, callStack h = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400dbe →
      ∀ ctx, Here U ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ rwPCs)
    (callee : ∀ pre k g f b, callStack h = pre ++ [k, g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400dbe → callPC k ∈ rwPCs)
    (mark : enterSite U = some x) {f : CallFrame} (member : f ∈ callStack h)
    (pcf : callPC f = 0x400dbe) : U.RIP.toNat = 0x400083 := by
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
      rw [pca] at pcf
      exact absurd pcf (by decide)
    · rw [e] at at_
      obtain ⟨g, a, b, cs, pg, _, pb⟩ := stack_phase at_ top.linked
      have fa : f = a := by
        rw [cs] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · rw [pg] at pcf; exact absurd pcf (by decide)
        · rfl
        · rw [pb] at pcf; exact absurd pcf (by decide)
      subst fa
      rcases phase g f b cs pg pcf _ (here_capture sel) reached with tag | rw
      · exact not_marker_of_region (region_of_pro tag.mem) mm
      · exact not_marker_of_region (region_of_rw rw) mm
    · rw [e] at at_
      obtain ⟨k, g, a, b, cs, pk, pg, _, pb⟩ := stack_seal at_ top.linked
      have fa : f = a := by
        rw [cs] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        · rw [pk] at pcf; exact absurd pcf (by decide)
        · rw [pg] at pcf; exact absurd pcf (by decide)
        · rfl
        · rw [pb] at pcf; exact absurd pcf (by decide)
      subst fa
      have inRw := callee [] k g f b (by simpa using cs) pg pcf
      rw [pk] at inRw
      exact absurd inRw (by decide)
  · exact stop

/-- After a step from a source at site `.weights`, with the frame of `0x400dbe` still live. -/
theorem frame_finish {h' : List Edge} {u : KernelState} {site : Site} (top : FnTop h' u)
    (phase : ∀ g f b, callStack h' = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400dbe →
      ∀ ctx, Here u ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ rwPCs)
    (callee : ∀ pre k g f b, callStack h' = pre ++ [k, g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400dbe → callPC k ∈ rwPCs)
    {f : CallFrame} (member : f ∈ callStack h') (pcf : callPC f = 0x400dbe)
    (fold : siteAt h' u = (enterSite u).getD site) (was : site = .weights) :
    siteAt h' u = .weights ∨ (siteAt h' u = .cleanup ∧ ∀ ctx, Here u ctx → ctx.RIP.toNat = 0x400083) := by
  cases mark : enterSite u with
  | none => left; rw [fold, mark, was]; rfl
  | some x =>
    have stop := marker_stop top phase callee mark member pcf
    have sel := (enterSite_selected mark).1
    right
    refine ⟨?_, fun ctx here => by rw [here_selected sel here]; exact stop⟩
    rw [fold, enterSite_stop sel stop]
    rfl

/-! ## Census helpers -/

theorem not_mem_of_contains {l : List Nat} {x : Nat} (h : l.contains x = false) : x ∉ l :=
  fun m => by rw [List.contains_iff_mem.mpr m] at h; cases h

/-- A row that neither calls nor returns: its successor is one of its measured successors. -/
theorem next_mem {h s u} {se : StackEffect} {np : NextPC} (ss : StackAndSwitch h s)
    (active : Control.selected s) (mem : (s.RIP, StepKind.ord se np) ∈ All.allEntries)
    (next : np.Holds s u) (ok : nextFn s.RIP.toNat np = true) :
    ∃ ts, (s.RIP.toNat, Flow.next ts) ∈ successors ∧ u.RIP.toNat ∈ ts := by
  have flow := flow_of_row mem
  have inS := flowAt_mem flow
  cases np with
  | fall n => exact ⟨_, inS, by rw [next.1]; simp⟩
  | branch tg fo =>
    obtain ⟨_, _, _, _, dest⟩ := next
    refine ⟨_, inS, ?_⟩
    rcases dest with d | ⟨f, same, d, _⟩
    · rw [d]; simp
    · subst same; rw [d]; simp
  | rep fl =>
    refine ⟨_, inS, ?_⟩
    rcases next.2.2.2 with d | d
    · rw [d]; simp
    · rw [d]; simp
  | switch j =>
    obtain ⟨hripJ, hbound⟩ := next
    have hlt : (j.index s).toNat < j.count := ss.switch.bound active j hripJ
    refine ⟨_, inS, ?_⟩
    rw [(hbound hlt).1]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr hlt, rfl⟩
  | callDirect _ | callIndirect _ | ret => cases ok

theorem arm_entry_of {pc : Nat} {ts : List Nat} (mem : (pc, Flow.next ts) ∈ successors) :
    armEntryOk (pc, .next ts) = true :=
  List.all_eq_true.mp arm_entry _ mem

theorem rec_entry_of {pc : Nat} {fl : Flow} (mem : (pc, fl) ∈ successors) :
    recEntryOk (pc, fl) = true :=
  List.all_eq_true.mp rec_entry _ mem

theorem sys_row_of {pc c : Nat} (mem : (pc, Flow.syscall c) ∈ successors) :
    pc ∉ regionPCs ∧ c ∉ regionPCs ∧ pc ≠ 0x400083 ∧ c ≠ 0x400083 := by
  have ok := List.all_eq_true.mp sys_rows _ mem
  simp only [sysRowOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at ok
  exact ⟨not_mem_of_contains ok.1.1.1, not_mem_of_contains ok.1.1.2, ok.1.2, ok.2⟩

theorem sys_cov_of {pc nr : Nat} (mem : (pc, nr) ∈ Coverage.syscallRows) :
    pc ∉ regionPCs ∧ pc + 2 ∉ regionPCs ∧ pc ≠ 0x400083 := by
  have ok := List.all_eq_true.mp sys_coverage _ mem
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at ok
  exact ⟨not_mem_of_contains ok.1.1, not_mem_of_contains ok.1.2, ok.2⟩

theorem regionPCs_def : regionPCs = armPCs ++ recPCs ++ proPCs ++ rwPCs := rfl

/-- The census row at `0x400083` is the retire. -/
theorem retire_of_stop {pc : BitVec 64} {k : StepKind} (mem : (pc, k) ∈ All.allEntries)
    (stop : pc.toNat = 0x400083) : isRetire k = true := by
  have ok := List.all_eq_true.mp stop_retires _ mem
  simpa [stop] using ok

/-! ## The step: an edge that is not PID 1's own instruction -/

/-- PID 1's contexts after an edge that is not its own instruction: contexts before it, or the
completion of a carried call at the continuation of its SYSCALL. -/
theorem here_nonOwn {s u : KernelState} (mi : MachineInv s) (frame : NonPid1Frame s u)
    {ctx : ThreadContext} (here : Here u ctx) :
    Here s ctx ∨ ∃ (sctx : ThreadContext) (nr : Nat), Here s sctx ∧
      (sctx.RIP.toNat, nr) ∈ Coverage.syscallRows ∧ ctx.RIP.toNat = sctx.RIP.toNat + 2 := by
  rcases here with shown | ⟨task, entry, found, carries, rfl⟩
  · rcases frame.visible ctx shown with prev | ⟨oldT, entry, v, was, carries, rfl⟩
    · exact .inl (.inl prev)
    · obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi was carries
      obtain ⟨_, small, _⟩ := syscall_fn regs.row
      have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
        change entry.returnPoint.rip - (2 : BitVec 64) = pc
        rw [rip]
        exact BitVec.add_sub_cancel _ _
      have back : (entry.complete v).RIP.toNat = pc.toNat + 2 := by
        rw [Census.syscallComplete_rip, rip]
        exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)
      refine .inr ⟨Pid1Prov.savedIssueContext entry, (Engine.syscallNumber entry.context).toNat,
        .inr ⟨oldT, entry, was, carries, rfl⟩, ?_, ?_⟩
      · rw [issue]; exact regs.row
      · rw [back, issue]
  · obtain ⟨oldT, was, c⟩ := frame.carries task entry found carries
    exact .inl (.inr ⟨oldT, entry, was, c, rfl⟩)

theorem winv_nonOwn {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (topU : FnTop (h ++ [⟨s, d, u, es⟩]) u) (old : WInv h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    WInv (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have csEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]
    rfl
  have back := fun {ctx} (here : Here u ctx) => here_nonOwn mi frame here
  have phaseU : ∀ g f b, callStack (h ++ [⟨s, d, u, es⟩]) = [g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400dbe → ∀ ctx, Here u ctx → ReleasePC.reached ctx.RIP.toNat = true →
      PTag ctx ∨ ctx.RIP.toNat ∈ rwPCs := by
    intro g f b cs pg pf ctx here reached
    rw [csEq] at cs
    rcases back here with prev | ⟨sctx, nr, hs, row, _⟩
    · exact old.phase g f b cs pg pf ctx prev reached
    · obtain ⟨reachedS, _, _⟩ := syscall_fn (pc := sctx.RIP) row
      exfalso
      have off := (sys_cov_of row).1
      rw [regionPCs_def] at off
      rcases old.phase g f b cs pg pf sctx hs reachedS with tag | rw
      · exact off (region_of_pro tag.mem)
      · exact off (region_of_rw rw)
  have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, d, u, es⟩]) = pre ++ [k, g, f, b] →
      callPC g = 0x400020 → callPC f = 0x400dbe → callPC k ∈ rwPCs := by
    intro pre k g f b cs
    rw [csEq] at cs
    exact old.callee pre k g f b cs
  refine ⟨?_, ?_, ?_, ?_, phaseU, calleeU⟩
  · intro ctx here inArm
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · rw [site_keep (enterSite_none_here here
        (fun m => not_marker_of_region (region_of_arm inArm) m))]
      exact old.arm ctx prev inArm
    · exfalso
      have off := (sys_cov_of row).2.1
      rw [regionPCs_def, ← rip] at off
      exact off (region_of_arm inArm)
  · intro ctx here pc
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · exact old.armRdx ctx prev pc
    · exfalso
      have off := (sys_cov_of row).2.1
      rw [regionPCs_def, ← rip] at off
      rcases pc with pc | pc <;> rw [pc] at off
      · exact off (region_of_arm dbb_arm)
      · exact off (region_of_arm dbe_arm)
  · intro f member pcf
    have memS : f ∈ callStack h := by rw [← csEq]; exact member
    have fold : siteAt (h ++ [⟨s, d, u, es⟩]) u = (enterSite u).getD (siteAt h s) := siteAt_snoc _ _ _
    rcases old.frame f memS pcf with weights | ⟨cleanup, at83⟩
    · exact frame_finish topU phaseU calleeU member pcf fold weights
    · have allU : ∀ ctx, Here u ctx → ctx.RIP.toNat = 0x400083 := by
        intro ctx here
        rcases back here with prev | ⟨sctx, nr, hs, row, _⟩
        · exact at83 ctx prev
        · exact absurd (at83 sctx hs) (sys_cov_of row).2.2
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
      have off := (sys_cov_of row).2.1
      rw [regionPCs_def, ← rip] at off
      exact off (region_of_rec inRec)

/-! ## The step: a crypto instruction of PID 1 -/

theorem winv_crypto {h s w i u es} (inv : Invariant installed h s w)
    (topU : FnTop (h ++ [⟨s, .run i, u, es⟩]) u) (old : WInv h s)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    WInv (h ++ [⟨s, .run i, u, es⟩]) u := by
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
    have offRegion : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ rwPCs := by
      intro ctx here m
      have r := unreached ctx here
      rw [reached_of_region m] at r
      cases r
    refine ⟨fun ctx here m => (offRegion ctx here (region_of_arm m)).elim,
      fun ctx here pc => ?_, fun f member pcf => ?_,
      fun f b cs _ ctx here m => (offRegion ctx here (region_of_rec m)).elim,
      fun g f b _ _ _ ctx here r => ?_, fun pre k g f b cs => ?_⟩
    · exfalso
      rcases pc with pc | pc
      · exact offRegion ctx here (region_of_arm (pc ▸ dbb_arm))
      · exact offRegion ctx here (region_of_arm (pc ▸ dbe_arm))
    · rw [csEq] at member
      rw [site_keep noMark]
      rcases old.frame f member pcf with weights | ⟨_, at83⟩
      · exact .inl weights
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
    have ok := List.all_eq_true.mp crypto_calls _ call.call
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
    obtain ⟨⟨⟨notArm, notRec⟩, rwRet⟩, not83⟩ := ok
    have ctxRip : ∀ ctx, Here u ctx → ctx.RIP.toNat = ret := by
      intro ctx here
      rw [hereU here, capture_rip, uN]
    have retArm : ret ∉ armPCs := not_mem_of_contains notArm
    have retRec : ret ∉ recPCs := not_mem_of_contains notRec
    have phaseU : ∀ g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = [g, f, b] →
        callPC g = 0x400020 → callPC f = 0x400dbe → ∀ ctx, Here u ctx →
        ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ rwPCs := by
      intro g f b cs' pg pf ctx here _
      rw [csU] at cs'
      have inRw := old.callee [] ⟨e, 5⟩ g f b (by rw [cs, cs']; rfl) pg pf
      have ret' : rwPCs.contains ret = true := by
        rcases rwRet with no | yes
        · exact absurd inRw (not_mem_of_contains no)
        · exact yes
      right
      rw [ctxRip ctx here]
      exact List.contains_iff_mem.mp ret'
    have calleeU : ∀ pre' k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre' ++ [k, g, f, b] →
        callPC g = 0x400020 → callPC f = 0x400dbe → callPC k ∈ rwPCs := by
      intro pre' k g f b cs'
      rw [csU] at cs'
      exact old.callee (⟨e, 5⟩ :: pre') k g f b (by rw [cs, cs']; rfl)
    refine ⟨fun ctx here m => absurd (ctxRip ctx here ▸ m) retArm,
      fun ctx here pc => ?_, fun f member pcf => ?_,
      fun f b _ _ ctx here m => absurd (ctxRip ctx here ▸ m) retRec, phaseU, calleeU⟩
    · exfalso
      rcases pc with pc | pc <;> rw [ctxRip ctx here] at pc <;> rw [pc] at retArm
      · exact retArm dbb_arm
      · exact retArm dbe_arm
    · have memS : f ∈ callStack h := by
        rw [csU] at member
        rw [cs]
        exact List.mem_cons_of_mem _ member
      have fold : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = (enterSite u).getD (siteAt h s) :=
        siteAt_snoc _ _ _
      rcases old.frame f memS pcf with weights | ⟨_, at83⟩
      · exact frame_finish topU phaseU calleeU member pcf fold weights
      · exact (notStop at83).elim

end Sub.WeightsArm
end ProvableZdr.Gate.Proof
