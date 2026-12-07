import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.ReqArmWalk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.StartOrigin

/-! # `RequestWindowSite` (O1): the site in the REQ/END arm

At `0x400eaf`, the `je` before the launch header, the site is `.request` or `.finish`.

The arm `0x400e90 .. 0x400eaf` is entered from its marker `0x400e89`, or by the RET to `0x400ea2`
of its CALL `0x400e9d`. While that CALL's frame is live, PID 1 runs `record_phase` and, from its
CALL `0x400020`, `gate_phase` with `edx` the frame kind (2 or 6), which dispatches to the REQ/END
handler `0x4011c7`: from there it stays in `reqPCs` and its callees. None of these PCs is a site
marker. The only marker PID 1 can reach under the frame is `gate_stop` (`0x400083`), through a
panic, and the step from there retires the stack, so no RET reaches `0x400ea2` afterwards.

The kind is known at the marker only without a child (`r12_at_request_solo`). With a child, PID 1
cannot enter `gate_phase` (`0x4011a0` is outside the child window), and the child stays while PID
1 is visible, so the kind clauses are carried under "no child".

`RInv` is the forward invariant (method of `Sub.WeightsArm.WInv`):
* `arm`: at an arm PC the site is `.request` or `.finish`;
* `armKind`, `armRdx`: without a child, the kind in `r12d` at `0x400e90`, `0x400e97` and in `rdx`
  at `0x400e9a`, `0x400e9d`;
* `frame`: while the CALL `0x400e9d` is live the site is `.request` or `.finish`, or `.cleanup`
  with PID 1 at `0x400083`;
* `record`: in `record_phase` called from `0x400e9d`, up to its CALL, without a child, the kind in
  `rdx`;
* `phase`: in `gate_phase` called from there, PID 1 is on the dispatch with its facts (`PTag`) or
  in `reqPCs`;
* `callee`: the frames above that `gate_phase` frame start at CALLs in `reqPCs`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.Pid1OpenSites.Launch.ReqArm

open Sub.Kept Receive
open Sub.Pid1Stack (callPC)
open LinuxUser.Machine (ThreadContext)

/-- The REQ/END sites. -/
def ReqFin (x : Site) : Prop := x = .request ∨ x = .finish

/-- The forward invariant behind `RequestWindowSite`. -/
structure RInv (h : List Edge) (s : KernelState) : Prop where
  arm : ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ armPCs → ReqFin (siteAt h s)
  armKind : ∀ ctx, Here s ctx → (ctx.RIP.toNat = 0x400e90 ∨ ctx.RIP.toNat = 0x400e97) →
    outstandingChild h = none → Kind32 ((ctx.get .r12).setWidth 32)
  armRdx : ∀ ctx, Here s ctx → (ctx.RIP.toNat = 0x400e9a ∨ ctx.RIP.toNat = 0x400e9d) →
    outstandingChild h = none → Kind64 (ctx.get .rdx)
  frame : ∀ f ∈ callStack h, callPC f = 0x400e9d →
    ReqFin (siteAt h s) ∨ (siteAt h s = .cleanup ∧ ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400083)
  record : ∀ f b, callStack h = [f, b] → callPC f = 0x400e9d →
    ∀ ctx, Here s ctx → ctx.RIP.toNat ∈ recPCs → outstandingChild h = none → Kind64 (ctx.get .rdx)
  phase : ∀ g f b, callStack h = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400e9d →
    ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ reqPCs
  callee : ∀ pre k g f b, callStack h = pre ++ [k, g, f, b] → callPC g = 0x400020 →
    callPC f = 0x400e9d → callPC k ∈ reqPCs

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

theorem reqFin_marker {h : List Edge} {s : KernelState} (sel : Control.selected s)
    (pc : s.RIP.toNat = 0x400e89) : ReqFin (siteAt h s) := by
  rw [siteAt_of_enter (enterSite_reqEnd sel pc)]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem e90_arm : 0x400e90 ∈ armPCs := by decide
theorem e97_arm : 0x400e97 ∈ armPCs := by decide
theorem e9a_arm : 0x400e9a ∈ armPCs := by decide
theorem e9d_arm : 0x400e9d ∈ armPCs := by decide

theorem kind_arm {pc : Nat} (h : pc = 0x400e90 ∨ pc = 0x400e97) : pc ∈ armPCs := by
  rcases h with rfl | rfl
  · exact e90_arm
  · exact e97_arm

theorem rdx_arm {pc : Nat} (h : pc = 0x400e9a ∨ pc = 0x400e9d) : pc ∈ armPCs := by
  rcases h with rfl | rfl
  · exact e9a_arm
  · exact e9d_arm

/-! ## The only marker under the frame of `0x400e9d` -/

/-- Under the frame of the CALL `0x400e9d`, the only site marker PID 1 reaches is `0x400083`. -/
theorem marker_stop {h : List Edge} {U : KernelState} {x : Site} (top : FnTop h U)
    (phase : ∀ g f b, callStack h = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400e9d →
      ∀ ctx, Here U ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ reqPCs)
    (callee : ∀ pre k g f b, callStack h = pre ++ [k, g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400e9d → callPC k ∈ reqPCs)
    (mark : enterSite U = some x) {f : CallFrame} (member : f ∈ callStack h)
    (pcf : callPC f = 0x400e9d) : U.RIP.toNat = 0x400083 := by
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
      rcases phase g f b cs pg pcf _ (here_capture sel) reached with tag | rq
      · exact not_marker_of_region (region_of_pro tag.mem) mm
      · exact not_marker_of_region (region_of_req rq) mm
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
      have inReq := callee [] k g f b (by simpa using cs) pg pcf
      rw [pk] at inReq
      exact absurd inReq (by decide)
  · exact stop

/-- After a step from a source at a REQ/END site, with the frame of `0x400e9d` still live. -/
theorem frame_finish {h' : List Edge} {u : KernelState} {site : Site} (top : FnTop h' u)
    (phase : ∀ g f b, callStack h' = [g, f, b] → callPC g = 0x400020 → callPC f = 0x400e9d →
      ∀ ctx, Here u ctx → ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ reqPCs)
    (callee : ∀ pre k g f b, callStack h' = pre ++ [k, g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400e9d → callPC k ∈ reqPCs)
    {f : CallFrame} (member : f ∈ callStack h') (pcf : callPC f = 0x400e9d)
    (fold : siteAt h' u = (enterSite u).getD site) (was : ReqFin site) :
    ReqFin (siteAt h' u) ∨ (siteAt h' u = .cleanup ∧ ∀ ctx, Here u ctx → ctx.RIP.toNat = 0x400083) := by
  cases mark : enterSite u with
  | none => left; rw [fold, mark]; exact was
  | some x =>
    have stop := marker_stop top phase callee mark member pcf
    have sel := (enterSite_selected mark).1
    right
    refine ⟨?_, fun ctx here => by rw [here_selected sel here]; exact stop⟩
    rw [fold, enterSite_stop sel stop]
    rfl

/-! ## Census helpers -/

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

/-- A context of PID 1 in the regions is visible, not a carried call. -/
theorem here_visible {s : KernelState} (mi : MachineInv s) {ctx : ThreadContext} (here : Here s ctx)
    (inR : ctx.RIP.toNat ∈ armPCs ++ recPCs ++ proPCs ++ reqPCs) :
    Control.scrubContext s = some ctx := by
  rcases here with shown | ⟨task, entry, found, carries, rfl⟩
  · exact shown
  · obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
    have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
      change entry.returnPoint.rip - (2 : BitVec 64) = pc
      rw [rip]
      exact BitVec.add_sub_cancel _ _
    have off := (sys_cov_of regs.row).1
    rw [regionPCs_def, ← issue] at off
    exact (off inR).elim

/-- While PID 1 is visible in the regions, an edge keeps the outstanding child. -/
theorem child_keep {h : List Edge} {s : KernelState} {d u es} (mi : MachineInv s)
    {ctx : ThreadContext} (here : Here s ctx) (inR : ctx.RIP.toNat ∈ armPCs ++ recPCs ++ proPCs ++ reqPCs) :
    outstandingChild (h ++ [⟨s, d, u, es⟩]) = outstandingChild h :=
  outstanding_visible_suffix (fun e mem => by
    rw [List.mem_singleton] at mem
    subst mem
    exact ⟨_, ctx, here_visible mi here inR, rfl⟩)

theorem rinv_nonOwn {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (topU : FnTop (h ++ [⟨s, d, u, es⟩]) u) (old : RInv h s)
    (step : Engine.step P s d = .next u es) (notOwn : ∀ i, d = .run i → ¬Control.selected s) :
    RInv (h ++ [⟨s, d, u, es⟩]) u := by
  obtain ⟨frame, keep⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv mi step notOwn
  have csEq : callStack (h ++ [⟨s, d, u, es⟩]) = callStack h := by
    rw [callStack_snoc, keep]
    rfl
  have back := fun {ctx} (here : Here u ctx) => here_nonOwn mi frame here
  have phaseU : ∀ g f b, callStack (h ++ [⟨s, d, u, es⟩]) = [g, f, b] → callPC g = 0x400020 →
      callPC f = 0x400e9d → ∀ ctx, Here u ctx → ReleasePC.reached ctx.RIP.toNat = true →
      PTag ctx ∨ ctx.RIP.toNat ∈ reqPCs := by
    intro g f b cs pg pf ctx here reached
    rw [csEq] at cs
    rcases back here with prev | ⟨sctx, nr, hs, row, _⟩
    · exact old.phase g f b cs pg pf ctx prev reached
    · obtain ⟨reachedS, _, _⟩ := syscall_fn (pc := sctx.RIP) row
      exfalso
      have off := (sys_cov_of row).1
      rw [regionPCs_def] at off
      rcases old.phase g f b cs pg pf sctx hs reachedS with tag | rq
      · exact off (region_of_pro tag.mem)
      · exact off (region_of_req rq)
  have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, d, u, es⟩]) = pre ++ [k, g, f, b] →
      callPC g = 0x400020 → callPC f = 0x400e9d → callPC k ∈ reqPCs := by
    intro pre k g f b cs
    rw [csEq] at cs
    exact old.callee pre k g f b cs
  have syscallOff : ∀ {ctx : ThreadContext} {sctx : ThreadContext} {nr : Nat},
      (sctx.RIP.toNat, nr) ∈ Coverage.syscallRows → ctx.RIP.toNat = sctx.RIP.toNat + 2 →
      ctx.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ reqPCs := by
    intro ctx sctx nr row rip
    have off := (sys_cov_of row).2.1
    rw [regionPCs_def, ← rip] at off
    exact off
  refine ⟨?_, ?_, ?_, ?_, ?_, phaseU, calleeU⟩
  · intro ctx here inArm
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · rw [site_keep (enterSite_none_here here
        (fun m => not_marker_of_region (region_of_arm inArm) m))]
      exact old.arm ctx prev inArm
    · exact (syscallOff row rip (region_of_arm inArm)).elim
  · intro ctx here pc noChild
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · have inR := region_of_arm (kind_arm pc)
      rw [child_keep mi prev inR] at noChild
      exact old.armKind ctx prev pc noChild
    · exact (syscallOff row rip (region_of_arm (kind_arm pc))).elim
  · intro ctx here pc noChild
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · have inR := region_of_arm (rdx_arm pc)
      rw [child_keep mi prev inR] at noChild
      exact old.armRdx ctx prev pc noChild
    · exact (syscallOff row rip (region_of_arm (rdx_arm pc))).elim
  · intro f member pcf
    have memS : f ∈ callStack h := by rw [← csEq]; exact member
    have fold : siteAt (h ++ [⟨s, d, u, es⟩]) u = (enterSite u).getD (siteAt h s) := siteAt_snoc _ _ _
    rcases old.frame f memS pcf with rf | ⟨cleanup, at83⟩
    · exact frame_finish topU phaseU calleeU member pcf fold rf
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
  · intro f b cs pf ctx here inRec noChild
    rw [csEq] at cs
    rcases back here with prev | ⟨sctx, nr, _, row, rip⟩
    · rw [child_keep mi prev (region_of_rec inRec)] at noChild
      exact old.record f b cs pf ctx prev inRec noChild
    · exact (syscallOff row rip (region_of_rec inRec)).elim

/-! ## The step: a crypto instruction of PID 1 -/

theorem rinv_crypto {h s w i u es} (inv : Invariant installed h s w)
    (topU : FnTop (h ++ [⟨s, .run i, u, es⟩]) u) (old : RInv h s)
    (liveC : Control.LiveCrypto h s) (active : Control.selected s)
    (step : Engine.step P s (.run i) = .next u es) :
    RInv (h ++ [⟨s, .run i, u, es⟩]) u := by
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
    have offRegion : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ reqPCs := by
      intro ctx here m
      have r := unreached ctx here
      rw [reached_of_region m] at r
      cases r
    refine ⟨fun ctx here m => (offRegion ctx here (region_of_arm m)).elim,
      fun ctx here pc _ => (offRegion ctx here (region_of_arm (kind_arm pc))).elim,
      fun ctx here pc _ => (offRegion ctx here (region_of_arm (rdx_arm pc))).elim,
      fun f member pcf => ?_,
      fun f b cs _ ctx here m _ => (offRegion ctx here (region_of_rec m)).elim,
      fun g f b _ _ _ ctx here r => ?_, fun pre k g f b cs => ?_⟩
    · rw [csEq] at member
      rw [site_keep noMark]
      rcases old.frame f member pcf with rf | ⟨_, at83⟩
      · exact .inl rf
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
    obtain ⟨⟨⟨notArm, notRec⟩, reqRet⟩, not83⟩ := ok
    have ctxRip : ∀ ctx, Here u ctx → ctx.RIP.toNat = ret := by
      intro ctx here
      rw [hereU here, capture_rip, uN]
    have retArm : ret ∉ armPCs := not_mem_of_contains notArm
    have retRec : ret ∉ recPCs := not_mem_of_contains notRec
    have phaseU : ∀ g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = [g, f, b] →
        callPC g = 0x400020 → callPC f = 0x400e9d → ∀ ctx, Here u ctx →
        ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ reqPCs := by
      intro g f b cs' pg pf ctx here _
      rw [csU] at cs'
      have inReq := old.callee [] ⟨e, 5⟩ g f b (by rw [cs, cs']; rfl) pg pf
      have ret' : reqPCs.contains ret = true := by
        rcases reqRet with no | yes
        · exact absurd inReq (not_mem_of_contains no)
        · exact yes
      right
      rw [ctxRip ctx here]
      exact List.contains_iff_mem.mp ret'
    have calleeU : ∀ pre' k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre' ++ [k, g, f, b] →
        callPC g = 0x400020 → callPC f = 0x400e9d → callPC k ∈ reqPCs := by
      intro pre' k g f b cs'
      rw [csU] at cs'
      exact old.callee (⟨e, 5⟩ :: pre') k g f b (by rw [cs, cs']; rfl)
    refine ⟨fun ctx here m => absurd (ctxRip ctx here ▸ m) retArm,
      fun ctx here pc _ => absurd (ctxRip ctx here ▸ kind_arm pc) retArm,
      fun ctx here pc _ => absurd (ctxRip ctx here ▸ rdx_arm pc) retArm,
      fun f member pcf => ?_,
      fun f b _ _ ctx here m _ => absurd (ctxRip ctx here ▸ m) retRec, phaseU, calleeU⟩
    have memS : f ∈ callStack h := by
      rw [csU] at member
      rw [cs]
      exact List.mem_cons_of_mem _ member
    have fold : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = (enterSite u).getD (siteAt h s) :=
      siteAt_snoc _ _ _
    rcases old.frame f memS pcf with rf | ⟨_, at83⟩
    · exact frame_finish topU phaseU calleeU member pcf fold rf
    · exact (notStop at83).elim

/-! ## Census edges into the arm and `record_phase` -/

theorem arm_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts) :
    (q ∈ armPCs → p = 0x400e89 ∨ p ∈ armPCs) ∧ (q = 0x400e90 → p = 0x400e89) ∧
      (q = 0x400e97 → p = 0x400e90) ∧ (q = 0x400e9a → p = 0x400e97) ∧
      (q = 0x400e9d → p = 0x400e9a) := by
  have ok := List.all_eq_true.mp arm_entry _ mem
  unfold armEntryOk at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  have hit := List.contains_iff_mem.mpr qm
  have pick : ∀ {a b : Nat}, ((!ts.contains b) = true ∨ (p == a) = true) → q = b → p = a := by
    intro a b hh e
    subst e
    rcases hh with x | x
    · rw [hit] at x; cases x
    · exact beq_iff_eq.mp x
  refine ⟨fun qa => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases h1 with (a | a) | a
    · exact .inl (beq_iff_eq.mp a)
    · exact .inr (List.contains_iff_mem.mp a)
    · exact absurd qa (of_decide_eq_true (List.all_eq_true.mp a q qm))
  · exact pick h2 e
  · exact pick h3 e
  · exact pick h4 e
  · exact pick h5 e

theorem arm_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) :
    t ∉ armPCs ∧ (c ∈ armPCs → c = 0x400ea2) := by
  have ok := List.all_eq_true.mp arm_entry _ mem
  unfold armEntryOk at ok
  rw [Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨h1, h2⟩ := ok
  refine ⟨not_mem_of_contains (by simpa using h1), fun ca => ?_⟩
  rcases h2 with a | a
  · rw [List.contains_iff_mem.mpr ca] at a; cases a
  · exact beq_iff_eq.mp a

theorem arm_ret_pc {p t : Nat} (mem : (p, Flow.call t 0x400ea2) ∈ successors) : p = 0x400e9d := by
  have ok := List.all_eq_true.mp arm_return _ mem
  simpa [armReturnOk] using ok

/-- `record_phase`'s prologue is entered at `0x400014` only by a CALL and continued by
fallthrough. -/
def recEntryOk : Nat × Flow → Bool
  | (pc, .next ts) =>
      !ts.contains 0x400014 && (!ts.contains 0x400016 || pc == 0x400014) &&
      (!ts.contains 0x400019 || pc == 0x400016) && (!ts.contains 0x400020 || pc == 0x400019)
  | (_, .call t c) => !recPCs.contains c && (t == 0x400014 || !recPCs.contains t)
  | (_, .syscall c) => !recPCs.contains c
  | _ => true

set_option maxRecDepth 16384 in
theorem rec_entry : successors.all recEntryOk = true := by decide +kernel

theorem rec_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) : c ∉ recPCs := by
  have ok := List.all_eq_true.mp rec_entry _ mem
  unfold recEntryOk at ok
  rw [Bool.and_eq_true] at ok
  exact not_mem_of_contains (by simpa using ok.1)

theorem rec_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts)
    (qr : q ∈ recPCs) : p ∈ recPCs := by
  have ok := List.all_eq_true.mp rec_entry _ mem
  unfold recEntryOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Bool.or_eq_true] at ok
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := ok
  have hit := List.contains_iff_mem.mpr qm
  simp only [recPCs, List.mem_cons, List.not_mem_nil, or_false] at qr
  rcases qr with rfl | rfl | rfl | rfl
  · rw [hit] at h0; cases h0
  · rcases h1 with a | a
    · rw [hit] at a; cases a
    · rw [beq_iff_eq.mp a]; decide
  · rcases h2 with a | a
    · rw [hit] at a; cases a
    · rw [beq_iff_eq.mp a]; decide
  · rcases h3 with a | a
    · rw [hit] at a; cases a
    · rw [beq_iff_eq.mp a]; decide

theorem req_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts)
    (pr : p ∈ reqPCs) : q ∈ reqPCs := by
  have ok := List.all_eq_true.mp req_step _ pr
  unfold reqStepOk at ok
  rw [flowAt_of_mem mem] at ok
  exact of_decide_eq_true (List.all_eq_true.mp ok q qm)

theorem req_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) (pr : p ∈ reqPCs)
    (ret : noRetFns.contains t = false) : c ∈ reqPCs := by
  have ok := List.all_eq_true.mp req_step _ pr
  unfold reqStepOk at ok
  rw [flowAt_of_mem mem] at ok
  simp only [ret, Bool.or_false] at ok
  exact List.contains_iff_mem.mp ok

theorem ret_fn_ok {p : Nat} (mem : (p, Flow.ret) ∈ successors) : noRetFns.contains (fnOf p) = false := by
  have ok := List.all_eq_true.mp noRet_fns _ mem
  simpa using ok

theorem pc_eq' {s : KernelState} {n : Nat} (pc : s.RIP.toNat = n) (small : n < 2 ^ 64 := by decide) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [pc]; simp [Nat.mod_eq_of_lt small])

/-! ## The step: PID 1's own gate instruction -/

set_option maxHeartbeats 1000000 in
/-- The record's kind at the REQ/END entry: at `0x400e89` with no child outstanding, `%r12d` is 2
or 6. `Receive.r12_at_request_solo` proves it from the transfer coverage. -/
def KindAt (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x400e89 → outstandingChild h = none →
    (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6

theorem rinv_gate {h s w i u es w'} (parts : Parts h s) (kind : KindAt h s)
    (inv : Invariant installed h s w)
    (invU : Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w') (topS : FnTop h s)
    (topU : FnTop (h ++ [⟨s, .run i, u, es⟩]) u) (old : RInv h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    RInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have okF := rowFn_of_mem mem
  have hereS : Here s (ThreadContext.capture s) := here_capture active
  have fold : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = (enterSite u).getD (siteAt h s) :=
    siteAt_snoc _ _ _
  have childEq : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = outstandingChild h :=
    outstanding_snoc_noCall h _ rfl
  have srcReq : ∀ f ∈ callStack h, callPC f = 0x400e9d → s.RIP.toNat ≠ 0x400083 →
      ReqFin (siteAt h s) := by
    intro f member pcf not83
    rcases old.frame f member pcf with rf | ⟨_, at83⟩
    · exact rf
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
    have sysRow := sys_row_of (c := s.RIP.toNat + 2) (flowAt_mem (flow_of_row mem))
    have offS : s.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ reqPCs := sysRow.1
    have offU : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ reqPCs := by
      intro ctx here
      rw [hereU ctx here]
      exact offS
    refine ⟨fun ctx here m => (offU ctx here (region_of_arm m)).elim,
      fun ctx here pc _ => (offU ctx here (region_of_arm (kind_arm pc))).elim,
      fun ctx here pc _ => (offU ctx here (region_of_arm (rdx_arm pc))).elim,
      fun f member pcf => ?_, fun f b _ _ ctx here m _ => (offU ctx here (region_of_rec m)).elim,
      fun g f b cs pg pf ctx here _ => ?_, fun pre k g f b cs => ?_⟩
    · rw [csEq] at member
      rw [site_keep noMark]
      exact .inl (srcReq f member pcf sysRow.2.2.1)
    · rw [csEq] at cs
      exfalso
      rcases old.phase g f b cs pg pf _ hereS reached with tag | inReq
      · exact offS (region_of_pro tag.mem)
      · exact offS (region_of_req inReq)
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
    have r12U : ∀ ctx, Here u ctx → ctx.get .r12 = u.regValue .r12 := fun ctx here => by
      rw [hereU here]
      exact capture_get u .r12
    have rdxS : (ThreadContext.capture s).get .rdx = s.regValue .rdx := capture_get s .rdx
    have r12S : (ThreadContext.capture s).get .r12 = s.regValue .r12 := capture_get s .r12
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
            callPC g = 0x400020 → callPC f = 0x400e9d → ∀ ctx, Here u ctx →
            ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ reqPCs := by
          intro g f b cs pg pf ctx here _
          rw [csU] at cs
          have inReq := old.callee [] f0 g f b (by rw [hcs, cs]; rfl) pg pf
          right
          rw [ripU ctx here]
          exact req_call cflow inReq (tEq ▸ noRetP)
        have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
            callPC g = 0x400020 → callPC f = 0x400e9d → callPC k ∈ reqPCs := by
          intro pre k g f b cs
          rw [csU] at cs
          exact old.callee (f0 :: pre) k g f b (by rw [hcs, cs]; rfl)
        have notReturnArm : ∀ ctx, Here u ctx → ctx.RIP.toNat ∈ armPCs → ctx.RIP.toNat = 0x400ea2 := by
          intro ctx here inArm
          rw [ripU ctx here] at inArm ⊢
          exact (arm_call cflow).2 inArm
        refine ⟨fun ctx here inArm => ?_, fun ctx here pc _ => ?_, fun ctx here pc _ => ?_,
          fun f member' pcf => ?_, fun f b _ _ ctx here inRec _ => ?_, phaseU, calleeU⟩
        · have dc3 := (arm_call cflow).2 (by rw [← ripU ctx here]; exact inArm)
          rw [dc3] at cflow
          have pc0 := arm_ret_pc cflow
          rw [site_keep (enterSite_none_here here (fun m =>
            not_marker_of_region (region_of_arm inArm) m))]
          exact srcReq f0 member pc0 (notStopOf rfl)
        · exfalso
          have e := notReturnArm ctx here (kind_arm pc)
          rcases pc with pc | pc <;> rw [pc] at e <;> cases e
        · exfalso
          have e := notReturnArm ctx here (rdx_arm pc)
          rcases pc with pc | pc <;> rw [pc] at e <;> cases e
        · rw [csU] at member'
          have memS : f ∈ callStack h := by rw [hcs]; exact List.mem_cons_of_mem _ member'
          exact frame_finish topU phaseU calleeU (csU ▸ member') pcf fold
            (srcReq f memS pcf (notStopOf rfl))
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
          callPC g = 0x400020 → callPC f = 0x400e9d → ∀ ctx, Here u ctx →
          ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ reqPCs := by
        intro g f b cs pg pf ctx here _
        rw [csU] at cs
        obtain ⟨rfl, cs'⟩ := List.cons.inj cs
        rw [newPC] at pg
        have inRec : s.RIP.toNat ∈ recPCs := by rw [pg]; decide
        have tt : t.toNat = 0x4011a0 := by
          rw [pg, phase_target] at target
          exact (Option.some.inj target).symm
        have noChildU : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) = none := by
          cases hc : outstandingChild (h ++ [⟨s, .run i, u, es⟩]) with
          | none => rfl
          | some tid =>
            have win := invU.endpoint.refined.lifetime.parent tid hc selU.1 selU.2
            rw [urip, tt] at win
            exact absurd win (by decide +kernel)
        have rdxK := old.record f b cs' pf _ hereS inRec (childEq ▸ noChildU)
        rw [rdxS] at rdxK
        have keep := rec_rdx inv active inRec step
        left
        left
        refine ⟨by rw [ripU ctx here, tt]; decide, ?_⟩
        rw [rdxU ctx here, keep]
        exact rdxK
      have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
          callPC g = 0x400020 → callPC f = 0x400e9d → callPC k ∈ reqPCs := by
        intro pre k g f b cs pg pf
        rw [csU] at cs
        cases pre with
        | nil =>
          obtain ⟨rfl, cs'⟩ := List.cons.inj cs
          rw [newPC]
          rcases old.phase g f b cs' pg pf _ hereS reached with tag | inReq
          · exfalso
            have pn := List.all_eq_true.mp pro_next _ tag.mem
            rw [capture_rip, flowAt_of_mem cflow] at pn
            cases pn
          · exact inReq
        | cons x pre' =>
          obtain ⟨_, cs'⟩ := List.cons.inj cs
          exact old.callee pre' k g f b cs' pg pf
      refine ⟨fun ctx here inArm => ?_, fun ctx here pc _ => ?_, fun ctx here pc _ => ?_,
        fun f member pcf => ?_, fun f b cs pf ctx here _ noChild => ?_, phaseU, calleeU⟩
      · rw [ripU ctx here] at inArm
        exact absurd inArm (arm_call cflow).1
      · have tArm := (arm_call cflow).1
        rw [← ripU ctx here] at tArm
        exact absurd (kind_arm pc) tArm
      · have tArm := (arm_call cflow).1
        rw [← ripU ctx here] at tArm
        exact absurd (rdx_arm pc) tArm
      · rw [csU] at member
        rcases List.mem_cons.mp member with rfl | memS
        · rw [newPC] at pcf
          have src := old.arm _ hereS (by rw [capture_rip, pcf]; exact e9d_arm)
          exact frame_finish topU phaseU calleeU (csU ▸ member) pcf fold src
        · exact frame_finish topU phaseU calleeU (csU ▸ List.mem_cons_of_mem _ memS) pcf fold
            (srcReq f memS pcf (notStopOf rfl))
      · rw [csU] at cs
        obtain ⟨rfl, _⟩ := List.cons.inj cs
        rw [newPC] at pf
        have rdxK := old.armRdx _ hereS (.inr pf) (childEq ▸ noChild)
        rw [rdxS] at rdxK
        have keep := e9d_rdx inv active (pc_eq' pf) step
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
      have offU : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ reqPCs := by
        intro ctx here m
        have ok := List.all_eq_true.mp region_not_stop _ m
        rw [ripU ctx here, fnU] at ok
        cases ok
      refine ⟨fun ctx here m => (offU ctx here (region_of_arm m)).elim,
        fun ctx here pc _ => (offU ctx here (region_of_arm (kind_arm pc))).elim,
        fun ctx here pc _ => (offU ctx here (region_of_arm (rdx_arm pc))).elim,
        fun f member _ => ?_, fun f b cs => ?_, fun g f b cs => ?_, fun pre k g f b cs => ?_⟩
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
          callPC g = 0x400020 → callPC f = 0x400e9d → ∀ ctx, Here u ctx →
          ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ reqPCs := by
        intro g f b cs pg pf ctx here _
        rw [csU] at cs
        rw [hereU here]
        rcases old.phase g f b cs pg pf _ hereS reached with tag | inReq
        · rcases pro_step inv active tag step with t | q
          · exact .inl t
          · exact .inr (by rw [capture_rip, q]; decide)
        · exact .inr (req_next inS qmem inReq)
      have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
          callPC g = 0x400020 → callPC f = 0x400e9d → callPC k ∈ reqPCs := by
        intro pre k g f b cs
        rw [csU] at cs
        exact old.callee pre k g f b cs
      have entry := arm_next inS qmem
      refine ⟨fun ctx here inArm => ?_, fun ctx here pc noChild => ?_, fun ctx here pc noChild => ?_,
        fun f member pcf => ?_, fun f b cs pf ctx here inRec noChild => ?_, phaseU, calleeU⟩
      · rw [site_keep (enterSite_none_here here (fun m =>
          not_marker_of_region (region_of_arm inArm) m))]
        rw [ripU ctx here] at inArm
        rcases entry.1 inArm with e89 | pArm
        · exact reqFin_marker active e89
        · exact old.arm _ hereS pArm
      · rw [childEq] at noChild
        rw [r12U ctx here]
        rw [ripU ctx here] at pc
        rcases pc with pc | pc
        · have pa := entry.2.1 pc
          rw [e89_r12 inv active (pc_eq' pa) step]
          exact kind active (pc_eq' pa) noChild
        · have pa := entry.2.2.1 pc
          have k := old.armKind _ hereS (.inl pa) noChild
          rw [r12S] at k
          rw [e90_r12 inv active (pc_eq' pa) step]
          exact k
      · rw [childEq] at noChild
        rw [rdxU ctx here]
        rw [ripU ctx here] at pc
        rcases pc with pc | pc
        · have pa := entry.2.2.2.1 pc
          have k := old.armKind _ hereS (.inr pa) noChild
          rw [r12S] at k
          exact e97_rdx inv active (pc_eq' pa) step k
        · have pa := entry.2.2.2.2 pc
          have k := old.armRdx _ hereS (.inl pa) noChild
          rw [rdxS] at k
          rw [e9a_rdx inv active (pc_eq' pa) step]
          exact k
      · have memS : f ∈ callStack h := by rw [← csU]; exact member
        exact frame_finish topU phaseU calleeU member pcf fold (srcReq f memS pcf notStop)
      · rw [csU] at cs
        rw [childEq] at noChild
        rw [rdxU ctx here]
        rw [ripU ctx here] at inRec
        have pr := rec_next inS qmem inRec
        have k := old.record f b cs pf _ hereS pr noChild
        rw [rdxS] at k
        rw [rec_rdx inv active pr step]
        exact k

/-! ## Boot, the induction, and the theorem -/

theorem rinv_boot {b s} (loaded : sBoot installed gateElf b = some s) : RInv [] s := by
  have bm := boot_machine (img := Img.image) rfl loaded
  obtain ⟨ref, _, _⟩ := bm.user
  have htask : s.external.task? pid1 = some ref.task := TaskAt.lookup ref.toTaskAt
  have huser : ref.task.phase = .user := Sub.Pid1Stack.phase_user ref.user
  have sel : Control.selected s := ⟨ref.selected, by rw [htask]; simp [huser, Task.Phase.isUser]⟩
  have ripS : ∀ ctx, Here s ctx → ctx.RIP.toNat = 0x400000 := fun ctx here => by
    rw [here_selected sel here, capture_rip, bm.entry]
    rfl
  have cs0 : callStack ([] : List Edge) = [] := rfl
  refine ⟨fun ctx here m => absurd (ripS ctx here ▸ m) (by decide),
    fun ctx here pc _ => absurd (ripS ctx here ▸ kind_arm pc) (by decide),
    fun ctx here pc _ => absurd (ripS ctx here ▸ rdx_arm pc) (by decide),
    fun f member _ => (by rw [cs0] at member; cases member),
    fun f b cs => (by rw [cs0] at cs; cases cs),
    fun g f b cs => (by rw [cs0] at cs; cases cs), fun pre k g f b cs => ?_⟩
  rw [cs0] at cs
  exact absurd cs.symm (by simp)

/-- The engine's parts at the source of every earlier edge (as `Sub.Kept.past_of_inv`, from a
`parts` premise). -/
theorem past_of {h s w} (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s)
    (inv : Invariant installed h s w) :
    ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before := by
  intro pre x tail split
  obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
  have prior : Invariant installed pre x.before c := by simpa [split] using arch
  exact partsOf prior

/-- One step of `RInv`, from the engine's parts at the step's target and at the source of every
edge up to it, and the record's kind at the step's source. -/
theorem rinv_step {hist src d s es v w} (parts : Parts (hist ++ [⟨src, d, s, es⟩]) s)
    (past : ∀ {pre x tail}, hist ++ [⟨src, d, s, es⟩] = pre ++ x :: tail → Parts pre x.before)
    (kind : KindAt hist src) (prior : Invariant installed hist src v)
    (inv : Invariant installed (hist ++ [⟨src, d, s, es⟩]) s w) (old : RInv hist src)
    (step : Engine.step P src d = .next s es) : RInv (hist ++ [⟨src, d, s, es⟩]) s := by
  have partsS : Parts hist src := past (tail := []) rfl
  have pastS : ∀ {pre x tail}, hist = pre ++ x :: tail → Parts pre x.before :=
    fun {pre x tail} split => past (tail := tail ++ [⟨src, d, s, es⟩]) (by rw [split]; simp)
  have topS := fnTop_of_parts prior partsS pastS
  have topU := fnTop_of_parts inv parts past
  by_cases own : ∃ i, d = .run i ∧ Control.selected src
  · obtain ⟨i, rfl, active⟩ := own
    rcases prior.endpoint.refined.machine.control active with gate | liveC
    · exact rinv_gate partsS kind prior inv topS topU old active gate step
    · exact rinv_crypto prior topU old liveC active step
  · exact rinv_nonOwn prior partsS.machine topU old step
      (fun i hd sel => own ⟨i, hd, sel⟩)

/-- `RInv` along one history: from the engine's parts at its end and at the source of every
earlier edge, and the record's kind at the source of every earlier edge. It needs no fact about
other histories, so it can be used below the history induction. -/
theorem rinv_of_parts {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before)
    (kinds : ∀ {pre x tail}, h = pre ++ x :: tail → KindAt pre x.before) : RInv h s := by
  have key : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) →
      (∀ {pre x tail}, h = pre ++ x :: tail → KindAt pre x.before) → RInv h s := by
    intro n
    induction n with
    | zero =>
      intro h s w len inv _ _ _
      cases hreach : inv.reached with
      | boot _ loaded => exact rinv_boot loaded
      | snoc => simp at len
    | succ n ih =>
      intro h s w len inv parts past kinds
      cases hreach : inv.reached with
      | boot _ loaded => exact rinv_boot loaded
      | @snoc hist src d _ es _ step =>
        have short : hist.length ≤ n := by simp at len; omega
        obtain ⟨v, arch⟩ := inv.prefix hist.length ⟨src, d, s, es⟩ (by simp)
        have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
        have old : RInv hist src := ih short prior (past (tail := []) rfl)
          (fun {pre x tail} split => past (tail := tail ++ [⟨src, d, s, es⟩]) (by rw [split]; simp))
          (fun {pre x tail} split => kinds (tail := tail ++ [⟨src, d, s, es⟩]) (by rw [split]; simp))
        exact rinv_step parts past (kinds (tail := []) rfl) prior inv old step
  exact key h.length (Nat.le_refl _) inv parts past kinds

theorem rinv_of_inv (coverage : GateTransferCoverage)
    (partsOf : ∀ {h s w}, Invariant installed h s w → Parts h s) {h s w}
    (inv : Invariant installed h s w) :
    RInv h s :=
  rinv_of_parts inv (partsOf inv) (past_of partsOf inv) (fun {pre x tail} split => by
    obtain ⟨c, inv'⟩ := inv_step_source inv split
    exact fun active atPC noChild => r12_at_request_solo coverage inv' active atPC noChild)

end Sub.Pid1OpenSites.Launch.ReqArm

namespace Sub.Pid1OpenSites.Launch

/-- **O1.** At the `je` `0x400eaf` the site is `.request` or `.finish`. `parts` is
`Sub.Kept.parts_of_inv` (which carries the main proof's labelled `InvariantExtra`/`MachineInv` step
sorries through `Invariant.sourceFacts`). -/
theorem requestWindowSite_of (coverage : GateTransferCoverage)
    (parts : ∀ {h s w}, Invariant installed h s w → Sub.Kept.Parts h s) : RequestWindowSite := by
  intro h s w inv sel pc
  exact (ReqArm.rinv_of_inv coverage parts inv).arm _ (ReqArm.here_capture sel)
    (by rw [ReqArm.capture_rip, pc]; decide)

end Sub.Pid1OpenSites.Launch
end ProvableZdr.Gate.Proof
