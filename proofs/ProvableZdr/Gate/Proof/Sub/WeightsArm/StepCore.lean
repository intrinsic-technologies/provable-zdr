import ProvableZdr.Gate.Proof.Sub.WeightsArm.Site

/-! # `WInv` from the engine's parts

The step of `WInv` at PID 1's own gate instruction, by its census row; the boot; and the
induction over the history. `Parts` comes in as a premise at the state and at the source of every
earlier edge, so `winv_of_src` reads it off `SourceFacts` (`Sub.Kept.OfSrc`). `Step.lean` takes
it from the invariant. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Census.Prov

namespace Sub.WeightsArm

open Sub.Kept
open Sub.Pid1Stack (callPC)
open LinuxUser.Machine (ThreadContext)

theorem pc_eq' {s : KernelState} {n : Nat} (pc : s.RIP.toNat = n) (small : n < 2 ^ 64 := by decide) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [pc]; simp [Nat.mod_eq_of_lt small])

/-! ## Census edges into the arm and `record_phase` -/

theorem arm_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts) :
    (q ∈ armPCs → p = 0x400da8 ∨ p ∈ armPCs) ∧ (q = 0x400dbb → p = 0x400db6) ∧
      (q = 0x400dbe → p = 0x400dbb) := by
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
    t ∉ armPCs ∧ (c ∈ armPCs → c = 0x400dc3) := by
  have ok := List.all_eq_true.mp arm_entry _ mem
  unfold armEntryOk at ok
  rw [Bool.and_eq_true, Bool.or_eq_true] at ok
  obtain ⟨h1, h2⟩ := ok
  refine ⟨not_mem_of_contains (by simpa using h1), fun ca => ?_⟩
  rcases h2 with a | a
  · rw [List.contains_iff_mem.mpr ca] at a; cases a
  · exact beq_iff_eq.mp a

theorem arm_ret_pc {p t : Nat} (mem : (p, Flow.call t 0x400dc3) ∈ successors) : p = 0x400dbe := by
  have ok := List.all_eq_true.mp arm_return _ mem
  simpa [armReturnOk] using ok

theorem rec_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) : c ∉ recPCs := by
  have ok := rec_entry_of mem
  unfold recEntryOk at ok
  rw [Bool.and_eq_true] at ok
  exact not_mem_of_contains (by simpa using ok.1)

theorem rec_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts)
    (qr : q ∈ recPCs) : p ∈ recPCs := by
  have ok := rec_entry_of mem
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

theorem rw_next {p q : Nat} {ts : List Nat} (mem : (p, Flow.next ts) ∈ successors) (qm : q ∈ ts)
    (pr : p ∈ rwPCs) : q ∈ rwPCs := by
  have ok := List.all_eq_true.mp rw_step _ pr
  unfold rwStepOk at ok
  rw [flowAt_of_mem mem] at ok
  exact of_decide_eq_true (List.all_eq_true.mp ok q qm)

theorem rw_call {p t c : Nat} (mem : (p, Flow.call t c) ∈ successors) (pr : p ∈ rwPCs)
    (ret : noRetFns.contains t = false) : c ∈ rwPCs := by
  have ok := List.all_eq_true.mp rw_step _ pr
  unfold rwStepOk at ok
  rw [flowAt_of_mem mem] at ok
  simp only [ret, Bool.or_false] at ok
  exact List.contains_iff_mem.mp ok

theorem ret_fn_ok {p : Nat} (mem : (p, Flow.ret) ∈ successors) : noRetFns.contains (fnOf p) = false := by
  have ok := List.all_eq_true.mp noRet_fns _ mem
  simpa using ok

/-! ## The step: PID 1's own gate instruction -/

set_option maxHeartbeats 1000000 in
theorem winv_gate_parts {h s w i u es} (inv : Invariant installed h s w) (parts : Parts h s)
    (topS : FnTop h s)
    (topU : FnTop (h ++ [⟨s, .run i, u, es⟩]) u) (old : WInv h s)
    (active : Control.selected s) (gate : Control.GateInstruction s)
    (step : Engine.step P s (.run i) = .next u es) :
    WInv (h ++ [⟨s, .run i, u, es⟩]) u := by
  have reached := Census.gate_reached_of_gateInstruction gate
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
  have spec := specFn inv active rfl step
  have okF := rowFn_of_mem mem
  have hereS : Here s (ThreadContext.capture s) := here_capture active
  have fold : siteAt (h ++ [⟨s, .run i, u, es⟩]) u = (enterSite u).getD (siteAt h s) :=
    siteAt_snoc _ _ _
  have srcWeights : ∀ f ∈ callStack h, callPC f = 0x400dbe → s.RIP.toNat ≠ 0x400083 →
      siteAt h s = .weights := by
    intro f member pcf not83
    rcases old.frame f member pcf with wt | ⟨_, at83⟩
    · exact wt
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
    have offS : s.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ rwPCs := sysRow.1
    have offU : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ rwPCs := by
      intro ctx here
      rw [hereU ctx here]
      exact offS
    refine ⟨fun ctx here m => (offU ctx here (region_of_arm m)).elim, fun ctx here pc => ?_,
      fun f member pcf => ?_, fun f b _ _ ctx here m => (offU ctx here (region_of_rec m)).elim,
      fun g f b cs pg pf ctx here _ => ?_, fun pre k g f b cs => ?_⟩
    · exfalso
      rcases pc with pc | pc
      · exact offU ctx here (region_of_arm (pc ▸ dbb_arm))
      · exact offU ctx here (region_of_arm (pc ▸ dbe_arm))
    · rw [csEq] at member
      rw [site_keep noMark]
      exact .inl (srcWeights f member pcf sysRow.2.2.1)
    · rw [csEq] at cs
      exfalso
      rcases old.phase g f b cs pg pf _ hereS reached with tag | inRw
      · exact offS (region_of_pro tag.mem)
      · exact offS (region_of_rw inRw)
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
            callPC g = 0x400020 → callPC f = 0x400dbe → ∀ ctx, Here u ctx →
            ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ rwPCs := by
          intro g f b cs pg pf ctx here _
          rw [csU] at cs
          have inRw := old.callee [] f0 g f b (by rw [hcs, cs]; rfl) pg pf
          right
          rw [ripU ctx here]
          exact rw_call cflow inRw (tEq ▸ noRetP)
        have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
            callPC g = 0x400020 → callPC f = 0x400dbe → callPC k ∈ rwPCs := by
          intro pre k g f b cs
          rw [csU] at cs
          exact old.callee (f0 :: pre) k g f b (by rw [hcs, cs]; rfl)
        refine ⟨fun ctx here inArm => ?_, fun ctx here pc => ?_, fun f member' pcf => ?_,
          fun f b _ _ ctx here inRec => ?_, phaseU, calleeU⟩
        · rw [ripU ctx here] at inArm
          have dc3 := (arm_call cflow).2 inArm
          rw [dc3] at cflow
          have pc0 := arm_ret_pc cflow
          rw [site_keep (enterSite_none_here here (fun m =>
            not_marker_of_region (region_of_arm (by rw [ripU ctx here]; exact inArm)) m))]
          exact srcWeights f0 member pc0 (notStopOf rfl)
        · exfalso
          have inArm : callPC f0 + f0.length ∈ armPCs := by
            rw [← ripU ctx here]
            rcases pc with pc | pc <;> rw [pc]
            · exact dbb_arm
            · exact dbe_arm
          have dc3 := (arm_call cflow).2 inArm
          rcases pc with pc | pc <;> rw [ripU ctx here, dc3] at pc <;> cases pc
        · rw [csU] at member'
          have memS : f ∈ callStack h := by rw [hcs]; exact List.mem_cons_of_mem _ member'
          exact frame_finish topU phaseU calleeU (csU ▸ member') pcf fold
            (srcWeights f memS pcf (notStopOf rfl))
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
          callPC g = 0x400020 → callPC f = 0x400dbe → ∀ ctx, Here u ctx →
          ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ rwPCs := by
        intro g f b cs pg pf ctx here _
        rw [csU] at cs
        obtain ⟨rfl, cs'⟩ := List.cons.inj cs
        rw [newPC] at pg
        have inRec : s.RIP.toNat ∈ recPCs := by rw [pg]; decide
        have rdx3 := old.record f b cs' pf _ hereS inRec
        rw [rdxS] at rdx3
        have keep := rec_rdx inv active inRec step
        have tt : t.toNat = 0x4011a0 := by
          rw [pg, phase_target] at target
          exact (Option.some.inj target).symm
        left
        left
        refine ⟨by rw [ripU ctx here, tt]; decide, ?_⟩
        rw [rdxU ctx here, keep, rdx3]
      have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
          callPC g = 0x400020 → callPC f = 0x400dbe → callPC k ∈ rwPCs := by
        intro pre k g f b cs pg pf
        rw [csU] at cs
        cases pre with
        | nil =>
          obtain ⟨rfl, cs'⟩ := List.cons.inj cs
          rw [newPC]
          rcases old.phase g f b cs' pg pf _ hereS reached with tag | inRw
          · exfalso
            have pn := List.all_eq_true.mp pro_next _ tag.mem
            rw [capture_rip, flowAt_of_mem cflow] at pn
            cases pn
          · exact inRw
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
        · exact tArm dbb_arm
        · exact tArm dbe_arm
      · rw [csU] at member
        rcases List.mem_cons.mp member with rfl | memS
        · rw [newPC] at pcf
          have src := old.arm _ hereS (by rw [capture_rip, pcf]; exact dbe_arm)
          exact frame_finish topU phaseU calleeU (csU ▸ member) pcf fold src
        · exact frame_finish topU phaseU calleeU (csU ▸ List.mem_cons_of_mem _ memS) pcf fold
            (srcWeights f memS pcf (notStopOf rfl))
      · rw [csU] at cs
        obtain ⟨rfl, _⟩ := List.cons.inj cs
        rw [newPC] at pf
        have rdx3 := old.armRdx _ hereS (.inr pf)
        rw [rdxS] at rdx3
        have keep := dbe_rdx inv active (pc_eq' pf) step
        rw [rdxU ctx here, keep, rdx3]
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
      have offU : ∀ ctx, Here u ctx → ctx.RIP.toNat ∉ armPCs ++ recPCs ++ proPCs ++ rwPCs := by
        intro ctx here m
        have ok := List.all_eq_true.mp region_not_stop _ m
        rw [ripU ctx here, fnU] at ok
        cases ok
      refine ⟨fun ctx here m => (offU ctx here (region_of_arm m)).elim, fun ctx here pc => ?_,
        fun f member _ => ?_, fun f b cs => ?_, fun g f b cs => ?_, fun pre k g f b cs => ?_⟩
      · exfalso
        rcases pc with pc | pc
        · exact offU ctx here (region_of_arm (pc ▸ dbb_arm))
        · exact offU ctx here (region_of_arm (pc ▸ dbe_arm))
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
          callPC g = 0x400020 → callPC f = 0x400dbe → ∀ ctx, Here u ctx →
          ReleasePC.reached ctx.RIP.toNat = true → PTag ctx ∨ ctx.RIP.toNat ∈ rwPCs := by
        intro g f b cs pg pf ctx here _
        rw [csU] at cs
        rw [hereU here]
        rcases old.phase g f b cs pg pf _ hereS reached with tag | inRw
        · rcases pro_step inv active tag step with t | q
          · exact .inl t
          · exact .inr (by rw [capture_rip, q]; decide)
        · exact .inr (rw_next inS qmem inRw)
      have calleeU : ∀ pre k g f b, callStack (h ++ [⟨s, .run i, u, es⟩]) = pre ++ [k, g, f, b] →
          callPC g = 0x400020 → callPC f = 0x400dbe → callPC k ∈ rwPCs := by
        intro pre k g f b cs
        rw [csU] at cs
        exact old.callee pre k g f b cs
      refine ⟨fun ctx here inArm => ?_, fun ctx here pc => ?_, fun f member pcf => ?_,
        fun f b cs pf ctx here inRec => ?_, phaseU, calleeU⟩
      · rw [site_keep (enterSite_none_here here (fun m =>
          not_marker_of_region (region_of_arm inArm) m))]
        rw [ripU ctx here] at inArm
        rcases (arm_next inS qmem).1 inArm with da8 | pArm
        · exact siteAt_of_enter (enterSite_weights active (pc_eq' da8))
        · exact old.arm _ hereS pArm
      · rw [rdxU ctx here]
        rw [ripU ctx here] at pc
        rcases pc with pc | pc
        · exact db6_rdx inv active (pc_eq' ((arm_next inS qmem).2.1 pc)) step
        · have pb := (arm_next inS qmem).2.2 pc
          have rdx3 := old.armRdx _ hereS (.inl pb)
          rw [rdxS] at rdx3
          rw [dbb_rdx inv active (pc_eq' pb) step, rdx3]
      · have memS : f ∈ callStack h := by rw [← csU]; exact member
        exact frame_finish topU phaseU calleeU member pcf fold (srcWeights f memS pcf notStop)
      · rw [csU] at cs
        rw [rdxU ctx here]
        rw [ripU ctx here] at inRec
        have pr := rec_next inS qmem inRec
        have rdx3 := old.record f b cs pf _ hereS pr
        rw [rdxS] at rdx3
        rw [rec_rdx inv active pr step, rdx3]

/-! ## Boot, the induction, and the theorem -/

theorem winv_boot {b s} (loaded : sBoot installed gateElf b = some s) : WInv [] s := by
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

theorem winv_step_parts {hist src d s es v w} (prior : Invariant installed hist src v)
    (inv : Invariant installed (hist ++ [⟨src, d, s, es⟩]) s w)
    (partsS : Parts hist src) (pastS : ∀ {pre x tail}, hist = pre ++ x :: tail → Parts pre x.before)
    (partsU : Parts (hist ++ [⟨src, d, s, es⟩]) s)
    (pastU : ∀ {pre x tail}, hist ++ [⟨src, d, s, es⟩] = pre ++ x :: tail → Parts pre x.before)
    (old : WInv hist src)
    (step : Engine.step P src d = .next s es) : WInv (hist ++ [⟨src, d, s, es⟩]) s := by
  have topS := fnTop_of_parts prior partsS pastS
  have topU := fnTop_of_parts inv partsU pastU
  by_cases own : ∃ i, d = .run i ∧ Control.selected src
  · obtain ⟨i, rfl, active⟩ := own
    rcases prior.endpoint.refined.machine.control active with gate | liveC
    · exact winv_gate_parts prior partsS topS topU old active gate step
    · exact winv_crypto prior topU old liveC active step
  · exact winv_nonOwn prior partsS.machine topU old step
      (fun i hd sel => own ⟨i, hd, sel⟩)

/-- `WInv` at a reachable state, from `Parts` there and at the source of every earlier edge. -/
theorem winv_of_parts {h s w} (inv : Invariant installed h s w) (parts : Parts h s)
    (past : ∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) : WInv h s := by
  have key : ∀ n {h s w}, h.length ≤ n → Invariant installed h s w → Parts h s →
      (∀ {pre x tail}, h = pre ++ x :: tail → Parts pre x.before) → WInv h s := by
    intro n
    induction n with
    | zero =>
      intro h s w len inv _ _
      cases hreach : inv.reached with
      | boot _ loaded => exact winv_boot loaded
      | snoc => simp at len
    | succ n ih =>
      intro h s w len inv parts past
      cases hreach : inv.reached with
      | boot _ loaded => exact winv_boot loaded
      | @snoc hist src d _ es _ step =>
        have short : hist.length ≤ n := by simp at len; omega
        obtain ⟨v, arch⟩ := inv.prefix hist.length ⟨src, d, s, es⟩ (by simp)
        have prior : Invariant installed hist src v := by simpa only [List.take_left] using arch
        have partsS : Parts hist src := past (pre := hist) (tail := []) rfl
        have pastS : ∀ {pre x tail}, hist = pre ++ x :: tail → Parts pre x.before :=
          fun {pre x tail} split => past (pre := pre) (x := x) (tail := tail ++ [⟨src, d, s, es⟩])
            (by simp [split])
        exact winv_step_parts prior inv partsS pastS parts past (ih short prior partsS pastS) step
  exact key h.length (Nat.le_refl _) inv parts past

/-- `WInv` at a state with source facts. -/
theorem winv_of_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : WInv h s :=
  winv_of_parts inv (parts_of_src src) (past_of_src src)

/-- At `0x400e2a`, the WEIGHTS arm's last instruction, the site is `.weights`: from the source
facts. -/
theorem weightsArmSite_src {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400e2a) : siteAt h s = .weights :=
  (winv_of_src inv src).arm _ (here_capture sel) (by rw [capture_rip, pc]; decide)

end Sub.WeightsArm
end ProvableZdr.Gate.Proof
