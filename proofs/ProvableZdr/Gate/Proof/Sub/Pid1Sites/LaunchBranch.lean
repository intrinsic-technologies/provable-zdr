import ProvableZdr.Gate.Proof.Sub.Pid1Sites.CleanupControl
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Census.IdleScrub

/-! # The JS after the launch return

`gate_main` calls `record_phase` at `0x400eca`. On return, `test rax,rax` at `0x400ecf` (the
launch-return site marker) sets SF from the sign of RAX, and `js 0x4009a6` at `0x400ed2` reads it.
The marker gives the cleanup site exactly when RAX is negative, so under the cleanup site the
JS goes to `0x4009a6`.

Between the TEST and the JS only edges that are not PID-1 instructions can run, and they keep
PID 1's visible context (`Census.idle_keeps_scrub`). This file copies the pattern of
`Cleanup.fork_test_step` / `Sub.Kept.fork_branch_flag` for this TEST/JS pair. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1Sites
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift
open CallSetup

/-- Copy of `Cleanup.fork_test_step` at `0x400ecf`. -/
private theorem launch_test_step {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400ecf) (test : StepInputs) :
    ∃ u, Engine.step P s (.run test) = .next u [] ∧ u.RIP = 0x400ed2 ∧ u.external = s.external ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).SF = ((Operand.reg 0 : Operand 64).read s).msb := by
  let machine := inv.endpoint.refined.machine
  obtain ⟨task,exec,_⟩ := machine.user active
  have code : ∀ x ∈ codeRange 0x400ecf [0x48,0x85,0xc0], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xecf 3 <;> decide +kernel
  have fetch := machine.fetch active code
  have atPc : CodeIn (codeRange s.RIP [0x48,0x85,0xc0]) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have ready := (machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) test
  obtain ⟨u,tr,next,holds,frame⟩ := engineStep_of_stepExact s pid1 task test exec ready
    (StepEffectAt.of_model (test_r64_r64_effect_step 0x400ecf 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    (StepExactAt.of_model (test_r64_r64_effect_exact 0x400ecf 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    fetch pc (refusal_of_codeAt s _ (by decide) bytes low)
  have sf := holds.flags.2.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).SF = _ at sf
  let val := (Operand.reg 0 : Operand 64).read s
  change _ = (val &&& val).msb at sf
  simp only [BitVec.and_self] at sf
  exact ⟨u,tr,holds.rip,frame,sf⟩

private def jsBytes : List UInt8 := 0x0f :: jccOpcode32 8 :: immBytes 32 (0xffffface : BitVec 32)

private theorem js_bytes : ∀ x ∈ codeRange (0x400ed2 : BitVec 64) jsBytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xed2 6
  all_goals decide +kernel

/-- Copy of `Cleanup.jump_run` (private there) for the JS at `0x400ed2`. -/
private theorem js_run {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400ed2) {i : StepInputs} {u es} (step : Engine.step P s (.run i) = .next u es) :
    u.RIP = (if condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) then
      branchTarget 0x400ed2 6 ((0xffffface : BitVec 32).signExtend 64) else 0x400ed2 + 6) := by
  have ready := (inv.endpoint.refined.machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide) i
  obtain ⟨task,exec,_⟩ := inv.endpoint.refined.machine.user active
  have fetch : CodeIn (codeRange 0x400ed2 jsBytes) s := by
    intro x member
    exact inv.endpoint.refined.machine.fetch active js_bytes x member
  have atPc : CodeIn (codeRange s.RIP jsBytes) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have free := refusal_of_codeAt s jsBytes (by decide) bytes low
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨v,run,_,holds,_⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (jcc_rel32_effect_step (σ := KernelData) 0x400ed2 8 0xffffface)
    (jcc_rel32_effect_exact (σ := KernelData) 0x400ed2 8 0xffffface) fetch
    ⟨pc,fun _ => by change _ < 2^47; decide⟩ free
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact holds.rip

private theorem js_taken {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400ed2) (sf : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true)
    {i : StepInputs} {u es} (step : Engine.step P s (.run i) = .next u es) : u.RIP = 0x4009a6 := by
  have dest := js_run inv active pc step
  rw [condHolds_8, sf] at dest
  rw [dest]
  decide +kernel

/-- The TEST/JS path. -/
private def launchPath : InstructionPath :=
  ⟨fun i => ([0x400ecf, 0x400ed2] : List (BitVec 64))[i]?.getD 0, 1⟩

private theorem enterSite_none_at {s : KernelState} (ctx : Machine.ThreadContext)
    (scrub : Control.scrubContext s = some ctx) (rip : ctx.RIP = 0x400ed2) : enterSite s = none := by
  by_cases sel : Control.selected s
  · have eq := (Control.activeContext sel.1 sel.2).symm.trans scrub
    have pc : s.RIP = 0x400ed2 := (congrArg Machine.ThreadContext.RIP (Option.some.inj eq)).trans rip
    unfold enterSite
    rw [pc]
    split
    · rfl
    · simp only [show (0x400ed2 : BitVec 64).toNat ∉ ReleasePC.failHeaders by decide, ↓reduceIte]
      rfl
  · unfold enterSite
    rw [if_pos]
    simp only [Control.selected, not_and] at sel
    by_cases cur : s.external.current = some pid1
    · simp [cur, sel cur]
    · simp [cur]

private theorem enterSite_test {s : KernelState} (sel : Control.selected s) (pc : s.RIP = 0x400ecf) :
    enterSite s = some (if (s.regValue .rax).msb then .cleanup else .reply) := by
  have notOff : ¬ (s.external.current != some pid1 ||
      !(s.external.task? pid1).any (fun t => t.phase.isUser)) = true := by
    simp [sel.1, sel.2]
  unfold enterSite
  rw [if_neg notOff, pc]
  simp only [show (0x400ecf : BitVec 64).toNat ∉ ReleasePC.failHeaders by decide, ↓reduceIte]
  rfl

/-- `LaunchReturnBranch`: under the cleanup site the JS at `0x400ed2` jumps to `0x4009a6`. -/
theorem launchReturnBranch : LaunchReturnBranch := by
  intro h s w i u es inv site active ipN step
  have ip : s.RIP = 0x400ed2 := BitVec.eq_of_toNat_eq ipN
  have scrubS : Control.scrubContext s = some (Machine.ThreadContext.capture s) :=
    Control.activeContext active.1 active.2
  have pos : parentAt s (launchPath.pc 1) := ⟨_, scrubS, ip⟩
  have cov : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have safe : NoExceptionalIncoming launchPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cov
  have away : ∀ j < launchPath.steps, launchPath.pc (j+1) ≠ 0x400000 := by
    intro j bound
    have test : ∀ k : Fin 1, launchPath.pc (k.val+1) ≠ 0x400000 := by decide +kernel
    exact test ⟨j, bound⟩
  obtain ⟨pre, tail, hist, pcs, visible⟩ := safe.visible_history inv away (k := 1) (Nat.le_refl 1) pos
  obtain ⟨before, test, rest, split, _, record, quiet⟩ := List.filterMap_eq_cons_iff.mp pcs
  have full : h = ((pre ++ before) ++ [test]) ++ rest := by simp [hist, split, List.append_assoc]
  have testMem : test ∈ h := by simp [full]
  obtain ⟨_, src⟩ := Sub.Kept.inv_split inv (show h = (pre ++ before) ++ test :: rest by simp [full])
  obtain ⟨j, run, sel, ip0⟩ := parentInstruction_source record
  have ran := Cleanup.reached_member_step inv.reached testMem
  rw [run] at ran
  obtain ⟨u0, actual, ip1, ext, sf⟩ := launch_test_step src sel ip0 j
  have eq := (Step.Result.next.inj (ran.symm.trans actual)).1
  subst u0
  have selected : Control.selected test.after := by
    unfold Control.selected
    rw [ext]
    exact sel
  have scrub1 : Control.scrubContext test.after = some (Machine.ThreadContext.capture test.after) :=
    Control.activeContext selected.1 selected.2
  -- every later edge is idle and keeps PID 1's visible context
  have idle (e) (mem : e ∈ rest) : parentInstruction e = none := by
    cases who : parentInstruction e with
    | none => rfl
    | some a =>
      have : a ∈ rest.filterMap parentInstruction := List.mem_filterMap.mpr ⟨e, mem, who⟩
      simp [quiet] at this
  have preserve (e) (mem : e ∈ rest) : Control.scrubContext e.after = Control.scrubContext e.before := by
    have member : e ∈ h := full ▸ List.mem_append_right _ mem
    have near : e ∈ tail := split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)
    obtain ⟨left, right, part⟩ := List.append_of_mem member
    obtain ⟨_, atEdge⟩ := Sub.Kept.inv_split inv part
    have ran := Cleanup.reached_member_step inv.reached member
    obtain ⟨_, ctx, found, _⟩ := visible e near
    rw [found]
    exact Census.idle_keeps_scrub Receive.pid1VisibleKept_closed atEdge
      (Sub.Kept.parts_of_inv atEdge).machine ran (idle e mem) found
  have same := Cleanup.reached_observation_across Control.scrubContext (e := test)
    (full ▸ inv.reached) preserve
  have ctxEq : Machine.ThreadContext.capture s = Machine.ThreadContext.capture test.after :=
    Option.some.inj (scrubS.symm.trans (same.trans scrub1))
  -- the edges after the TEST carry no site marker
  have quietSite (e) (mem : e ∈ rest) : enterSite e.before = none := by
    obtain ⟨r1, r2, part⟩ := List.append_of_mem mem
    obtain ⟨_, atEdge⟩ := Sub.Kept.inv_split inv
      (show h = ((pre ++ before) ++ [test] ++ r1) ++ e :: r2 by rw [full, part]; simp)
    have keep : ∀ x ∈ r1, Control.scrubContext x.after = Control.scrubContext x.before :=
      fun x m => preserve x (part ▸ List.mem_append_left _ m)
    have here := Cleanup.reached_observation_across Control.scrubContext (e := test)
      atEdge.reached keep
    rw [scrub1] at here
    exact enterSite_none_at _ here ip1
  have restFold : ∀ (xs : List Edge) (site0 : Site), (∀ e ∈ xs, enterSite e.before = none) →
      xs.foldl (fun site e => (enterSite e.before).getD site) site0 = site0 := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons x xs ih =>
      intro site0 all
      simp only [List.foldl_cons, all x List.mem_cons_self, Option.getD_none]
      exact ih site0 (fun e m => all e (List.mem_cons_of_mem _ m))
  have marker := enterSite_test sel ip0
  have nowNone : enterSite s = none := enterSite_none_at _ scrubS ip
  have siteEq : siteAt h s = if (test.before.regValue .rax).msb then .cleanup else .reply := by
    unfold siteAt
    rw [nowNone, full, List.foldl_append, restFold rest _ quietSite, List.foldl_append]
    simp [marker]
  rw [siteEq] at site
  have msb : (test.before.regValue .rax).msb = true := by
    cases m : (test.before.regValue .rax).msb
    · rw [m] at site; simp at site
    · rfl
  have sfS : (StatusFlags.ofRFLAGS s.RFLAGS).SF = true := by
    have r : s.RFLAGS = test.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS ctxEq
    rw [r, sf]
    exact msb
  rw [js_taken inv active ip sfS step]; rfl

end ProvableZdr.Gate.Proof.Sub.Pid1Sites
