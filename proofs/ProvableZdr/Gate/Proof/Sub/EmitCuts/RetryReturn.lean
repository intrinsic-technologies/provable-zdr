import ProvableZdr.Gate.Proof.Sub.EmitCuts.RetryNumber
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.SleepKept
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Census.Prov
open X86 X86Proofs Pid1OpenSites Pid1OpenSites.Kill Pid1OpenSites.NoChild Kept

/-- Source-fact form of the saved-call frame in `Kill.pid1SleepKept_of`. -/
private theorem quiet_carries {h s w d u es task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (found : s.external.task? pid1 = some task) (carry : Coverage.Carries task.phase entry)
    (quiet : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1) :
    ∃ task', u.external.task? pid1 = some task' ∧ Coverage.Carries task'.phase entry := by
  rcases carry with phase | ⟨wait, phase⟩ | ⟨code, phase⟩
  · have cur := MTruncate.pendingCurrent inv src.prefixMachine found phase
    by_cases rep : ∃ a, d = .reply a
    · obtain ⟨a, rfl⟩ := rep
      obtain ⟨c, call, who⟩ := pending_reply_call (u := u) (es := es) (a := a) cur found phase
      exact (quiet c call who).elim
    · obtain ⟨_, kept, _⟩ := pending_nonreply_frame cur found phase (fun a eq => rep ⟨a, eq⟩) step
      exact ⟨task, kept, .inl phase⟩
  · by_cases res : ∃ a, d = .resume pid1 a
    · obtain ⟨a, rfl⟩ := res
      obtain ⟨c, call, who⟩ := blocked_resume_call (u := u) (es := es) (a := a) found phase
      exact (quiet c call who).elim
    · exact Extra.KernelStop.wait4_blocked_kept_of_handlers
        Extra.KernelStop.Wait4Handler.native_handlers inv src step found phase
        (fun a eq => res ⟨a, eq⟩)
  · have saved := src.machine.pid1Ctx.2 task found
    rw [phase] at saved
    exact saved.elim

/-- A PID-1 instruction cannot enter the sleep continuation. The last arrival there therefore
completed the saved call. Its result survives context switches up to the RET.
The predecessor census is the one in `Kill.sleepReturn_of`. -/
theorem sleep_ret_not_interrupted {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x40034b) : s.regValue .rax ≠ -4 := by
  have shown := Control.activeContext sel.1 sel.2
  obtain ⟨pre0, e0, idle0, v0, split0, before0, step0, atE0, changed0, quiet0, _⟩ :=
    last_arrival inv (by decide) (show parentAt s 0x40034b from ⟨_,shown,pc⟩)
  have facts := src_prefix src split0
  cases seen : parentInstruction e0 with
  | some pc0 =>
    exfalso
    obtain ⟨i0, decision0, on0, _⟩ := parentInstruction_source seen
    have ran0 := decision0 ▸ step0
    change Engine.step P e0.before (.run i0) = .next e0.after e0.events at ran0
    cases strict_run_census_at before0 on0 ran0 (facts.extra.stack.toSS.switch.bound on0) with
    | syscall t entry found phase _ =>
      obtain ⟨ctx, vis, _⟩ := atE0
      simp [Control.scrubContext, found, phase, bind, Option.bind] at vis
    | ordinary row cases_ =>
      have selE : Control.selected e0.after := ⟨row.current.trans on0.1, row.task ▸ on0.2⟩
      have dst := (parentAt_selected_eq selE atE0).symm
      rcases cases_ with live | static | ret
      · rcases live_gate_arrival live ran0 atE0 (by decide) (by decide) with silent | ⟨_, _, _, _, _, call⟩
        · have impossible := silent.1
          simp [parentInstruction, on0.1, on0.2] at impossible
        · have crypto : ∀ q ∈ ReleasePC.cryptoCalls, q.2.2 ≠ (0x40034b : BitVec 64).toNat := by
            decide +kernel
          exact crypto _ call.call rfl
      · rcases static with adj | ⟨low, high, br⟩ | repeated | indirect
        · have prev : previousStart (0x40034b : BitVec 64).toNat = some e0.before.RIP.toNat :=
            dst ▸ adj
          have known : previousStart (0x40034b : BitVec 64).toNat = some 0x400349 := by
            decide +kernel
          have at349 : e0.before.RIP.toNat = 0x400349 :=
            (Option.some.inj (prev.symm.trans known))
          have ripE : e0.before.RIP = 0x400349 := BitVec.eq_of_toNat_eq (by rw [at349]; rfl)
          exact MTruncate.runRow_not_syscall before0 on0 row (by rw [ripE]; decide +kernel) ran0
        · have origin := relative_source_listed low high (by decide) (by decide) (dst ▸ br)
          have empty : gateDirectSources (0x40034b : BitVec 64).toNat = [] := by decide +kernel
          rw [empty] at origin
          cases origin
        · exact absurd (dst ▸ repeated) (by decide +kernel)
        · exact absurd (dst ▸ indirect) (by decide +kernel)
      · obtain ⟨f0, older0, stack0, top0⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
          ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) facts.extra.stack.toSS before0 on0
          ret.1 ret.2.1 ret.2.2
        obtain ⟨rip0, _, _⟩ := gate_ret_step before0.endpoint.refined.machine on0 ret.1 ret.2.1
          ret.2.2 ran0
        have top := (facts.extra.liveFrames f0 (stack0 ▸ List.mem_cons_self)).stackTop_eq on0 top0
        have c0 : f0.continuation = 0x40034b := top.symm.trans (rip0.symm.trans dst)
        obtain ⟨_, _, _, _, _, size0⟩ := callStack_origin (stack0 ▸ List.mem_cons_self)
        have sum := MTruncate.cont_toNat size0
        rw [c0] at sum
        exact no_call_ends_at size0 (by simpa using sum.symm)
  | none =>
    have notOwn : ∀ i, e0.decision = .run i → ¬ Control.selected e0.before := fun i run sel0 => by
      simp [parentInstruction, run, sel0.1, sel0.2] at seen
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers before0 facts.machine step0 notOwn
    obtain ⟨ctx, shown0, rip0⟩ := atE0
    rcases frame.visible ctx shown0 with prev | ⟨old, entry, val, found, carries, complete⟩
    · exact (changed0 ⟨seen, ⟨ctx, prev, rip0⟩⟩).elim
    -- the held call is the measured sleep at 0x400349
    obtain ⟨pcE, ret', registers, _⟩ := Coverage.MeasuredEntry.of_carries (facts.machine.pid1Ctx.2 old found)
      carries
    have rp : entry.returnPoint.rip = 0x40034b := by
      rw [← rip0, complete, Census.syscallComplete_rip]
    have pcE' : pcE = 0x400349 := by
      have e2 := ret'.symm.trans rp
      have sub := congrArg (fun x : BitVec 64 => x - 2) e2
      change pcE + 2 - 2 = (0x40034b : BitVec 64) - 2 at sub
      rw [BitVec.add_sub_cancel] at sub
      exact sub.trans (by decide)
    have nr : (Engine.syscallNumber entry.context).toNat = 230 := by
      have row := registers.row
      rw [pcE'] at row
      exact sleep_row row
    obtain ⟨c, call, who⟩ : ∃ c, e0.call = some c ∧ c.tid = pid1 := by
      apply Classical.byContradiction
      intro none_
      obtain ⟨t, found', carry'⟩ := quiet_carries before0 facts step0 found carries
        (fun c obs pid => none_ ⟨c, obs, pid⟩)
      exact not_carries shown0 found' carry'
    obtain ⟨task', entry', found', carries', num⟩ := Pid1Entries.carried_of_call call who
    cases Option.some.inj (found.symm.trans found')
    cases carries_unique carries carries'
    have inHistory : ∀ x ∈ idle0, x ∈ h := fun x m => by rw [split0]; simp [m]
    have after := idle_back (last_segment (e := e0) (split0 ▸ inv.reached)).2
      (fun x m => invs_of inv x (inHistory x m)) (fun x m => src.prefixMachine x (inHistory x m)) quiet0 shown
    have same := Option.some.inj (shown0.symm.trans after)
    have value := Pid1Entries.result_of_visible call who shown0
    rw [same] at value
    change c.result = some (s.regValue .rax).toInt at value
    intro bad
    apply sleep_not_interrupted_of_stop before0 facts.machine facts.extra.stop step0 call who (num.trans nr)
    rw [value,bad]
    rfl

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
