import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.FdCalls
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Walk
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Effects
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Agree

/-! # Stepping back from an anchor of the boot walk

* `callSites_quiet`: edges that are not PID 1's instructions keep its call stack.
* `complete_row`: the census row of the SYSCALL a carried call returns from.
* `own_back`: at PID 1's instruction at `p`, reached in the census only from `Q`, the instruction
  from `Q` that set its context; the ledger has not changed since that instruction's source.
* `return_effect`: at PID 1's instruction at the return position of a descriptor SYSCALL, the
  reply that set its context: the call (pending, PID 1 current), its result and value, and its
  effect on the ledger (`Effect`).
* `reg_kept`: an instruction keeps the registers its row in `Sub.Kept.regsAt` does not list. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites ForkHistory

/-! ## The call stack across idle edges -/

theorem stackChange_quiet {y : Edge} (quiet : ¬ OwnRun y) : stackChange y = .keep := by
  by_cases run : ∃ i, y.decision = .run i
  · obtain ⟨i, d⟩ := run
    have ns : ¬ Control.selected y.before := fun sel => quiet ⟨i, d, sel⟩
    unfold stackChange
    simp [d, ns]
  · exact stackChange_of_nonrun (fun i eq => run ⟨i, eq⟩)

theorem callStack_quiet (pre : List Edge) : ∀ post : List Edge, (∀ y ∈ post, ¬ OwnRun y) →
    callStack (pre ++ post) = callStack pre := by
  intro post
  induction post generalizing pre with
  | nil => intro _; simp
  | cons y post ih =>
    intro quiet
    have step : pre ++ y :: post = (pre ++ [y]) ++ post := by simp
    rw [step, ih (pre ++ [y]) (fun z mem => quiet z (List.mem_cons_of_mem _ mem)), callStack_snoc,
      stackChange_quiet (quiet y List.mem_cons_self), adjustStack]

theorem callSites_quiet {pre post : List Edge} (quiet : ∀ y ∈ post, ¬ OwnRun y) :
    callSites (pre ++ post) = callSites pre := by
  unfold callSites
  rw [callStack_quiet pre post quiet]

/-! ## Small facts -/

theorem complete_rax (entry : SyscallEntry) (v : BitVec 64) : (entry.complete v).get .rax = v := by
  simp [SyscallEntry.complete, ThreadContext.get, ThreadContext.set]

/-- The census row of the SYSCALL a carried call returns from. -/
theorem complete_row {s : KernelState} (mi : MachineInv s) {task entry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry)
    (v : BitVec 64) : ((Pid1Prov.savedIssueContext entry).RIP.toNat,
        (Engine.syscallNumber entry.context).toNat) ∈ Coverage.syscallRows ∧
      (entry.complete v).RIP.toNat = (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 := by
  obtain ⟨pc, rip, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  obtain ⟨_, small, _⟩ := syscall_fn regs.row
  have issue : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - (2 : BitVec 64) = pc
    rw [rip]
    exact BitVec.add_sub_cancel _ _
  rw [issue]
  refine ⟨regs.row, ?_⟩
  rw [Census.syscallComplete_rip, rip]
  exact Sub.Pid1Stack.add_toNat (pc := pc) (n := 2) (by omega)

theorem row_number {pc n m : Nat} (mem : (pc, n) ∈ Coverage.syscallRows)
    (chk : Coverage.syscallRows.all (fun r => r.1 != pc || r.2 == m) = true) : n = m := by
  have one := List.all_eq_true.mp chk _ mem
  simpa using one

/-- An instruction keeps the registers its register row does not list. -/
theorem reg_kept {pc : Nat} {reg : X86.Syntax.Reg}
    (chk : (regsAt pc).any (fun l => decide (reg ∉ l)) = true) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (ip : s.RIP.toNat = pc)
    (step : Engine.step P s (.run i) = .next u es) : u.regValue reg = s.regValue reg := by
  cases hr : regsAt pc with
  | none => rw [hr] at chk; cases chk
  | some l =>
    rw [hr] at chk
    have notMem : reg ∉ l := by simpa using chk
    exact regSpec_of_regsAt hr inv sel ip step reg notMem

/-- The NSM target survives `TargetKept`. -/
theorem nsm_kept {a b : OpenTarget} (kept : TargetKept a b) (nsm : a = .driver (.nsm 2)) :
    b = .driver (.nsm 2) :=
  (kept.eq ⟨by rw [nsm]; nofun, by rw [nsm]; nofun, by rw [nsm]; nofun⟩).trans nsm

/-! ## Back to the instruction that set PID 1's context -/

/-- At PID 1's instruction at `p`, reached in the census only from `Q` and returned to by no
SYSCALL: the instruction from `Q` that set its context, and the ledger has not changed since its
source. -/
theorem own_back {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) {Q : List Nat} (ok : incomingOnly s.RIP.toNat Q = true)
    (notSys : Coverage.syscallRows.all (fun r => r.1 + 2 != s.RIP.toNat) = true) :
    ∃ pre x post j c, h = pre ++ x :: post ∧ Invariant installed pre x.before c ∧
      SourceFacts pre x.before ∧ x.decision = .run j ∧ Control.selected x.before ∧
      x.before.RIP.toNat ∈ Q ∧ Engine.step P x.before (.run j) = .next x.after x.events ∧
      Control.scrubContext x.after = some (ThreadContext.capture s) ∧
      pid1FdLedger h = pid1FdLedger pre := by
  obtain ⟨pre, x, post, j, split, dj, selX, inQ, set, idle⟩ := setter_own inv src sel ok notSys
  obtain ⟨c, invX⟩ := inv_at inv split
  have stepX := step_at inv split
  rw [dj] at stepX
  refine ⟨pre, x, post, j, c, split, invX, src_at src split, dj, selX, inQ, stepX, set, ?_⟩
  rw [idle_ledger inv src split idle (Control.activeContext sel.1 sel.2)]
  exact pid1FdLedger_snoc_other (by simp [fdReply, dj])

/-- At PID 1's instruction at the return position of a descriptor SYSCALL, reached by no
instruction: the reply that set its context, the call it completed and its effect on the
ledger. -/
theorem return_effect_since_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (ok : incomingOnly s.RIP.toNat [] = true)
    (fdRet : Coverage.syscallRows.all
      (fun r => r.1 + 2 != s.RIP.toNat || decide (r.2 ∈ [2, 3, 41, 293])) = true) :
    ∃ pre x post entry v c, h = pre ++ x :: post ∧ Invariant installed pre x.before c ∧
      (∀ y ∈ x :: post, ¬ OwnRun y) ∧ SourceFacts pre x.before ∧ x.before.external.current = some pid1 ∧
      (∃ t, x.before.external.task? pid1 = some t ∧ t.phase = .syscall entry) ∧
      ThreadContext.capture s = entry.complete v ∧
      ((Pid1Prov.savedIssueContext entry).RIP.toNat, (Engine.syscallNumber entry.context).toNat) ∈
        Coverage.syscallRows ∧
      (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat ∧
      callSites h = callSites pre ∧
      ∃ answers r, Syscalls.execute x.before.external (Engine.syscallNumber entry.context)
          (Engine.syscallArguments entry.context) answers (Engine.cpuInfo P) = .ok r ∧
        r.outcome = .returns v ∧
        (∀ n f, descriptorFile? {x.before with external := r.kernel} pid1 n = some f →
          ∃ g, pid1FdLedger h n = some g ∧ g.status = f.status ∧ TargetKept f.target g.target) ∧
        Effect (Engine.syscallNumber entry.context).toNat (Engine.syscallArguments entry.context)
          v (pid1FdLedger pre) (pid1FdLedger h) := by
  obtain ⟨pre, x, post, old, entry, v, split, notOwn, was, carries, cap, set, idle⟩ :=
    setter_return inv src sel ok
  obtain ⟨xb, xd, xa, xe⟩ := x
  simp only at was set notOwn
  obtain ⟨c, invX⟩ := inv_at inv split
  have srcX := src_at src split
  have stepX := step_at inv split
  simp only at invX srcX stepX
  have calls := fdCallsAt invX srcX
  obtain ⟨row, back⟩ := complete_row srcX.machine was carries v
  have at2 : (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat := by
    rw [← back, ← cap]
    rfl
  have nr : (Engine.syscallNumber entry.context).toNat ∈ [2, 3, 41, 293] := by
    have one := List.all_eq_true.mp fdRet _ row
    simp only [at2, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at one
    exact one
  have ph : old.phase = .syscall entry := by
    rcases carries with ph | ⟨wait, ph⟩ | ⟨code, ph⟩
    · exact ph
    · exact absurd nr (calls.notBlocked old entry wait was ph)
    · exact (srcX.machine.pid1Ctx.not_interrupted was ph).elim
  have cur := calls.current old entry was ph nr
  obtain ⟨cfd, fd⟩ := fdReply_of_complete srcX.machine calls stepX was carries nr set
  obtain ⟨call, answers, r, v', ran, out, shownC, backF, eff⟩ :=
    fdReply_effect invX srcX.machine stepX fd (agree invX srcX)
  have entryEq : call.entry = entry := by
    obtain ⟨t, found, phase⟩ := pendingSyscall_lookup call
    obtain rfl := Option.some.inj (found.symm.trans was)
    rw [ph] at phase
    exact (Task.Phase.syscall.inj phase).symm
  subst entryEq
  have vEq : v' = v := by
    have e1 := shownC _ set
    rw [cap] at e1
    have e2 := congrArg (fun c : ThreadContext => c.get .rax) e1
    simp only [complete_rax] at e2
    exact e2.symm
  subst vEq
  have ledger : pid1FdLedger h = pid1FdLedger (pre ++ [⟨xb, xd, xa, xe⟩]) :=
    idle_ledger inv src split idle (Control.activeContext sel.1 sel.2)
  have quiet : ∀ y ∈ ⟨xb, xd, xa, xe⟩ :: post, ¬ OwnRun y := by
    intro y mem
    rcases List.mem_cons.mp mem with rfl | inPost
    · exact notOwn
    · exact (idle y inPost).2
  have sites : callSites h = callSites pre := split ▸ callSites_quiet quiet
  refine ⟨pre, ⟨xb, xd, xa, xe⟩, post, call.entry, v', c, split, invX, quiet, srcX, cur, ⟨old, was, ph⟩,
    cap, row, at2, sites, answers, r, ran, out, ?_, ?_⟩
  · rw [ledger]
    exact backF
  · rw [ledger]
    exact eff

theorem return_effect_of_agreement (agree : SourceAgreement) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (sel : Control.selected s) (ok : incomingOnly s.RIP.toNat [] = true)
    (fdRet : Coverage.syscallRows.all
      (fun r => r.1 + 2 != s.RIP.toNat || decide (r.2 ∈ [2, 3, 41, 293])) = true) :
    ∃ pre x post entry v c, h = pre ++ x :: post ∧ Invariant installed pre x.before c ∧
      SourceFacts pre x.before ∧ x.before.external.current = some pid1 ∧
      (∃ t, x.before.external.task? pid1 = some t ∧ t.phase = .syscall entry) ∧
      ThreadContext.capture s = entry.complete v ∧
      ((Pid1Prov.savedIssueContext entry).RIP.toNat, (Engine.syscallNumber entry.context).toNat) ∈
        Coverage.syscallRows ∧
      (Pid1Prov.savedIssueContext entry).RIP.toNat + 2 = s.RIP.toNat ∧
      callSites h = callSites pre ∧
      ∃ answers r, Syscalls.execute x.before.external (Engine.syscallNumber entry.context)
          (Engine.syscallArguments entry.context) answers (Engine.cpuInfo P) = .ok r ∧
        r.outcome = .returns v ∧
        (∀ n f, descriptorFile? {x.before with external := r.kernel} pid1 n = some f →
          ∃ g, pid1FdLedger h n = some g ∧ g.status = f.status ∧ TargetKept f.target g.target) ∧
        Effect (Engine.syscallNumber entry.context).toNat (Engine.syscallArguments entry.context)
          v (pid1FdLedger pre) (pid1FdLedger h) := by
  obtain ⟨pre,x,post,entry,v,c,cut,prior,_,rest⟩ := return_effect_since_of_agreement agree inv src sel ok fdRet
  exact ⟨pre,x,post,entry,v,c,cut,prior,rest⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
