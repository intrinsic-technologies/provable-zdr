import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.Interface
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Selector
import ProvableZdr.Gate.Proof.Pid1Prov.IssueComplete
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Status
import ProvableZdr.Gate.Proof.Launch.AttemptMonitorHistory
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked

/-! # Slice C: `WaitSite` on the source facts (`WaitSiteAt`)

`WaitSite.lean` with the source facts as a premise in place of `Invariant.sourceFacts`: the rows
hold by `Row.holds_regs_src`, and every earlier state takes its source facts from `src_prefix`.
This module sits below `Machine/HistoryInduction.lean`, so the history induction can use it. The
proof below is `WaitSite.lean`'s, unchanged but for those premises.

Each of PID 1's four `wait4` calls (`Request::cleanup` 0x400446, `gate_cleanup` 0x400643, the
collect lane 0x403895, the failure lane 0x4039c2) follows a `kill` of the same caller, and both
take their PID from one callee-saved carrier (`Pid1Prov.Wait4Selector`). The proof:

* at the kill CALL the invariant names the outstanding child (`KillCut.call`), and `rdi` is the
  carrier (`moveToKill`, a kept-since row from the `mov rdi, carrier` just before);
* from the kill CALL to the wait4 SYSCALL the carrier is kept and PID 1 completes no call but the
  kill (`killToWait`, a kept-since row; a completed wait4 would leave PID 1 at 0x400272, which the
  row does not cover), so the child is still outstanding at the issue;
* at the issue `rdi` is the carrier (the wait CALL's setup and the wrapper);
* from the issue to the saved state PID 1 completes no call (`EntryInterval`), so the child is
  still outstanding, and `outstandingChild_eq_active` turns it into the active attempt's child.

The options word is 0 by the measured entry (`Pid1CallRegisters.wait`). -/

namespace ProvableZdr.Gate.Proof.Sub.ChildAssembly
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1OpenSites.Launch Pid1Prov.Wait4Selector

namespace WaitSiteSrcProof

/-! ## The rows -/

/-- From a lane's kill CALL to the wait4 SYSCALL its wait CALL reaches, the carrier is kept. -/
def killToWait (l : Lane) : Row where
  anchors := [⟨l.kill, l.kill, []⟩]
  live := [⟨0x400280, 0x400297, [l.kill]⟩, ⟨l.kill + 5, l.waitCall, []⟩,
    ⟨0x400260, 0x400270, [l.waitCall]⟩]
  regs := [l.carrier]

/-- From a lane's `mov rdi, carrier` to its kill CALL, both registers are kept. -/
def moveToKill (l : Lane) : Row where
  anchors := [⟨l.move, l.move, []⟩]
  live := [⟨l.kill, l.kill, []⟩]
  regs := [.rdi, l.carrier]

theorem killToWait_closed (l : Lane) : (killToWait l).closed = true := by
  cases l <;> decide +kernel

theorem moveToKill_closed (l : Lane) : (moveToKill l).closed = true := by
  cases l <;> decide +kernel

theorem killToWait_holds (l : Lane) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    (killToWait l).Holds h s :=
  Row.holds_regs_src _ (killToWait_closed l) (fun _ mem => nomatch mem) rfl (fun _ mem => nomatch mem)
    inv src

theorem moveToKill_holds (l : Lane) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    (moveToKill l).Holds h s :=
  Row.holds_regs_src _ (moveToKill_closed l) (fun _ mem => nomatch mem) rfl (fun _ mem => nomatch mem)
    inv src

/-- The invariant at the source of an earlier edge (`Kept.inv_split`, which sits in `OfInv`). -/
theorem inv_split {h s w pre x tail} (inv : Invariant installed h s w)
    (split : h = pre ++ x :: tail) : ∃ c, Invariant installed pre x.before c := by
  obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

/-! ## Tools -/

private theorem captureGet (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by
  cases r <;> rfl

private theorem edge_step {h : List Edge} {s : KernelState} (reached : Reached installed h s) :
    ∀ e ∈ h, Engine.step P e.before e.decision = .next e.after e.events := by
  induction reached with
  | boot => simp
  | @snoc pre state d u es _ accepted previous =>
    intro e mem
    rcases List.mem_append.mp mem with early | final
    · exact previous e early
    · obtain rfl := List.mem_singleton.mp final
      exact accepted

/-- The state after the last edge of a reached history. -/
private theorem reached_last {pre : List Edge} {x : Edge} {t : KernelState}
    (r : Reached installed (pre ++ [x]) t) : x.after = t := by
  generalize hh : pre ++ [x] = hist at r
  cases r with
  | boot => simp at hh
  | @snoc hist' k d u es _ _ =>
    obtain ⟨_, last⟩ := List.append_inj' hh rfl
    cases List.singleton_inj.mp last
    rfl

private theorem call_none_of_run {e : Edge} {i : StepInputs} (d : e.decision = .run i) :
    e.call = none := by
  cases c : e.call with
  | none => rfl
  | some c' =>
    rcases Contracts.Attempt.call_cases c with ⟨a, d', _⟩ | ⟨a, d'⟩ <;> rw [d] at d' <;> cases d'

/-- The anchor PC of a row with one single-PC anchor and no crypto returns. -/
private theorem anchor_pc {r : Row} {h0 : List Edge} {e0 : Edge} {pc : Nat}
    (anchors : r.anchors = [⟨pc, pc, []⟩]) (returns : r.returns = []) (anch : r.Anchored h0 e0) :
    e0.before.RIP.toNat = pc := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · rw [anchors, List.mem_singleton] at mem
    subst mem
    exact Nat.le_antisymm hi lo
  · rw [returns] at mem
    cases mem

/-- The entry PID 1 holds when an edge reports its call. -/
private theorem call_entry {e : Edge} {c : Call} (call : e.call = some c) (who : c.tid = pid1) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧
      (task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait) ∧
      c.nr = (Engine.syscallNumber entry.context).toNat ∧
      c.result = (Contracts.Attempt.callValue e.after pid1).map BitVec.toInt := by
  rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩
  · obtain ⟨ref, _, nr, _, res⟩ := Contracts.Attempt.call_reply d call
    obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
    exact ⟨ref.task, ref.entry, who ▸ found, .inl phase, nr, who ▸ res⟩
  · obtain ⟨_, task, entry, w, found, phase, nr, _, res⟩ := Contracts.Attempt.call_resume d call
    exact ⟨task, entry, who ▸ found, .inr ⟨w, phase⟩, nr, who ▸ res⟩

private theorem saved_carries {phase : Task.Phase} {entry other : SyscallEntry}
    (saved : phase = .syscall entry ∨ ∃ wait, phase = .blocked entry wait)
    (carried : Coverage.Carries phase other) : other = entry := by
  rcases saved with rfl | ⟨w, rfl⟩ <;> simp [Coverage.Carries] at carried <;> exact carried.symm

/-- A call value is read off a visible context. -/
private theorem visible_of_value {s : KernelState} {v : BitVec 64}
    (value : Contracts.Attempt.callValue s pid1 = some v)
    (user : ∀ t, s.external.task? pid1 = some t → t.phase = .user → s.external.current = some pid1) :
    ∃ ctx, Control.scrubContext s = some ctx := by
  unfold Contracts.Attempt.callValue at value
  cases row : s.external.task? pid1 with
  | none => simp [row] at value
  | some t =>
    cases ph : t.phase with
    | user =>
      exact ⟨_, Control.activeContext (user t row ph) (by simp [row, ph, Task.Phase.isUser])⟩
    | parked ctx => exact ⟨ctx, Pid1Stack.scrub_of_parked row ph⟩
    | _ => simp [row, ph] at value

/-- A PID-1 call that completes with a result leaves PID 1 visible at the entry's return point. -/
private theorem completed_visible {h s w task entry n} {e : Edge} {c : Call}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events) (call : e.call = some c)
    (found : e.before.external.task? pid1 = some task)
    (saved : task.phase = .syscall entry ∨ ∃ wait, task.phase = .blocked entry wait)
    (result : c.result = (Contracts.Attempt.callValue e.after pid1).map BitVec.toInt)
    (res : c.result = some n)
    (user : ∀ t, e.after.external.task? pid1 = some t → t.phase = .user →
      e.after.external.current = some pid1) (_hs : s = e.after) :
    ∃ ctx, Control.scrubContext e.after = some ctx ∧ ctx.RIP = entry.returnPoint.rip := by
  have noRun : ∀ i, e.decision = .run i → ¬Control.selected e.before := by
    intro i d
    rw [call_none_of_run d] at call
    cases call
  obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Pid1Stack.handlers inv mi step noRun
  rw [res] at result
  obtain ⟨v, value, _⟩ := Option.map_eq_some_iff.mp result.symm
  obtain ⟨ctx, seen⟩ := visible_of_value value user
  rcases frame.visible ctx seen with old | ⟨t, en, v', row, carried, rfl⟩
  · rcases saved with ph | ⟨_, ph⟩ <;>
      simp [Control.scrubContext, found, ph, bind, Option.bind] at old
  · cases Option.some.inj (row.symm.trans found)
    cases saved_carries saved carried
    exact ⟨_, seen, rfl⟩

/-- Edges that complete no PID-1 call, or only a `kill`, keep the outstanding child. -/
private theorem childAfter_keep {o : Option Tid} {x : Edge}
    (keep : ∀ c, x.call = some c → c.tid = pid1 → c.result = none ∨ c.nr = 62) :
    childAfter o x = o := by
  unfold childAfter
  cases hc : x.call with
  | none => rfl
  | some c =>
    simp only
    by_cases who : c.tid = pid1
    · have k := keep c hc who
      simp only [who, ne_eq, not_true_eq_false, ↓reduceIte]
      split <;> simp_all
    · simp [who]

private theorem foldl_keep (xs : List Edge)
    (keep : ∀ x ∈ xs, ∀ c, x.call = some c → c.tid = pid1 → c.result = none ∨ c.nr = 62)
    (o : Option Tid) : xs.foldl childAfter o = o := by
  induction xs generalizing o with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [childAfter_keep (keep y List.mem_cons_self)]
    exact ih (fun z mem => keep z (List.mem_cons_of_mem _ mem)) o

/-! ## At the kill CALL and at the wait CALL, `rdi` is the carrier -/

theorem rdi_at_kill (l : Lane) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s)
    (pc : s.RIP.toNat = l.kill) : s.regValue .rdi = s.regValue l.carrier := by
  obtain ⟨h1, e1, w1, rest1, i1, split1, inv1, dec1, sel1, anch1, regs1, _, _, _⟩ :=
    moveToKill_holds l inv src (ThreadContext.capture s) (.inl (Control.activeContext on.1 on.2))
      ⟨⟨l.kill, l.kill, []⟩, List.mem_singleton_self _,
        show l.kill ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ l.kill ∧ _ from
          ⟨Nat.le_of_eq pc.symm, Nat.le_of_eq pc, List.nil_prefix⟩⟩
  have at1 := anchor_pc rfl rfl anch1
  have step1 : Engine.step P e1.before (.run i1) = .next e1.after e1.events :=
    dec1 ▸ edge_step inv.reached e1 (by rw [split1]; simp)
  have op := seed l inv1.endpoint.refined.machine sel1 (by rw [← at1]; simp) step1
  have kept : l.carrier ≠ .rdi := by cases l <;> decide
  have r1 := regs1 .rdi (by simp [moveToKill])
  have r2 := regs1 l.carrier (by simp [moveToKill])
  rw [← captureGet s .rdi, ← captureGet s l.carrier, r1, r2, op .rdi, op l.carrier, ite_eq_left rfl,
    ite_eq_right kept]
  rfl

private def waitSetup (l : Lane) : Nat × List Census.Prov.Instruction :=
  (l.waitCall, [⟨l.body.getLast!, l.waitCall, .rdi, .copy l.carrier⟩])

private theorem certified (l : Lane) : ∀ op ∈ (waitSetup l).2, op.Certified := by
  intro op hit
  obtain rfl := List.mem_singleton.mp hit
  cases l
  · exact ⟨assignGate F400400.row400443 .rdi (.copy .r14) (fun _ _ _ eff => eff.writes), F400400.step400443⟩
  · exact ⟨assignGate F4005f0.row400640 .rdi (.copy .rbx) (fun _ _ _ eff => eff.writes), F4005f0.step400640⟩
  · exact ⟨assignFast F4011a0P10.row403892 .rdi (.copy .r13) (fun _ _ _ eff => eff.writes),
      F4011a0P10.step403892⟩
  · exact ⟨assignFast F4011a0P10.row4039bf .rdi (.copy .r15) (fun _ _ _ eff => eff.writes),
      F4011a0P10.step4039bf⟩

theorem rdi_at_wait (l : Lane) {h s w} (inv : Invariant installed h s w) (past : PriorTransfers h)
    (machines : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s)
    (ip : s.RIP.toNat = l.waitCall) : s.regValue .rdi = s.regValue l.carrier := by
  have protectedSetup : ProtectedSetup (waitSetup l) := by cases l <;> decide +kernel
  obtain ⟨_, _, _, _, _, values⟩ := registersFromSetup protectedSetup (certified l) inv past machines on ip
  have arg := values .rdi
  have reg := values l.carrier
  cases l <;> exact arg.trans reg.symm

/-! ## From the kill CALL to the wait4 issue -/

private theorem syscall_reached : ∀ row ∈ Coverage.syscallRows, ReleasePC.reached row.1 = true := by
  decide +kernel

private theorem wait_row_site : ∀ row ∈ Coverage.syscallRows, row.2 = 61 → row.1 = 0x400270 := by
  decide +kernel

private theorem killToWait_calls (l : Lane) : ∀ row ∈ Coverage.syscallRows,
    ∀ p ∈ (killToWait l).live ++ (killToWait l).anchors, p.lo ≤ row.1 → row.1 ≤ p.hi →
      row.2 = 62 ∨ row.2 = 61 := by
  cases l <;> decide +kernel

private theorem killToWait_ret (l : Lane) :
    ∀ p ∈ (killToWait l).live ++ (killToWait l).anchors, ¬ (p.lo ≤ 0x400272 ∧ 0x400272 ≤ p.hi) := by
  cases l <;> decide +kernel

/-- Since the kill CALL, PID 1 has completed no call but the kill: a completed wait4 leaves it
at 0x400272, which the row does not cover. -/
theorem rest_keeps (l : Lane) {h s w h0 e0 rest} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x400270) (split : h = h0 ++ e0 :: rest)
    (live : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ (killToWait l).live ++ (killToWait l).anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ x ∈ rest, ∀ c, x.call = some c → c.tid = pid1 → c.result = none ∨ c.nr = 62 := by
  intro x mem c call who
  obtain ⟨pre, post, cut⟩ := List.append_of_mem mem
  have hsplit : h = (h0 ++ e0 :: pre) ++ x :: post := by rw [split, cut]; simp
  obtain ⟨wx, invx⟩ := inv_split inv hsplit
  have mix := (src_prefix src hsplit).machine
  obtain ⟨task, entry, found, saved, nr, result⟩ := call_entry call who
  cases res : c.result with
  | none => exact .inl rfl
  | some n =>
    right
    have measured : Coverage.MeasuredEntry entry := by
      rcases saved with ph | ⟨wait, ph⟩
      · exact mix.pid1Ctx.pending found ph
      · exact mix.pid1Ctx.blocked found ph
    obtain ⟨site, ret, regs, _⟩ := measured
    have issueRIP : (Pid1Prov.savedIssueContext entry).RIP = site := by
      change entry.returnPoint.rip - (2 : BitVec 64) = site
      rw [ret]
      exact BitVec.add_sub_cancel _ _
    have here : Here x.before (Pid1Prov.savedIssueContext entry) := by
      refine .inr ⟨task, entry, found, ?_, rfl⟩
      rcases saved with ph | ⟨w, ph⟩
      · exact .inl ph
      · exact .inr (.inl ⟨w, ph⟩)
    obtain ⟨p, pmem, lo, hi, _⟩ := live pre x post cut _ here
      ((congrArg (fun r : BitVec 64 => ReleasePC.reached r.toNat = true) issueRIP).mpr
        (syscall_reached (site.toNat, _) regs.row))
    rw [issueRIP] at lo hi
    rcases killToWait_calls l _ regs.row p pmem lo hi with kill | wait
    · rw [nr]
      exact kill
    · exfalso
      have siteNat : site.toNat = 0x400270 := wait_row_site _ regs.row wait
      have retNat : entry.returnPoint.rip.toNat = 0x400272 := by
        rw [ret]
        exact (BitVec.toNat_add site 2).trans (by rw [siteNat]; rfl)
      have stepx := edge_step inv.reached x (by rw [hsplit]; simp)
      cases post with
      | nil =>
        have last : x.after = s := reached_last (pre := h0 ++ e0 :: pre) (by
          rw [← hsplit]; exact inv.reached)
        have user := (Sub.KfFields.TaskPhases.of_source inv src).user pid1
        obtain ⟨ctx, seen, rip⟩ := completed_visible invx mix stepx call found saved result res
          (last ▸ user) rfl
        rw [last, Control.activeContext on.1 on.2] at seen
        cases Option.some.inj seen
        have : (0x400270 : Nat) = 0x400272 := by
          rw [← retNat, ← rip]
          change (0x400270 : Nat) = s.RIP.toNat
          rw [pc]
          rfl
        exact absurd this (by decide)
      | cons y post' =>
        have ysplit : h = (h0 ++ e0 :: (pre ++ [x])) ++ y :: post' := by rw [hsplit]; simp
        obtain ⟨wy, invy⟩ := inv_split inv ysplit
        have link : x.after = y.before := reached_last (pre := h0 ++ e0 :: pre) (by
          simpa using invy.reached)
        have user := (Sub.KfFields.TaskPhases.of_source invy (src_prefix src ysplit)).user pid1
        obtain ⟨ctx, seen, rip⟩ := completed_visible invx mix stepx call found saved result res
          (link ▸ user) rfl
        rw [link] at seen
        obtain ⟨q, qmem, qlo, qhi, _⟩ := live (pre ++ [x]) y post' (by rw [cut]; simp) ctx (.inl seen)
          (by rw [rip, retNat]; decide +kernel)
        rw [rip, retNat] at qlo qhi
        exact killToWait_ret l q qmem ⟨qlo, qhi⟩

/-- At PID 1's wait4 SYSCALL, `rdi` names the outstanding child. -/
theorem issue_child {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x400270) :
    ∃ tid, outstandingChild h = some tid ∧ s.regValue .rdi = BitVec.ofNat 64 tid.val := by
  have past : PriorTransfers h := src.extra.transfers
  have archive : FrameArchive h := Pid1Prov.sourceFrameArchive src
  have machines : ∀ e ∈ h, MachineInv e.before := fun e mem => by
    obtain ⟨p, t, cut⟩ := List.append_of_mem mem
    exact (archive p e t cut).1
  obtain ⟨start, ⟨f, head, _, site, _, keep⟩, values⟩ :=
    callerAtIssue (b := (0x400270, Wrappers.pre400270)) (by decide +kernel) (by decide) inv past
      machines on (by rw [pc]; rfl)
  have callers : gateDirectSources (wrapperEntryPC (0x400270, Wrappers.pre400270)).toNat =
      ([.request, .cleanup, .collect, .failure] : List Lane).map Lane.waitCall := by decide +kernel
  obtain ⟨l, _, ip⟩ := List.mem_map.mp (callers ▸ site)
  have rdi : s.regValue .rdi = f.edge.before.regValue .rdi := (values .rdi).trans (keep .rdi (by decide))
  have car : s.regValue l.carrier = f.edge.before.regValue l.carrier := by
    cases l <;> exact (values _).trans (keep _ (by decide))
  obtain ⟨_, _, prior, earlier, frame, selected⟩ := callerArchive inv past machines (List.mem_of_head? head)
  have setup := rdi_at_wait l prior earlier frame selected ip.symm
  have chain : [l.waitCall] <+: callSites h := by
    unfold callSites
    cases cs : callStack h with
    | nil => rw [cs] at head; cases head
    | cons g tail =>
      rw [cs] at head
      cases Option.some.inj head
      exact ⟨tail.map fun f => f.edge.before.RIP.toNat, by simp [ip]⟩
  obtain ⟨h0, e0, w0, rest, i, split, inv0, dec, sel0, anch, regs, _, live, _⟩ :=
    killToWait_holds l inv src (ThreadContext.capture s) (.inl (Control.activeContext on.1 on.2))
      ⟨⟨0x400260, 0x400270, [l.waitCall]⟩, by simp [killToWait],
        show 0x400260 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x400270 ∧ _ from
          ⟨by rw [pc]; decide, by rw [pc]; decide, chain⟩⟩
  have at0 : e0.before.RIP.toNat = l.kill := anchor_pc rfl rfl anch
  obtain ⟨_, q, tid, act, att, elig, child, _, _, arg, _⟩ :=
    inv0.endpoint.refined.kill.call sel0 (by rw [at0]; cases l <;> decide)
  have out0 : outstandingChild h0 = some tid := by
    rw [Launch.outstandingChild_eq_active installed h0 inv0.endpoint.monitor]
    simp [Launch.activeChild, act, att, elig.2.1, child]
  have atKill := rdi_at_kill l inv0 (src_prefix src split) sel0 at0
  have step0 : Engine.step P e0.before (.run i) = .next e0.after e0.events :=
    dec ▸ edge_step inv.reached e0 (by rw [split]; simp)
  obtain ⟨_, _, _, _, _, gprs, _⟩ := Receive.direct_call_exec (dest := 0x400280)
    inv0.endpoint.refined.machine sel0 (by rw [at0]; cases l <;> decide +kernel)
    (by rw [at0]; cases l <;> decide +kernel) step0
  have callKeeps : e0.after.regValue l.carrier = e0.before.regValue l.carrier := by
    cases l
    · exact gprs 14 (by decide)
    · exact gprs 3 (by decide)
    · exact gprs 13 (by decide)
    · exact gprs 15 (by decide)
  have kept := regs l.carrier (by simp [killToWait])
  rw [captureGet] at kept
  refine ⟨tid, ?_, ?_⟩
  · have keepsRest := rest_keeps l inv src on pc split live
    rw [split]
    unfold outstandingChild
    rw [List.foldl_append, List.foldl_cons,
      childAfter_keep (fun c call _ => by rw [call_none_of_run dec] at call; cases call),
      foldl_keep rest keepsRest]
    exact out0
  · rw [rdi, setup, ← car, kept, callKeeps, ← atKill]
    exact arg

end WaitSiteSrcProof

/-- `WaitSite` at a state with source facts. -/
def WaitSiteAt : Prop :=
  ∀ {h s w task entry}, Invariant installed h s w → SourceFacts h s → SavedCall h s task entry 61 →
    ∃ i q tid, Active h i q ∧ q.child = some tid ∧
      (Engine.syscallArguments entry.context).arg1 = BitVec.ofNat 64 tid.val ∧
      (Engine.syscallArguments entry.context).arg3 = 0

open WaitSiteSrcProof in
/-- `waitSite` on the source facts: `wait4` (0x403895, 0x4039c2, and 0x400446 and 0x400643 in the
cleanups) waits for the active attempt's child with no options. -/
theorem waitSite_src : WaitSiteAt := by
  intro h s w task entry inv src saved
  have mi := src.machine
  have measured : Coverage.MeasuredEntry entry := by
    rcases saved.saved with ph | ⟨wait, ph⟩
    · exact mi.pid1Ctx.pending saved.found ph
    · exact mi.pid1Ctx.blocked saved.found ph
  obtain ⟨site, ret, regs, _⟩ := measured
  have opts := (regs.wait saved.number).1
  obtain ⟨pre, first, rest, span⟩ :=
    Contracts.Reply.entry_interval inv.reached ⟨task, saved.found, saved.saved⟩
  obtain ⟨v, prior⟩ := WaitSiteSrcProof.inv_split inv span.split
  have siteEq : site = 0x400270 :=
    BitVec.eq_of_toNat_eq (by
      have := (by decide +kernel : ∀ x ∈ Coverage.syscallRows, x.2 = 61 → x.1 = 0x400270) _ regs.row
        saved.number
      simpa using this)
  have priorSrc := src_prefix src span.split
  obtain ⟨ip, record, origin⟩ := span.issuedSaved prior priorSrc.machine
  have eq : ip = site := (BitVec.add_left_inj (2 : BitVec 64)).mp (origin.symm.trans ret)
  obtain ⟨inputs, run, selected, pc⟩ := parentInstruction_source record
  have atWait : first.before.RIP = 0x400270 := pc.trans (eq.trans siteEq)
  obtain ⟨actual, en, row, phase, issued, _⟩ := stepSpec_of_syscall (pc := 0x400270) (by decide +kernel)
    prior selected atWait (run ▸ span.step)
  have args : Engine.syscallArguments entry.context =
      Engine.syscallArguments (ThreadContext.capture first.before) := by
    obtain ⟨t, hit, pending | ⟨_, blocked⟩⟩ := span.after
    · cases Option.some.inj (row.symm.trans hit)
      cases Task.Phase.syscall.inj (phase.symm.trans pending)
      exact issued.arguments
    · cases Option.some.inj (row.symm.trans hit)
      rw [phase] at blocked
      cases blocked
  obtain ⟨tid, out, rdi⟩ := issue_child prior priorSrc selected atWait
  have quiet : ∀ x ∈ rest, ∀ c, x.call = some c → c.tid = pid1 → c.result = none ∨ c.nr = 62 := by
    intro x mem c call who
    left
    obtain ⟨_, _, _, _, _, result⟩ := call_entry call who
    obtain ⟨t, hit, ph⟩ := (span.continuous x mem).2
    rw [result]
    rcases ph with ph | ⟨_, ph⟩ <;> simp [Contracts.Attempt.callValue, hit, ph]
  have outH : outstandingChild h = some tid := by
    rw [span.split]
    unfold outstandingChild
    rw [List.foldl_append, List.foldl_cons,
      childAfter_keep (fun c call _ => by rw [call_none_of_run run] at call; cases call),
      foldl_keep rest quiet]
    exact out
  rw [Launch.outstandingChild_eq_active installed h inv.endpoint.monitor] at outH
  obtain ⟨i, q, act, att, child⟩ : ∃ i q, (monAt installed h).active = some i ∧
      (monAt installed h).attempts[i]? = some q ∧ q.child = some tid := by
    unfold Launch.activeChild at outH
    cases hA : (monAt installed h).active with
    | none => simp [hA] at outH
    | some i =>
      cases hQ : (monAt installed h).attempts[i]? with
      | none => simp [hA, hQ] at outH
      | some q =>
        simp only [hA, hQ, Option.bind_some] at outH
        split at outH
        · cases outH
        · exact ⟨i, q, rfl, hQ, outH⟩
  refine ⟨i, q, tid, ⟨act, att⟩, child, ?_, opts⟩
  rw [args]
  exact rdi

end ProvableZdr.Gate.Proof.Sub.ChildAssembly
