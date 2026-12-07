import ProvableZdr.Gate.Contracts.CallSetup.ParkedContext
import ProvableZdr.Gate.TraceProofs.GeneratedPlatformFrame
import LinuxUserProofs.Step.Execution
import ProvableZdr.Gate.Contracts.Launch.ExecHistory
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Proof.Machine.KernelFrame.SignalScan
import X86Proofs.Refine.Regions
import X86Proofs.VM.Refine.Tactic

/-! # Visible-context preservation across non-PID-1 steps

Clean, cycle-free extraction (below `Pid1Phase` in the import graph) showing that any
accepted step with `parentInstruction e = none` keeps `Control.scrubContext` intact:
* `.network`: `scrubContext_network` (no extra premises);
* `.run` (other task): `run_other_keeps_parked`;
* `.schedule`: `schedule_keeps_scrub`;
* `.trigger`, `.reapExternal`: impossible under `MachineInv`;
* `.reply`, `.resume`: `Pid1VisibleKept` (or `CallSetup.visible_parent_peer` when `outstandingChild h = none`). -/

namespace ProvableZdr.Gate.Proof.Census
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- Verbatim `Receive.Pid1VisibleKept` (`Contracts/Receive/ReqEndPrelude.lean`). -/
def Pid1VisibleKept : Prop :=
  ∀ {h s w d u es ctx}, Invariant installed h s w → MachineInv s →
    ((∃ answers, d = .reply answers) ∨ (∃ tid answers, d = .resume tid answers)) →
    Engine.step P s d = .next u es →
    Control.scrubContext s = some ctx → Control.scrubContext u = some ctx

/-- Verbatim `Receive.ReachedMachineInv` (`Contracts/Receive/ReqEndPrelude.lean:92`). -/
def ReachedMachineInv : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s

theorem scrubContext_network {s u : KernelState} {id ev es}
    (step : Engine.step P s (.network id ev) = .next u es) :
    Control.scrubContext u = Control.scrubContext s := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  have tasks : u.external.task? pid1 = s.external.task? pid1 := by
    have h := congrArg (fun z : KernelState => z.external.tasks.get? pid1) view
    simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using h
  have cur : u.external.current = s.external.current := by
    have h := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have cap : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
    have h := congrArg Machine.ThreadContext.capture view
    simpa [EngineProjection.withoutNetworkObjects] using h
  simp only [Control.scrubContext, tasks, cur, cap]

def Pid1PhaseKeptExact (k u : KernelData) : Prop :=
  (u.task? pid1).map Task.phase = (k.task? pid1).map Task.phase ∧
    (u.task? pid1).map Task.process = (k.task? pid1).map Task.process ∧
    (k.current ≠ some pid1 → u.current ≠ some pid1)

theorem phaseExact_refl (k : KernelData) : Pid1PhaseKeptExact k k := ⟨rfl, rfl, id⟩

theorem phaseExact_trans {a b c : KernelData}
    (ab : Pid1PhaseKeptExact a b) (bc : Pid1PhaseKeptExact b c) : Pid1PhaseKeptExact a c :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, fun h => bc.2.2 (ab.2.2 h)⟩

theorem phaseExact_modifyTask_samePhase (k : KernelData) (tid : Tid) (f : Task → Task)
    (hph : ∀ t, (f t).phase = t.phase) (hpr : ∀ t, (f t).process = t.process) :
    Pid1PhaseKeptExact k (k.modifyTask tid f) := by
  refine ⟨?_, ?_, id⟩
  · rw [task?_modifyTask]; split
    · subst tid; cases k.task? pid1 <;> simp [hph]
    · rfl
  · rw [task?_modifyTask]; split
    · subst tid; cases k.task? pid1 <;> simp [hpr]
    · rfl

theorem phaseExact_setTask_other (k : KernelData) (tid : Tid) (t : Task) (ne : tid ≠ pid1) :
    Pid1PhaseKeptExact k (k.setTask tid t) :=
  ⟨by rw [task?_setTask]; simp [ne], by rw [task?_setTask]; simp [ne], id⟩

theorem phaseExact_modifyTask_other (k : KernelData) (tid : Tid) (f : Task → Task) (ne : tid ≠ pid1) :
    Pid1PhaseKeptExact k (k.modifyTask tid f) :=
  ⟨by rw [task?_modifyTask]; simp [ne], by rw [task?_modifyTask]; simp [ne], id⟩

theorem phaseExact_modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process) :
    Pid1PhaseKeptExact k (k.modifyProcess pid f) := by
  unfold KernelData.modifyProcess; exact phaseExact_refl _

theorem phaseExact_retarget (k : KernelData) (tid t mask) :
    Pid1PhaseKeptExact k (k.retargetSignals tid t mask) := by
  have loop {α : Type} (xs : List α) (start : BitVec 64 × KernelData)
      (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (init : Pid1PhaseKeptExact k start.2)
      (each : ∀ x p, Pid1PhaseKeptExact k p.2 →
        match body x p with | .done r | .yield r => Pid1PhaseKeptExact k r.2) :
      Pid1PhaseKeptExact k (forIn xs start body).2 := by
    induction xs generalizing start with
    | nil => exact init
    | cons x xs ih =>
      rw [List.forIn_cons]
      have next := each x start init
      cases tag : body x start with
      | done v => rw [tag] at next; exact next
      | yield v => rw [tag] at next; exact ih _ next
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact phaseExact_refl _
  · apply loop _ _ _ (phaseExact_refl _)
    rintro ⟨id, other⟩ ⟨bits, kernel⟩ kept
    dsimp only
    by_cases noBits : (bits == 0) = true <;>
      simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
      first | exact kept |
      (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
        simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        exact phaseExact_trans kept (phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl)))

theorem phaseExact_beginThread (k : KernelData) (tid t status pf) (ne : tid ≠ pid1) :
    Pid1PhaseKeptExact k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact phaseExact_refl _
  · have first := phaseExact_retarget k tid t (~~~t.blockedSignals)
    split <;> split
    · exact phaseExact_trans first (phaseExact_modifyTask_other _ _ _ ne)
    · exact phaseExact_trans (phaseExact_trans first (phaseExact_modifyTask_other _ _ _ ne))
        (phaseExact_modifyProcess _ _ _)
    · exact phaseExact_trans first (phaseExact_modifyTask_other _ _ _ ne)
    · exact phaseExact_trans (phaseExact_trans first (phaseExact_modifyTask_other _ _ _ ne))
        (phaseExact_modifyProcess _ _ _)

theorem phaseExact_fatal_with_peer {ctx last : Syscalls.Context} {pid status value}
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (otherPid : pid ≠ .namespaceInit)
    (executed : (Syscalls.Exit.fatal pid status).run ctx = .ok (value, last)) :
    Pid1PhaseKeptExact ctx.kernel last.kernel := by
  unfold Syscalls.Exit.fatal at executed
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at executed
  rw [Files.check_init_exit_eq] at executed
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error _ => rw [allowed] at executed; contradiction
  | ok x =>
    cases x
    simp only [allowed, Syscalls.liftRequire, StateT.run_pure, pure_bind] at executed
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
    | error _ => rw [commit] at executed; contradiction
    | ok cpair =>
      obtain ⟨members, mid⟩ := cpair
      have ⟨memEq, midEx⟩ : members = ctx.kernel.threadsInOrder pid ∧
          Pid1PhaseKeptExact ctx.kernel mid.kernel := by
        rw [Files.commit_group_eq] at commit
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at commit
        cases hp : ctx.kernel.process? pid with
        | none => rw [hp] at commit; contradiction
        | some group =>
          rw [hp] at commit; cases commit
          refine ⟨rfl, ?_⟩
          have allOther : ∀ p ∈ ctx.kernel.threadsInOrder pid, p.1 ≠ pid1 := by
            intro p mem eq1
            unfold KernelData.threadsInOrder at mem
            rw [List.mem_mergeSort, List.mem_filter] at mem
            have lookup : ctx.kernel.task? p.1 = some p.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem.1
            have pr : p.2.process = pid := beq_iff_eq.mp mem.2
            obtain ⟨t0, f0, pr0⟩ := init
            rw [eq1] at lookup
            cases Option.some.inj (lookup.symm.trans f0)
            exact otherPid (pr.symm.trans pr0)
          have fold (st : ExitStatus) (xs : List (Tid × Task)) (m : KernelData) (hxs : ∀ p ∈ xs, p.1 ≠ pid1) :
              Pid1PhaseKeptExact m (xs.foldl (fun cur p => Syscalls.Exit.beginThread cur p.1 p.2 st false) m) := by
            induction xs generalizing m with
            | nil => exact phaseExact_refl _
            | cons p tail ih =>
              exact phaseExact_trans (phaseExact_beginThread m p.1 p.2 st false (hxs p List.mem_cons_self))
                (ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
          have h0 : Pid1PhaseKeptExact ctx.kernel
              {ctx.kernel with pendingExecs := ctx.kernel.pendingExecs.filter (fun id _ =>
                !(ctx.kernel.task? id).any (·.process == pid))} := ⟨rfl, rfl, id⟩
          exact phaseExact_trans (phaseExact_trans h0 (phaseExact_modifyProcess _ _ _))
            (fold (group.groupExit.getD status) _ _ allOther)
      rw [commit] at executed
      dsimp only [bind, Except.bind] at executed
      have less : (ctx.kernel.threadsInOrder pid).length < ctx.kernel.tasks.size := by
        obtain ⟨t0, f0, pr0⟩ := init
        have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr f0
        unfold KernelData.threadsInOrder
        rw [List.length_mergeSort, ← Std.TreeMap.length_toList]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨(pid1, t0), mem, by simp [pr0, otherPid.symm]⟩
      have midSize : mid.kernel.tasks.size = ctx.kernel.tasks.size := by
        have begSz (m : KernelData) (id task st pf) :
            (Syscalls.Exit.beginThread m id task st pf).tasks.size = m.tasks.size := by
          have retSz (m : KernelData) (id task mask) :
              (m.retargetSignals id task mask).tasks.size = m.tasks.size := by
            have loopSz {α} (xs : List α) (p : BitVec 64 × KernelData)
                (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
                (each : ∀ x v, match f x v with | .done w | .yield w => w.2.tasks.size = v.2.tasks.size) :
                (forIn xs p f).2.tasks.size = p.2.tasks.size := by
              induction xs generalizing p with
              | nil => rfl
              | cons x xs ih =>
                rw [List.forIn_cons]; have h := each x p
                cases eq : f x p with
                | done v => rw [eq] at h; exact h
                | yield v => rw [eq] at h; exact (ih v).trans h
            unfold KernelData.retargetSignals; dsimp only [Id.run, bind, pure]; split
            · rfl
            · apply loopSz; rintro ⟨_, other⟩ ⟨bits, kernel⟩; dsimp only
              by_cases hb : (bits == 0) = true <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true] <;>
                first | rfl | (by_cases hw : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
                  simp only [hw, ite_true, ite_false, Bool.false_eq_true] <;> first | rfl | exact Std.TreeMap.size_modify)
          unfold Syscalls.Exit.beginThread; dsimp only [Id.run, bind, pure]; split
          · rfl
          · have r := retSz m id task (~~~task.blockedSignals)
            split <;> split <;> exact Std.TreeMap.size_modify.trans r
        rw [Files.commit_group_eq] at commit
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at commit
        cases hp : ctx.kernel.process? pid with
        | none => rw [hp] at commit; contradiction
        | some group =>
          rw [hp] at commit; cases commit
          have foldSz (st : ExitStatus) (xs : List (Tid × Task)) (m : KernelData) :
              (xs.foldl (fun cur p => Syscalls.Exit.beginThread cur p.1 p.2 st false) m).tasks.size = m.tasks.size := by
            induction xs generalizing m with
            | nil => rfl
            | cons p rest ih => exact (ih _).trans (begSz _ _ _ _ _)
          exact foldSz (group.groupExit.getD status) _ _
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [memEq, midSize]; exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at executed
      cases executed
      exact phaseExact_trans midEx ⟨rfl, rfl, fun _ h => by cases h⟩

theorem phaseExact_fatal_delivery {s u : KernelState} {pid status es emitted forced}
    (_root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (otherPid : pid ≠ .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : Pid1PhaseKeptExact s.external u.external := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have facts : Pid1PhaseKeptExact s.external k ∧ k.hostFacts = s.external.hostFacts ∧
      k.tasks = s.external.tasks := by
    unfold k KernelData.clearUnkillable
    repeat' first | exact ⟨phaseExact_refl _, rfl, rfl⟩ | split
  have init' : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?, facts.2.2] using init
  rw [Files.fatal_delivery_eq] at step
  change (match Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step; cases step
    unfold Syscalls.runOutcome at result
    dsimp only [bind, Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value, last⟩ := pair
    split at result <;> try contradiction
    cases result
    exact phaseExact_trans facts.1 (phaseExact_fatal_with_peer init' otherPid executed)

private theorem phaseExact_cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    Pid1PhaseKeptExact k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact phaseExact_refl _
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := h
    exact phaseExact_refl _

theorem phaseExact_copyToUser {k u : KernelData} {addr bytes}
    (ok : k.copyToUser addr bytes = some u) : Pid1PhaseKeptExact k u := by
  have cow_pages (sid : AddressSpaceId) (a cnt : Nat) :
      Pid1PhaseKeptExact k (k.copyFilePages sid a cnt) := by
    have go (p n : Nat) (b : KernelData) :
        Pid1PhaseKeptExact b (KernelData.copyFilePages.go sid b p n) := by
      induction n generalizing p b with
      | zero => exact phaseExact_refl _
      | succ _ ih =>
        rw [KernelData.copyFilePages.go]
        repeat' first | exact phaseExact_refl _ | exact phaseExact_trans (phaseExact_cow_page _ _ _) (ih _ _) | split
    unfold KernelData.copyFilePages
    split <;> first | exact phaseExact_refl _ | apply go
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, _, _, _, _, rfl⟩ := ok
  exact phaseExact_trans (cow_pages task.space addr bytes.length) (phaseExact_refl _)

theorem phaseExact_deliverSignals {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external) (otherTid : t ≠ pid1)
    (otherProc : ∀ task, s.external.task? t = some task → task.process ≠ .namespaceInit)
    (ran : Engine.deliverSignals P s t es intr growth = .next u out) :
    Pid1PhaseKeptExact s.external u.external := by
  have fin {a b : KernelState} {e1 e2 i1}
      (h : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) a e1 i1 = .next b e2) :
      Pid1PhaseKeptExact a.external b.external := by
    rw [Files.finish_signal_eq] at h
    cases i1 with
    | none => cases h; exact phaseExact_refl _
    | some p => cases p; cases h; exact phaseExact_refl _
  have finWake {a b : KernelState} {e1 e2 i1}
      (h : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
        {a with external := if (a.external.task? t).any (·.sharedSignalWake) then
          a.external.modifyTask t fun task => {task with sharedSignalWake := false} else a.external}
        e1 i1 = .next b e2) : Pid1PhaseKeptExact a.external b.external := by
    have hfin := fin h
    dsimp only at hfin
    split at hfin
    · exact phaseExact_trans
        (phaseExact_modifyTask_samePhase a.external t (fun task => {task with sharedSignalWake := false})
          (fun _ => rfl) (fun _ => rfl)) hfin
    · exact hfin
  have userRet {a b : KernelState} {e1 e2}
      (h : Rseq.onUserReturn t (.next a e1) = .next b e2) : Pid1PhaseKeptExact a.external b.external := by
    simp only [Rseq.onUserReturn] at h
    cases r : Rseq.refreshIfNotified a.external t with
    | error stop => rw [r] at h; cases stop <;> contradiction
    | ok k =>
      rw [r] at h; cases h
      unfold Rseq.refreshIfNotified at r
      split at r
      · exact Files.refresh_relation Pid1PhaseKeptExact phaseExact_refl
          (fun h1 h2 => phaseExact_trans h1 h2) phaseExact_copyToUser
          (fun _ _ => phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
          (fun _ _ => phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl)) r
      · cases r; exact phaseExact_refl _
  have upTo (fuel : Nat) : ∀ {a b : KernelState} {e1 e2},
      Files.DeliveryReady a.external →
      (∀ task, a.external.task? t = some task → task.process ≠ .namespaceInit) →
      Engine.deliverSignalsUpTo P fuel a t e1 intr growth = .next b e2 →
      Pid1PhaseKeptExact a.external b.external := by
    induction fuel with
    | zero =>
      intro a b e1 e2 _ _ h
      rw [Engine.deliverSignalsUpTo] at h
      exact finWake h
    | succ fuel ih =>
      intro a b e1 e2 rdy op h
      rw [Engine.deliverSignalsUpTo] at h
      dsimp only at h
      split at h <;> try exact finWake h
      rename_i task isTask
      split at h <;> try exact finWake h
      rename_i info _
      split at h <;> try contradiction
      rename_i proc isProc
      let k := Files.dequeueSignal a.external t task info
      obtain ⟨_, nextRdy⟩ := Files.dequeue_signal_frame (info := info) rdy isTask
      have prior : Pid1PhaseKeptExact a.external k := by
        unfold k Files.dequeueSignal
        split
        · exact phaseExact_trans (phaseExact_setTask_other _ _ _ otherTid)
            (phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
        · exact phaseExact_trans (phaseExact_modifyProcess _ _ _)
            (phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
      have nextOp : ∀ tk, k.task? t = some tk → tk.process ≠ .namespaceInit := by
        intro tk htk
        have eqPr : (k.task? t).map Task.process = (a.external.task? t).map Task.process := by
          unfold k Files.dequeueSignal
          split
          · rw [task?_modifyTask, task?_setTask]; simp [isTask]
          · rw [task?_modifyTask]; simp only [↓reduceIte]
            have mp : (a.external.modifyProcess task.process
                fun p => {p with sharedPending := p.sharedPending.erase info}).task? t = some task := isTask
            rw [mp, isTask]; rfl
        rw [htk, isTask] at eqPr
        exact (Option.some.inj eqPr) ▸ op task isTask
      split at h
      · exact phaseExact_trans prior (ih nextRdy nextOp h)
      · rename_i notIgn
        have isDef : (proc.action info.number).handler = Signal.SIG_DFL := by
          rcases rdy.actions _ _ isProc _ with d | ig
          · exact d
          · simp [Signal.Action.ignores, ig] at notIgn
        simp only [isDef, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
        change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
          Step.Result.next b e2 at h
        by_cases prot : (k.unkillable task.process && !Signal.unblockable info.number) = true
        · rw [ite_eq_left prot] at h
          exact phaseExact_trans prior (ih nextRdy nextOp h)
        · rw [ite_eq_right prot] at h
          cases act : Signal.defaultAction info.number <;> rw [act] at h <;> try contradiction
          exact phaseExact_trans prior (phaseExact_fatal_delivery nextRdy.root
            (Option.map_eq_some_iff.mp nextRdy.init) (op task isTask) h)
  have withRefresh {r : Step.Result}
      (ran' : Rseq.onUserReturn t r = .next u out)
      (each : ∀ v emitted, r = .next v emitted → Pid1PhaseKeptExact s.external v.external) :
      Pid1PhaseKeptExact s.external u.external := by
    cases r with
    | next v emitted => exact phaseExact_trans (each v emitted rfl) (userRet ran')
    | _ => simp [Rseq.onUserReturn] at ran'
  unfold Engine.deliverSignals at ran
  apply withRefresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch
    · exact upTo _ ready otherProc dispatch
    · exact fin dispatch
  · exact fin dispatch

private def attemptedStateLocal : Attempt.Result → Option KernelState
  | .completed s | .syscall s | .trap _ s => some s
  | .gap _ | .reject => none

private theorem classifiedLocal {s u : KernelState} {tid}
    (found : attemptedStateLocal (Attempt.classify tid s) = some u) : s = u := by
  unfold Attempt.classify at found
  repeat' first | exact Option.some.inj found | contradiction | split at found

private theorem attempt_other_phaseExact (platform : Files.GeneratedPlatformFrame)
    {s u : KernelState} {tid} (other : tid ≠ pid1) (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) :
    s.external.current ≠ some pid1 → Pid1PhaseKeptExact s.external u.external := by
  have gen {a b : KernelState} {tsc fault}
      (st : letI : X86.Machine.Bindings := {P.bindings with timestamp := fun {_} => ⟨pure tsc⟩}
        X86.Machine.step a (Attempt.translation fault) Attempt.delivery {} = some (.next b))
      (nc : a.external.current ≠ some pid1) : Pid1PhaseKeptExact a.external b.external := by
    obtain ⟨back, ch⟩ := (platform a b tsc fault st).changes
    rcases ch with heq | ⟨tid', t', trap', hcur, _, _, heq⟩
    · rw [heq]; exact phaseExact_refl _
    · have ne1 : tid' ≠ pid1 := fun eq => nc (hcur.trans (congrArg some eq))
      rw [heq]; exact phaseExact_setTask_other {a.external with backing := back} tid' _ ne1
  have cow {k v : KernelData} {trap} (h : Attempt.repairWrite? k tid trap = some v) :
      Pid1PhaseKeptExact k v := by
    unfold Attempt.repairWrite? at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, t, _, _, _, _, _, mid, copy, rfl⟩ := h
    have cp := phaseExact_cow_page k t.space (trap.cr2.toNat / BackingStore.pageSize)
    rw [copy, Option.getD_some] at cp
    exact phaseExact_trans cp (phaseExact_modifyTask_other _ tid _ other)
  have stk {k v : KernelData} {trap fails} (h : Attempt.growStack? k tid trap fails = some v) :
      Pid1PhaseKeptExact k v := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some h
    have gr : ∀ a b c d e, Pid1PhaseKeptExact k (StackGrowth.grow k a b c d e) :=
      fun a b c d e => by unfold StackGrowth.grow; split <;> exact phaseExact_refl _
    exact phaseExact_trans (gr _ _ _ _ _) (phaseExact_modifyTask_other _ tid _ other)
  have restarting (tsc fault fuel fail bits) (a b : KernelState)
      (found : attemptedStateLocal (Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits a) = some b)
      (nc : a.external.current ≠ some pid1) : Pid1PhaseKeptExact a.external b.external := by
    induction fuel generalizing a fail bits with
    | zero => contradiction
    | succ fuel ih =>
      rw [Attempt.runRestarting] at found
      split at found <;> try contradiction
      split at found <;> try contradiction
      rename_i after executed
      have eqExtA : (attemptState a bits).external = a.external := rfl
      have first : Pid1PhaseKeptExact a.external after.external :=
        eqExtA ▸ gen executed (eqExtA.symm ▸ nc)
      have ncAfter : after.external.current ≠ some pid1 := first.2.2 nc
      cases hk : Attempt.classify tid after with
      | reject | gap _ => simp [hk, attemptedStateLocal] at found
      | completed v =>
        have eqV : after = v := classifiedLocal (u := v) (by rw [hk]; rfl)
        simp only [hk, attemptedStateLocal, Option.some.injEq] at found
        exact found ▸ eqV ▸ first
      | syscall v =>
        have eqV : after = v := classifiedLocal (u := v) (by rw [hk]; rfl)
        simp only [hk, attemptedStateLocal, Option.some.injEq] at found
        exact found ▸ eqV ▸ first
      | trap trap stopped =>
        have eqS : after = stopped := classifiedLocal (u := stopped) (by rw [hk]; rfl)
        rw [hk] at found
        dsimp only at found
        split at found
        · rename_i fixed repaired
          have c1 : Pid1PhaseKeptExact after.external fixed := eqS ▸ cow repaired
          have rest := ih _ _ _ found (c1.2.2 ncAfter)
          exact phaseExact_trans first (phaseExact_trans c1 rest)
        · split at found
          · rename_i fixed grown
            have g1 : Pid1PhaseKeptExact after.external fixed := eqS ▸ stk grown
            have rest := ih _ _ _ found (g1.2.2 ncAfter)
            exact phaseExact_trans first (phaseExact_trans g1 rest)
          · have eqB : stopped = b := Option.some.inj found
            exact eqB ▸ eqS ▸ first
  have done_ : attemptedStateLocal (Attempt.run P s task i) = some u := by
    rcases ran with h | h | ⟨trap, h⟩ <;> simp [h, attemptedStateLocal]
  unfold Attempt.run at done_
  split at done_ <;> try contradiction
  exact restarting _ _ _ _ _ s u done_

theorem run_other_keeps_parked {h s w u es i ctx} (_inv : Invariant installed h s w)
    (mi : MachineInv s) (parked : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .parked ctx)
    (notCur : s.external.current ≠ some pid1)
    (step : Engine.step P s (.run i) = .next u es) :
    (∃ t, u.external.task? pid1 = some t ∧ t.phase = .parked ctx) ∧ u.external.current ≠ some pid1 := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  obtain ⟨_, procs⟩ := mi.procs
  obtain ⟨t0, f0, ph0⟩ := parked
  have exactOf {k : KernelData} (ex : Pid1PhaseKeptExact s.external k) :
      (∃ t, k.task? pid1 = some t ∧ t.phase = .parked ctx) ∧ k.current ≠ some pid1 := by
    have m := ex.1
    simp only [f0, Option.map_some, ph0] at m
    obtain ⟨t', f', ph'⟩ := Option.map_eq_some_iff.mp m
    exact ⟨⟨t', f', ph'⟩, ex.2.2 notCur⟩
  apply exactOf
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    have other : tid ≠ pid1 := fun eq => notCur (curr.trans (congrArg some eq))
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task i with
      | completed next =>
        rw [ran] at step; cases step
        exact attempt_other_phaseExact platform other i task (.inl ran) notCur
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact phaseExact_trans
            (attempt_other_phaseExact platform other i task (.inr (.inl ran)) notCur)
            (phaseExact_setTask_other _ tid _ other)
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          have prior := attempt_other_phaseExact platform other i task (.inr (.inr ⟨fault, ran⟩)) notCur
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes platform i task (.inr (.inr ⟨fault, ran⟩))
          have refProc : ref.task.process ≠ .namespaceInit := by
            have eqPr := threads tid
            rw [Option.get_mem ref.present] at eqPr
            cases orig : s.external.task? tid with
            | none => rw [orig] at eqPr; cases eqPr
            | some origT =>
              rw [orig] at eqPr
              have same := Option.some.inj eqPr
              change ((next.external.task? tid).get ref.present).process ≠ .namespaceInit
              rw [same, procs.leaders tid origT orig]
              intro eqInit
              apply other
              cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eqInit)
          have trapEx : Pid1PhaseKeptExact next.external u.external := by
            unfold Engine.trapped at step
            dsimp only [Id.run, bind, pure] at step
            split at step <;> try contradiction
            rename_i proc present
            split at step <;> try contradiction
            split at step <;> try contradiction
            rename_i sig _
            have forced : Engine.forcedHandler proc ref.task sig = none := by
              have before : s.external.process? ref.task.process = some proc := by
                simpa only [KernelData.process?, groups] using present
              rcases mi.defaultActions _ _ before sig with d | ig
              · simp [Engine.forcedHandler, d]
              · simp [Engine.forcedHandler, ig]
            rw [forced] at step
            obtain ⟨t1, f1, g1, _, _⟩ := mi.pid1.pid1Process.task
            have initNext : ∃ t, next.external.task? pid1 = some t ∧ t.process = .namespaceInit := by
              have eq1 := threads pid1
              simp only [f1, Option.map_some, g1] at eq1
              exact Option.map_eq_some_iff.mp eq1
            exact phaseExact_fatal_delivery (root.trans mi.pid1.pid1Process.rootNamespace)
              initNext refProc step
          exact phaseExact_trans prior trapEx
      | reject | gap => rw [ran] at step; contradiction

theorem schedule_keeps_scrub {h s w u es tid ctx}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es)
    (scrub : Control.scrubContext s = some ctx) :
    Control.scrubContext u = some ctx := by
  obtain ⟨_, procs⟩ := mi.procs
  obtain ⟨t, found, tGroup, tLive, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨p, pFound, pLive, _, _⟩ := mi.pid1.pid1Process.group
  have groupLives : (s.external.process? t.process).bind (·.groupExit) = none := by
    rw [tGroup, pFound]; exact pLive
  by_cases toPid1 : tid = pid1
  · subst toPid1
    by_cases cur : s.external.current = some pid1
    · have same : u = s := by
        have step' := step
        simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
          ite_false, Engine.schedule, Id.run] at step'
        split at step'
        · rename_i refTask _
          simp only [beq_self_eq_true, ite_true] at step'
          cases ph : refTask.task.phase <;> simp only [ph] at step' <;> try contradiction
          all_goals exact (Step.Result.next.inj step').1.symm
        · contradiction
      rw [same, scrub]
    · have parked : t.phase = .parked ctx := by
        cases ph : t.phase <;>
          simp [Control.scrubContext, found, cur, ph, guard, bind, Option.bind, pure] at scrub
        rw [scrub]
      exact (parked_parent_context inv found parked groupLives step).2.trans scrub
  · -- Switching to `tid ≠ pid1`
    have step' := step
    simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
      Bool.false_eq_true, ite_false] at step'
    unfold Engine.schedule at step'
    simp only [Id.run] at step'
    cases ref : s.external.taskAt? tid with
    | none => simp [ref] at step'
    | some refTask =>
      simp only [ref] at step'
      by_cases curTid : (s.external.current == some tid) = true
      · rw [ite_eq_left curTid] at step'
        cases ph : refTask.task.phase <;> simp [ph] at step'
        all_goals obtain ⟨rfl, _⟩ := step'; exact scrub
      · rw [ite_eq_right curTid] at step'
        by_cases busy : (refTask.task.phase == .exec &&
            ((s.external.process? refTask.task.process).bind (·.groupExit)).isNone &&
            !s.external.onlyThread tid refTask.task.process) = true
        · rw [ite_eq_left busy] at step'; contradiction
        · rw [ite_eq_right busy] at step'
          have tidProcNe : refTask.task.process ≠ .namespaceInit := by
            rw [procs.leaders tid refTask.task (TaskAt.lookup refTask)]
            intro eqInit; apply toPid1; cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eqInit)
          have readyS : Files.DeliveryReady s.external :=
            Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
          have finishCase (k : KernelData) (incoming : Option Machine.ThreadContext)
              (intr : Option (BitVec 64 × Syscalls.Errno))
              (hParked : (k.task? pid1).map Task.phase = some (.parked ctx))
              (hInit : (k.task? pid1).map Task.process = some .namespaceInit)
              (hRdy : Files.DeliveryReady k)
              (hTid : k.task? tid = some refTask.task)
              (hf : (Id.run do
                let k := {k with current := some tid}
                if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
                if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
                  match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                      {s with external := k} refTask.task.process status [] false with
                  | .next next events =>
                    if (next.external.task? tid).any (·.exitWork.isSome) then
                      return Step.Result.next {next with external.current := some tid} events
                    return Step.Result.next next events
                  | result => return result
                match incoming with
                | none => return Step.Result.next {s with external := k} []
                | some context =>
                  let k := k.setTask tid {refTask.task with phase := .user}
                  return Engine.deliverSignals P {context.installUser s with external := k} tid [] intr) =
                .next u es) : Control.scrubContext u = some ctx := by
            have ofExactU (ex : Pid1PhaseKeptExact {k with current := some tid} u.external) :
                Control.scrubContext u = some ctx := by
              have hcur : u.external.current ≠ some pid1 :=
                ex.2.2 (fun eq => toPid1 (Option.some.inj eq))
              have ph := ex.1.trans hParked
              obtain ⟨tk, fk, phk⟩ := Option.map_eq_some_iff.mp ph
              simp [Control.scrubContext, fk, phk]
            simp only [Id.run] at hf
            split at hf
            · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
              exact ofExactU (phaseExact_refl _)
            · cases hge : (s.external.process? refTask.task.process).bind (·.groupExit) with
              | some status =>
                simp only [hge] at hf
                cases hkp : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                    {s with external := {k with current := some tid}} refTask.task.process status [] false with
                | next next events =>
                  simp only [hkp] at hf
                  have kpEx := phaseExact_fatal_delivery hRdy.root
                    (Option.map_eq_some_iff.mp hInit) tidProcNe hkp
                  split at hf
                  · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                    exact ofExactU (phaseExact_trans kpEx ⟨rfl, rfl, fun _ eq => toPid1 (Option.some.inj eq)⟩)
                  · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                    exact ofExactU kpEx
                | _ => simp [hkp] at hf
              | none =>
                simp only [hge] at hf
                cases incoming with
                | none =>
                  obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                  exact ofExactU (phaseExact_refl _)
                | some context =>
                  simp only at hf
                  have setEx : Pid1PhaseKeptExact {k with current := some tid}
                      (({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}) :=
                    phaseExact_setTask_other _ tid _ toPid1
                  have rdySet : Files.DeliveryReady
                      (({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}) := by
                    refine ⟨hRdy.root, ?_, hRdy.actions⟩
                    change Option.map Task.process
                      ((({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}).task? pid1) =
                      some .namespaceInit
                    rw [task?_setTask]; simp only [toPid1, Ne.symm toPid1, ↓reduceIte]; exact hRdy.init
                  have opSet : ∀ tk, (({k with current := some tid} : KernelData).setTask tid
                      {refTask.task with phase := .user}).task? tid = some tk → tk.process ≠ .namespaceInit := by
                    intro tk htk
                    rw [task?_setTask] at htk; simp at htk; rw [← htk]; exact tidProcNe
                  exact ofExactU (phaseExact_trans setEx
                    (phaseExact_deliverSignals rdySet toPid1 opSet hf))
          have outgoingCase (incoming : Option Machine.ThreadContext)
              (intr : Option (BitVec 64 × Syscalls.Errno))
              (hout : (Id.run do
                let mut kernel := s.external
                if let some current := kernel.current then
                  let some task := kernel.task? current | return Step.Result.reject
                  match task.phase with
                  | .user =>
                    let out := Machine.ThreadContext.capture s
                    if out.inShadow then return Step.Result.reject
                    if Machine.debugPending s then return Step.Result.gap (.feature "a pending debug trap")
                    if s.CPL != 3 then return Step.Result.reject
                    kernel := kernel.setTask current {Rseq.scheduleRefresh task with phase := .parked out}
                  | .starting _ _ | .exiting _ | .exec => pure ()
                  | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ =>
                    return Step.Result.reject
                let k := {kernel with current := some tid}
                if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
                if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
                  match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                      {s with external := k} refTask.task.process status [] false with
                  | .next next events =>
                    if (next.external.task? tid).any (·.exitWork.isSome) then
                      return Step.Result.next {next with external.current := some tid} events
                    return Step.Result.next next events
                  | result => return result
                match incoming with
                | none => return Step.Result.next {s with external := k} []
                | some context =>
                  let k := k.setTask tid {refTask.task with phase := .user}
                  return Engine.deliverSignals P {context.installUser s with external := k} tid [] intr) =
                .next u es) : Control.scrubContext u = some ctx := by
            simp only [Id.run] at hout
            cases hcur : s.external.current with
            | none =>
              simp only [hcur] at hout
              have parked : t.phase = .parked ctx := by
                cases ph : t.phase <;>
                  simp [Control.scrubContext, found, hcur, ph, guard, bind, Option.bind, pure] at scrub
                rw [scrub]
              exact finishCase s.external incoming intr (by simp [found, parked]) (by simp [found, tGroup])
                readyS (TaskAt.lookup refTask) hout
            | some cid =>
              simp only [hcur] at hout
              cases hct : s.external.task? cid with
              | none => simp only [hct] at hout; contradiction
              | some ctask =>
                simp only [hct] at hout
                have cidNeTid : cid ≠ tid := fun eq => by simp [hcur, eq] at curTid
                by_cases cidIs1 : cid = pid1
                · subst cidIs1
                  cases Option.some.inj (hct.symm.trans found)
                  cases cph : t.phase with
                  | user =>
                    have ctxEq : Machine.ThreadContext.capture s = ctx := by
                      simpa [Control.scrubContext, found, hcur, cph, guard, bind, Option.bind, pure] using scrub
                    simp only [cph] at hout
                    split at hout <;> try contradiction
                    split at hout <;> try contradiction
                    split at hout <;> try contradiction
                    let k' := s.external.setTask pid1 {Rseq.scheduleRefresh t with phase := .parked (Machine.ThreadContext.capture s)}
                    exact finishCase k' incoming intr
                      (by simp [k', task?_setTask, ctxEq])
                      (by simp [k', task?_setTask, Rseq.scheduleRefresh, tGroup])
                      ⟨readyS.root, by simp [k', task?_setTask, Rseq.scheduleRefresh, tGroup], readyS.actions⟩
                      (by simp [k', task?_setTask, toPid1, Ne.symm toPid1, TaskAt.lookup refTask]) hout
                  | starting _ _ | exiting _ | exec =>
                    simp [Control.scrubContext, found, cph, bind, Option.bind] at scrub
                  | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                    simp only [cph] at hout; contradiction
                · have parked : t.phase = .parked ctx := by
                    cases ph : t.phase <;>
                      simp [Control.scrubContext, found, hcur, cidIs1, ph, guard, bind, Option.bind, pure] at scrub
                    rw [scrub]
                  cases cph : ctask.phase with
                  | user =>
                    simp only [cph] at hout
                    split at hout <;> try contradiction
                    split at hout <;> try contradiction
                    split at hout <;> try contradiction
                    let k' := s.external.setTask cid {Rseq.scheduleRefresh ctask with phase := .parked (Machine.ThreadContext.capture s)}
                    exact finishCase k' incoming intr
                      (by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, parked])
                      (by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, tGroup])
                      ⟨readyS.root, by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, tGroup], readyS.actions⟩
                      (by simp [k', task?_setTask, cidNeTid, Ne.symm cidNeTid, TaskAt.lookup refTask]) hout
                  | starting _ _ | exiting _ | exec =>
                    simp only [cph] at hout
                    exact finishCase s.external incoming intr (by simp [found, parked]) (by simp [found, tGroup])
                      readyS (TaskAt.lookup refTask) hout
                  | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                    simp only [cph] at hout; contradiction
          cases rph : refTask.task.phase with
          | parked pctx => simp only [rph, pure_bind] at step'; exact outgoingCase (some pctx) none step'
          | starting _ _ | exiting _ | exec => simp only [rph, pure_bind] at step'; exact outgoingCase none none step'
          | blocked _ _ =>
            simp only [rph] at step'
            by_cases ext : ((s.external.process? refTask.task.process).bind (·.groupExit)).isSome = true
            · simp only [ext, ite_true, pure_bind] at step'
              exact outgoingCase none none step'
            · simp only [ext, ite_false] at step'; contradiction
          | interrupted entry code =>
            simp only [rph, pure_bind] at step'
            exact outgoingCase (some (entry.complete code.result)) (some (entry.context.get .rax, code)) step'
          | user | syscall _ | trapped _ => simp only [rph] at step'; contradiction

/-- Any accepted decision that is not a PID-1 instruction keeps a visible parent context
(`Control.scrubContext s = some ctx`) unchanged. -/
theorem idle_keeps_scrub (visibleKept : Pid1VisibleKept)
    {h s w d u es ctx} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (idle : parentInstruction ⟨s, d, u, es⟩ = none)
    (scrub : Control.scrubContext s = some ctx) :
    Control.scrubContext u = some ctx := by
  cases d with
  | run i =>
    have notSel : ¬ Control.selected s := by
      intro sel
      have hpi : parentInstruction ⟨s, .run i, u, es⟩ = some s.RIP := by
        simp [parentInstruction, sel.1, sel.2]
      rw [idle] at hpi; cases hpi
    cases lookup : s.external.task? pid1 with
    | none => simp [Control.scrubContext, lookup] at scrub
    | some t =>
      cases ph : t.phase with
      | user =>
        by_cases hcur : s.external.current = some pid1
        · exact (notSel ⟨hcur, by simp [lookup, ph, Task.Phase.isUser]⟩).elim
        · simp [Control.scrubContext, lookup, ph, hcur, guard, bind, Option.bind] at scrub
      | parked saved =>
        have hctx : saved = ctx := by
          simpa [Control.scrubContext, lookup, ph, bind, Option.bind, pure] using scrub
        subst hctx
        have notCur : s.external.current ≠ some pid1 := by
          intro hcur
          have step' := step
          simp only [Engine.step, hcur, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at step'
          cases hu : s.external.userExecution? pid1 with
          | none => rw [hu] at step'; contradiction
          | some ex =>
            have h1 := TaskAt.lookup ex.toTaskAt
            have h2 := ex.user
            rw [lookup] at h1
            cases Option.some.inj h1
            simp [ph, Task.Phase.isUser] at h2
        obtain ⟨⟨t', f', ph'⟩, _⟩ := run_other_keeps_parked inv mi ⟨t, lookup, ph⟩ notCur step
        simp [Control.scrubContext, f', ph', bind, Option.bind, pure]
      | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
        simp [Control.scrubContext, lookup, ph, bind, Option.bind] at scrub
  | schedule tid => exact schedule_keeps_scrub inv mi step scrub
  | network id ev => exact (scrubContext_network step).trans scrub
  | reply ans => exact visibleKept inv mi (.inl ⟨ans, rfl⟩) step scrub
  | resume tid ans => exact visibleKept inv mi (.inr ⟨tid, ans, rfl⟩) step scrub
  | trigger id ans =>
    rw [VM.engine_trigger_unarmed id ans mi.timers.unarmed] at step
    contradiction
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    obtain ⟨_, facts⟩ := mi.procs
    rw [reapExternal_rejected facts.parents mi.pid1.pid1Process] at step
    contradiction

end ProvableZdr.Gate.Proof.Census
