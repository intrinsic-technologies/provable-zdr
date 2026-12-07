import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentWait
import ProvableZdr.Gate.Proof.Machine.Fields.Procs

/-!
# A decision of the child before it runs the engine

While the acting child has no engine image, no task of either kernel runs the engine after its
decision: the image frame (`ImageFrame`) keeps every other child absent, and only an exec gives
the actor the engine image. A record whose run is current would give the actor the engine image
(`currentImage`), so every current record's run names an absent task, whose next source is
trivial (`absentSource`). A deadline kill delivered to the actor cuts no record either: the
active attempt's child has not executed (`windowImage`).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.ChildTrack

set_option quotPrecheck false in
local notation "SentKill" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall

/-- The calls of a child's decision keep the outstanding child. -/
theorem childAfter_other {child : Option Tid} {e : Edge} (calls : ∀ c, e.call = some c → c.tid ≠ pid1) :
    childAfter child e = child := by
  unfold childAfter
  cases hc : e.call with
  | none => rfl
  | some c => simp [calls c hc]

/-- A decision acting on one task selects only that task. -/
theorem selected_actor {s d u es} {tid x : Tid} (act : actor s d = some tid)
    (picked : ChildSink.selected x ⟨s,d,u,es⟩ = true) : x = tid := by
  cases d <;> simp_all [actor,ChildSink.selected]

/-- A decision of the child that has not run the engine retains the engine replay. -/
theorem preExecChildStepFromSource (frame : SourceImageFrame) {h s w d u es tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (act : actor s d = some tid) (child : tid ≠ pid1)
    (found : s.external.task? tid = some t) (live : t.exitWork = none)
    (notEngine : childExecutable s tid ≠ some 4)
    (noExec : ∀ x, executed ⟨s,d,u,es⟩ x = false) (clear : u.external.notifyingChild = none) :
    EngineReplay (h ++ [⟨s,d,u,es⟩]) u := by
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have calls (c : Call) (hc : (Edge.mk s d u es).call = some c) : c.tid ≠ pid1 := by
    have who := call_actor hc
    rw [act] at who
    cases Option.some.inj who
    exact child
  have memTid : tid ∈ s.external.tasks :=
    Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have only (x : Tid) (ne : x ≠ pid1) (row : (s.external.task? x).isSome) : x = tid := by
    have memX : x ∈ s.external.tasks := Std.TreeMap.mem_iff_isSome_getElem?.mpr row
    have hx := (facts.domain.task x memX).resolve_left ne
    have ht := (facts.domain.task tid memTid).resolve_left child
    exact Option.some.inj (hx.trans ht.symm)
  have absentAt (x : Tid) (ne : x ≠ pid1) (other : x ≠ tid) : s.external.task? x = none := by
    cases row : s.external.task? x with
    | none => rfl
    | some _ => exact (other (only x ne (by simp [row]))).elim
  have image (x : Tid) (ne : x ≠ pid1) : ImageStep ⟨s,d,u,es⟩ x :=
    frame inv src ne step (fun c n hc parent _ _ => calls c hc parent)
  have noEngineAfter (x : Tid) (t' : Task) (ne : x ≠ pid1) (row : u.external.task? x = some t')
      (engine : childExecutable u x = some 4) : False := by
    rcases (image x ne).origin engine with old | hit
    · have some : (s.external.task? x).isSome := by
        cases r : s.external.task? x with
        | none => simp [childExecutable,r] at old
        | some _ => rfl
      have same := only x ne some
      subst same
      exact notEngine old
    · rw [noExec] at hit
      cases hit
  apply retainedRowsStepWith inv src.extra.replay
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c hc parent => (calls c hc parent).elim)
  · intro x out
    rw [outstandingChild_snoc,childAfter_other calls] at out
    exact out
  · intro x t' i ne row _ engine
    exact (noEngineAfter x t' ne row engine).elim
  · intro x t' ne row _ engine
    exact (noEngineAfter x t' ne row engine).elim
  · intro x ne relevant win
    rcases relevant with ⟨t',row,_,engine⟩ | ⟨i,q,y,attempt,active,childAt,mem,hit⟩
    · exact (noEngineAfter x t' ne row engine).elim
    · by_cases same : x = tid
      · subst same
        exact (notEngine (windowImageFromSource frame inv src attempt active childAt mem hit found live)).elim
      · apply ignoredCut win
        · change Option.any _ _ = false
          cases hc : (Edge.mk s d u es).call with
          | none => rfl
          | some c => simp [calls c hc]
        · exact noDeliveryOfAbsent (absentAt x ne same)
  · exact noExec
  · intro x t' ne row _ engine
    exact (noEngineAfter x t' ne row engine).elim
  · intro x lo picked
    have same := selected_actor act picked
    subst same
    exact ((inv.endpoint.refined.lifetime.domain.task x memTid).resolve_left child).symm
  · intro i q run joint b req weights loaded past solo rec cur launch pre source
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have other : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    by_cases same : run.tid = tid
    · rw [same] at cur
      exact (notEngine (same ▸ currentImageFromSource frame inv src rec (same ▸ cur) (same ▸ found) live)).elim
    · have gone := absentAt run.tid other same
      have goneU := (image run.tid other).absent gone
      have keep : appendSelected run ⟨s,d,u,es⟩ = run := by
        have skip : ChildSink.selected run.tid ⟨s,d,u,es⟩ = false := by
          cases picked : ChildSink.selected run.tid ⟨s,d,u,es⟩ with
          | false => rfl
          | true => exact (same (selected_actor act picked)).elim
        simp [appendSelected,skip]
      rw [keep]
      exact ⟨past,solo,pre,absentSource goneU clear⟩

/-- A reply to the child before it runs the engine retains the engine replay. -/
theorem preExecChildReplyFromSource (frame : SourceImageFrame) {h s w answers u es tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (current : s.external.current = some tid)
    (child : tid ≠ pid1) (found : s.external.task? tid = some t) (live : t.exitWork = none)
    (notEngine : childExecutable s tid ≠ some 4) (noExec : ∀ x, executed ⟨s,.reply answers,u,es⟩ x = false)
    (step : Engine.step P s (.reply answers) = .next u es) :
    EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨_,factsU⟩ := Fields.Procs.step_reply inv src.machine step
  exact preExecChildStepFromSource frame inv src step current child found live notEngine noExec factsU.noNotification

/-- A reply to PID 1 (`AdvanceParentReply`). -/
def AdvanceParentReply : Prop :=
  ∀ {h s w answers u es}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

/-- A reply to a child that runs the engine or has begun exit (`AdvanceEngineReply`). -/
def AdvanceEngineReply : Prop :=
  ∀ {h s w answers u es tid t}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some tid → tid ≠ pid1 → s.external.task? tid = some t →
    (t.exitWork = none → childExecutable s tid = some 4) →
    (∀ x, executed ⟨s,.reply answers,u,es⟩ x = false) →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

/-- Every reply without an exec: PID 1's, the engine's and an exiting child's are the named
cases; the child's before its exec is `preExecChildReply`. -/
theorem advanceReplyOfFromSource (frame : SourceImageFrame) (parent : AdvanceParentReply) (engine : AdvanceEngineReply) :
    AdvanceReply := by
  intro h s w answers u es tid inv src current noExec step
  by_cases init : tid = pid1
  · subst tid
    exact parent inv src current noExec step
  · obtain ⟨_,facts⟩ := src.machine.procs
    have valid := facts.tasks
    have member : tid ∈ s.external.tasks := by
      unfold KernelData.tasksValid at valid
      simp only [Bool.and_eq_true,current,Option.all_some,Std.TreeMap.contains_iff_mem] at valid
      exact Std.TreeMap.contains_iff_mem.mp valid.1.1.1.1
    obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp member)
    by_cases pre : t.exitWork = none ∧ childExecutable s tid ≠ some 4
    · exact preExecChildReplyFromSource frame inv src current init found pre.1 pre.2 noExec step
    · refine engine inv src current init found ?_ noExec step
      intro live
      exact Classical.byContradiction fun other => pre ⟨live,other⟩

/-- Instruction edits keep the idle-notification slot. -/
theorem runEdits_notify {k u : KernelData} (edits : KernelFrame.RunEdits k u) :
    u.notifyingChild = k.notifyingChild := by
  induction edits with
  | generated frame =>
    obtain ⟨_, rfl | ⟨_,_,_,_,_,_,rfl⟩⟩ := frame.changes <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grew =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grew
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | @groupExit k pid proc sig _ _ =>
    have keep := KernelFrame.Stored.groupExit k pid proc (.killed sig true) (k.threadsInOrder pid)
    have eq := congrArg KernelData.notifyingChild keep.fields
    exact eq
  | trans _ _ h k => exact k.trans h

/-- A run of the child before it runs the engine retains the engine replay. -/
theorem preExecChildRunFromSource (frame : SourceImageFrame) {h s w input u es tid t}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (current : s.external.current = some tid)
    (child : tid ≠ pid1) (found : s.external.task? tid = some t) (live : t.exitWork = none)
    (notEngine : childExecutable s tid ≠ some 4) (step : Engine.step P s (.run input) = .next u es) :
    EngineReplay (h ++ [⟨s,.run input,u,es⟩]) u := by
  obtain ⟨_,facts⟩ := src.machine.procs
  have clear : u.external.notifyingChild = none :=
    (runEdits_notify (KernelFrame.run_edits src.machine step)).trans facts.noNotification
  exact preExecChildStepFromSource frame inv src step current child found live notEngine
    (fun x => by simp [executed,Id.run] <;> rfl) clear

/-- A run of PID 1 that is not a direct pass (`AdvanceParentRun`). -/
def AdvanceParentRun : Prop :=
  ∀ {h s w input u es}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → ¬ DirectParentRun s input →
    Engine.step P s (.run input) = .next u es → EngineReplay (h ++ [⟨s,.run input,u,es⟩]) u

/-- A run of a child that runs the engine or has begun exit, other than a direct or completed
pass (`AdvanceEngineRun`). -/
def AdvanceEngineRun : Prop :=
  ∀ {h s w input u es tid t}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some tid → tid ≠ pid1 → s.external.task? tid = some t →
    (t.exitWork = none → childExecutable s tid = some 4) →
    ¬ DirectChildRun s input → ¬ CompletedChildRun s input →
    Engine.step P s (.run input) = .next u es → EngineReplay (h ++ [⟨s,.run input,u,es⟩]) u

/-- Every remaining run: PID 1's and the engine's are the named cases; the child's before its
exec is `preExecChildRun`. -/
theorem advanceRunOfFromSource (frame : SourceImageFrame) (parent : AdvanceParentRun) (engine : AdvanceEngineRun) :
    AdvanceRun := by
  intro h s w input u es tid inv src current direct directParent completed step
  by_cases init : tid = pid1
  · subst tid
    exact parent inv src current directParent step
  · obtain ⟨_,facts⟩ := src.machine.procs
    have valid := facts.tasks
    have member : tid ∈ s.external.tasks := by
      unfold KernelData.tasksValid at valid
      simp only [Bool.and_eq_true,current,Option.all_some,Std.TreeMap.contains_iff_mem] at valid
      exact Std.TreeMap.contains_iff_mem.mp valid.1.1.1.1
    obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp member)
    by_cases pre : t.exitWork = none ∧ childExecutable s tid ≠ some 4
    · exact preExecChildRunFromSource frame inv src current init found pre.1 pre.2 step
    · refine engine inv src current init found ?_ direct completed step
      intro live
      exact Classical.byContradiction fun other => pre ⟨live,other⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
