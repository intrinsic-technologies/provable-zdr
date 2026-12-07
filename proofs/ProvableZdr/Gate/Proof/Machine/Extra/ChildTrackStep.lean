import ProvableZdr.Gate.Proof.Machine.Extra.ChildNetwork
import ProvableZdr.Gate.Proof.Machine.Extra.ChildWalk
import ProvableZdr.Gate.Proof.Machine.Extra.HeaderChild
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

/-- The task taking this edge is the incarnation selected by
the history. Its fork, birth row and prefix machine state remain available when
choosing the concrete successor phase. -/
theorem track_child_event {h s w d u es tid} (inv : Invariant installed h s w)
    (mi : MachineInv s) (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h)
    (old : ChildTrack rules h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (childRun : ∀ i, d = .run i → Control.selected s → False)
    (actor : ∀ c, (Edge.mk s d u es).call = some c → c.tid = tid)
    (step : Engine.step P s d = .next u es)
    (advance : ∀ {pre f tail p ph v}, Birth pre f tid p →
      Invariant installed pre f.before v → MachineInv f.before →
      Engine.step P f.before f.decision = .next f.after f.events → Walk rules tid p f.after tail ph s →
      ∃ next, Changes tid ph ⟨s,d,u,es⟩ next ∧ Holds rules tid p next u) :
    ChildTrack rules (h ++ [⟨s,d,u,es⟩]) u := by
  let e : Edge := ⟨s,d,u,es⟩
  apply extend (e := e) old step
  · exact headerNoChild_step_of_run inv mi machines past old.1 (fun i he on => (childRun i he on).elim) step
  · intro _ _ _ _ seen
    exact (other (actor _ seen).symm).elim
  · intro t pre f tail p ph cut birth _ walk tracked _
    have same : t = tid := Option.some.inj (tracked.symm.trans index)
    subst t
    have atFork : (pre ++ f :: tail)[pre.length]? = some f := by simp
    obtain ⟨v,before⟩ := inv.prefix pre.length f (cut ▸ atFork)
    have prior : Invariant installed pre f.before v := by simpa [cut] using before
    exact advance birth prior (machines f (by simp [cut])) (last_segment (cut ▸ inv.reached)).1 walk

/-- Upon collection there is no surviving incarnation to frame. -/
theorem of_no_child {h s} (none : outstandingChild h = none) : ChildTrack rules h s :=
  ⟨fun _ _ _ => none, fun t seen => by rw [none] at seen; contradiction⟩

/-- The network event cannot create or collect a child. It keeps PID 1's
visible context and takes one checked same-phase step for the selected child. -/
theorem track_network {h s u id event es} (old : ChildTrack rules h s)
    (step : Engine.step P s (.network id event) = .next u es) :
    ChildTrack rules (h ++ [⟨s,.network id event,u,es⟩]) u := by
  let e : Edge := ⟨s,.network id event,u,es⟩
  have same : outstandingChild (h ++ [e]) = outstandingChild h := outstandingChild_snoc h e
  have visible := congrArg Control.scrubContext
    (congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step))
  change Control.scrubContext u = Control.scrubContext s at visible
  apply extend (e := e) old step
  · exact fun ctx view pc => same.trans (old.1 ctx (visible ▸ view) pc)
  · intro t args n _ seen
    change none = some _ at seen
    cases seen
  · intro t pre f tail p ph _ _ _ walk _ _
    exact ⟨ph,network_step walk.last step⟩

/-- A successful fork initializes the sole recorded incarnation at the
physical parked row. The pending parent cannot be at the header ingress. -/
theorem track_fork {h s w u answers es} {t : Tid} {args p}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (machines : ∀ e ∈ h, MachineInv e.before) (past : PriorTransfers h) (old : ChildTrack rules h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat t.val)⟩)
    (birth : Birth h ⟨s,.reply answers,u,es⟩ t p) (row : Holds rules t p (.setup 0) u) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  let e : Edge := ⟨s,.reply answers,u,es⟩
  have positive : 0 < t.val := Nat.zero_lt_of_lt birth.2.1
  have index : outstandingChild (h ++ [e]) = some t := by
    rw [outstandingChild_snoc]
    simp [e,childAfter,observed,positive]
  obtain ⟨call,_,_,_⟩ := birth.2.2.2.1
  obtain ⟨_,found,issued⟩ := pendingSyscall_lookup call
  refine ⟨headerNoChild_step inv mi machines past old.1 ?_ step,?_⟩
  · intro active
    have user := active.2
    simp [found,issued,Task.Phase.isUser] at user
  · intro child seen
    have same : child = t := Option.some.inj (seen.symm.trans index)
    subst child
    exact ⟨h,e,[],p,.setup 0,rfl,birth,fun _ _ => by simpa using index,.born row⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
