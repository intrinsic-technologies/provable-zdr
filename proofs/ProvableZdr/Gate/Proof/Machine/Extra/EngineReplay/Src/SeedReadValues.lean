import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedInput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsImageReply
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.InputRead
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.VectorsCleared
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitImageFacts

/-! The values of the committed exec's loader read at the source kernel: its vectors are the
release input, and its process limits are PID 1's boot limits after the five measured
`prlimit64` rows. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedReadValues
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation Sub.SealSite.ChildGate

/-- Copy (`LiveArchive.along`, per-edge form): along a live setup walk either the child has
left setup, or every edge satisfies a property that holds whenever the child is inside on
both sides of the edge. -/
theorem alongGood {base : List Edge} {tid p start tail j s} (other : tid ≠ pid1)
    (walk : Walk rules tid p start tail (.setup j) s)
    (archive : ∀ {pre x post}, tail = pre ++ x :: post → ∃ w, Invariant installed (base ++ pre) x.before w ∧
      SourceFacts (base ++ pre) x.before ∧ outstandingChild (base ++ pre) = some tid)
    (Good : Edge → Prop)
    (advance : ∀ {hist w} (e : Edge), Invariant installed hist e.before w → SourceFacts hist e.before →
      outstandingChild hist = some tid → ¬ Outside e.before tid → ¬ Outside e.after tid →
      Engine.step P e.before e.decision = .next e.after e.events → Good e) :
    Outside s tid ∨ ∀ e ∈ tail, Good e := by
  generalize tag : Phase.setup j = ph at walk
  induction walk generalizing j with
  | born _ => exact .inr (fun _ mem => by cases mem)
  | @step xs a b e prev ran change held ih =>
    subst b
    cases a with
    | setup k =>
      obtain ⟨w,inv,src,live⟩ := archive (pre := xs) (x := e) (post := []) rfl
      by_cases outside : Outside e.after tid
      · exact .inl outside
      have inside : ¬ Outside e.before tid := fun gone => outside (outsideKept inv src other live ran gone)
      have earlier : Outside e.before tid ∨ ∀ x ∈ xs, Good x := by
        apply ih _ rfl
        intro pre x post cut
        apply archive (post := post ++ [e])
        simp [cut]
      refine .inr (fun x mem => ?_)
      rcases List.mem_append.mp mem with old | now
      · exact earlier.resolve_left inside x old
      · rw [List.mem_singleton] at now
        subst now
        exact advance x inv src live inside outside ran
    | reporter k | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

/-- An edge whose target still has the child inside setup does not commit the child's exec. -/
private theorem noExecStep {h w tid} {e : Edge} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (other : tid ≠ pid1) (outside : ¬ Outside e.after tid)
    (ran : Engine.step P e.before e.decision = .next e.after e.events) : executed e tid = false := by
  obtain ⟨s,d,u,es⟩ := e
  dsimp only at inv src outside ran ⊢
  cases d with
  | reply answers =>
    cases hit : executed ⟨s,.reply answers,u,es⟩ tid with
    | false => rfl
    | true =>
      exact (outside (fun t found => .inl (exec_outside_core inv src.machine ran hit
        (fun ref pending number => execPathSrc ref inv src src.machine other pending number) t found))).elim
  | _ => rfl

/-- While the child is alive, PID 1 neither issues nor resumes a `fork`. -/
private theorem noForkStep {h w tid} {e : Edge} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (other : tid ≠ pid1) (inside : ¬ Outside e.before tid) :
    ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False := by
  intro c n found who number _
  obtain ⟨child, live⟩ : ∃ child, e.before.external.task? tid = some child := by
    cases row : e.before.external.task? tid with
    | some t => exact ⟨t,rfl⟩
    | none => exact (inside (fun _ found => by rw [row] at found; cases found)).elim
  obtain ⟨ctid, cnr, args, res⟩ := c
  change ctid = pid1 at who
  change cnr = 57 at number
  subst who number
  rcases Contracts.Attempt.call_cases found with ⟨a,d,_⟩ | ⟨a,d⟩
  · obtain ⟨ref,_,nr,_⟩ := Contracts.Attempt.call_reply d found
    have mem := parentPendingCalls inv src other live ref
    change 57 = _ at nr
    rw [← nr] at mem
    exact absurd mem (by decide)
  · obtain ⟨_,task,entry,wait,lookup,phase,nr,_⟩ := Contracts.Attempt.call_resume d found
    change 57 = _ at nr
    have nums := src.extra.stop.pid1_blocked_number lookup phase
    have numbers : (Engine.syscallNumber entry.context).toNat ∈ [0, 1, 20, 34, 42, 61, 230] := by
      simpa using List.mem_map_of_mem (f := BitVec.toNat) nums
    rw [← nr] at numbers
    exact absurd numbers (by decide)

/-- From the child's fork to its pending exec, PID 1 does not fork again and the child does
not commit an earlier exec. -/
theorem tailClean {h s w tid pre f tail p} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (cut : h = pre ++ f :: tail)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup 3) s) (atEnd : ¬ Outside s tid) :
    (∀ e ∈ tail, ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) ∧
      ∀ e ∈ tail, executed e tid = false := by
  have archive : ∀ {xs x rest}, tail = xs ++ x :: rest → ∃ w, Invariant installed ((pre ++ [f]) ++ xs) x.before w ∧
      SourceFacts ((pre ++ [f]) ++ xs) x.before ∧ outstandingChild ((pre ++ [f]) ++ xs) = some tid := by
    intro xs x rest split
    have split' : h = ((pre ++ [f]) ++ xs) ++ x :: rest := by simp [cut,split]
    obtain ⟨⟨v,inv'⟩,src'⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src split'
    have index := live xs.length (by simp [split])
    exact ⟨v,inv',src',by simpa [split] using index⟩
  have each := (alongGood other walk archive
    (fun e => (∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False) ∧
      executed e tid = false)
    (fun e before facts _ inside outside ran =>
      ⟨noForkStep before facts other inside, noExecStep before facts other outside ran⟩)).resolve_left atEnd
  exact ⟨fun e mem => (each e mem).1, fun e mem => (each e mem).2⟩

/-- The loader read's vectors at the source kernel are the release input. -/
theorem inputOfRead {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid) (v : ExecRead) {ip sp k}
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 59)
    (kernel : v.kernel = s.external) (holds : v.Holds (Engine.syscallArguments call.entry.context) tid ip sp k) :
    v.input = Llama2c.input := by
  obtain ⟨pre, f, tail, p, cut, birth, live, walk⟩ :=
    pending_walk inv src.machine src.extra.childTrack other call nr
  have frame := SetupFrame.along_of_exec inv src other forkSpill forkEngine
    CompleteNoGrowthProof.execNoGrowth outsideKept cut birth live walk
  have state := (frame.resolve_left (OutsideFrame.pending_inside src.machine other call nr)).path
  obtain ⟨S, stable⟩ := execPathSrc call inv src src.machine other pending nr
  have kept : S v.kernel := kernel.symm ▸ stable.1
  have path := stable.2.2 v.kernel kept v.space v.allocation v.path holds.space holds.copied
  obtain ⟨sp, vectors⟩ := state.nativeVectors src.machine other call nr
  obtain ⟨_, argv, env⟩ := ExecNoGrowthProof.facts_of call src.machine other state nr
  have here : NativeVectors v.kernel sp := kernel ▸ vectors
  -- lean-x86: the strings are copied after `execve` may clear the caller's RLIMIT_NPROC flag.
  rcases holds.opening with same | cleared
  · exact here.input_of_read v.copying (holds.copying.trans same) (path.trans (by decide)) argv env holds.input
  · exact (here.cleared holds.current holds.found).input_of_read v.copying (holds.copying.trans cleared)
      (path.trans (by decide)) argv env holds.input

private theorem limitValues :
    SeedCreds.ImageHistory.setters.filterMap SeedCreds.ImageHistory.Setter.limitValue =
      Sub.KfFields.ExecLimits.siteValues := by
  first | rfl | decide

/-- The loader read's process limits are the deployment's inherited limits, given the read's
fresh credentials are the deployment's. -/
theorem limitsOfRead {h s w tid b} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (origin : Origin h s b) (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid)
    (v : ExecRead) {ip sp k} (nr : Engine.syscallNumber call.entry.context = 59)
    (kernel : v.kernel = s.external) (holds : v.Holds (Engine.syscallArguments call.entry.context) tid ip sp k)
    {root sys user} (credentials : v.fresh.credentials = (Llama2c.deployment b.limits root sys user).credentials) :
    v.process.limits = (Llama2c.deployment b.limits root sys user).inherited.limits := by
  obtain ⟨pre, f, tail, p, cut, birth, live, walk⟩ :=
    pending_walk inv src.machine src.extra.childTrack other call nr
  obtain ⟨noFork, noExec⟩ :=
    tailClean inv src other cut live walk (OutsideFrame.pending_inside src.machine other call nr)
  have seen := SeedCreds.ImageHistory.seen_at_exec inv src forkSpill forkEngine call nr cut birth live walk
  have measured := limitValues ▸ seen.limitRows
  have growth : KernelFrame.Grows s.external v.kernel := kernel.symm ▸ .refl
  exact (Sub.KfFields.ExecLimits.image_facts inv src.machine src.prefixMachine origin cut birth walk
    noFork noExec measured growth holds rfl credentials).1

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedReadValues
