import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeLimitPid
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.CompleteNoGrowth

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.LimitPid
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Census
open Extra Extra.ChildTrack Sub.ChildExecPath CallSetup KernelFrame

private abbrev pcs := privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
  ProvableZdr.Gate.Proof.Extra.ChildTrack.pidZeroPcs

private theorem born {pre f tid p} (birth : Birth pre f tid p) (fork : PendingForkAt f.before) :
    HoldsPid f.after tid := by
  obtain ⟨call,_,nr,t,row,phase⟩ := birth.2.2.2.1
  obtain ⟨_,was,issued⟩ := pendingSyscall_lookup call
  have pc := (fork _ _ was issued nr).2.1
  intro r shown active
  simp only [taskResume?,row,Option.bind_eq_bind,Option.bind_some,phase] at shown
  cases Option.some.inj shown
  change call.entry.returnPoint.rip.toNat ∈ pcs at active
  rw [pc] at active
  exact (by decide +kernel : _ ∉ pcs) active |>.elim

private theorem parentRun {h s w u tid i es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : tid ≠ pid1) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (old : HoldsPid s tid) : HoldsPid u tid := by
  have selected : u.external.current = some pid1 := by
    rcases pid1_run_row_or_syscall inv on step with row | ⟨_,_,_,_,issue⟩
    · exact row.current.trans on.1
    · obtain ⟨_,_,eq,_⟩ := Pid1Prov.measuredSyscall_pending inv on issue.site step
      exact eq ▸ on.1
  have same := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) mi other on.1 selected step
  intro r shown
  apply old r
  cases row : u.external.task? tid with
  | none => simp [taskResume?,row] at shown
  | some t =>
    cases ph : t.phase <;> simp [taskResume?,row,← same,ph,selected,on.1,Ne.symm other] at shown ⊢ <;> exact shown

private theorem stepPid {h s w u d es tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (held : Holds rules tid p (.setup j) s) (frame : SetupFrame s tid p)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code)
    (old : HoldsPid s tid) (step : Engine.step P s d = .next u es) : Outside u tid ∨ HoldsPid u tid := by
  by_cases kernel : SetupFrame.KernelDecision s d
  · rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index inside held step kernel
      Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth with outside | path
    · exact .inl outside
    right
    intro r shown active
    cases path.context _ shown with
    | saved prior => exact old _ prior active
    | completed e v prior =>
      have kept : (e.complete v).get .rdi = e.context.get .rdi := Vector.getElem_set_ne (by decide) (by decide) (by decide)
      exact kept.trans (old _ prior active)
    | restarted t e code found ph => exact (plain t e code found ph).elim
  have who {id t} (row : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have choice := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some row))
    simpa only [index,Option.some.injEq] using choice
  right
  cases d with
  | run i =>
    cases sel : s.external.current with
    | none => simp [Engine.step,sel] at step
    | some id =>
      cases user : s.external.userExecution? id with
      | none => simp [Engine.step,sel,user] at step
      | some ref =>
        rcases who (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · exact parentRun inv src.machine other (run_selected sel step) step old
        · exact run held frame old ref step
  | schedule t =>
    have sel : s.external.current = some t := Classical.byContradiction kernel
    obtain ⟨rfl,_⟩ := Procs.schedule_current_identity sel step
    exact old
  | network id ev => exact fun r shown => old r ((PeerView.network step tid).saved ▸ shown)
  | resume id ans =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases who found with parent | child
    · exact (kernel parent).elim
    · subst id
      exact (setup_no_resume src.machine held (fun eq => inside (fun _ _ => .inl eq)) step).elim
  | reply => exact (kernel trivial).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

/-- Induct over the actual setup incarnation, retaining its prefix for the
source and child frame used at the next edge. -/
private theorem walkRows {tid p start tail j s} (walk : Walk rules tid p start tail (.setup j) s)
    (initial : HoldsPid start tid)
    (advance : ∀ {xs e rest k}, tail = xs ++ e :: rest → Walk rules tid p start xs (.setup k) e.before →
      Engine.step P e.before e.decision = .next e.after e.events → Outside e.before tid ∨ HoldsPid e.before tid →
      Outside e.after tid ∨ HoldsPid e.after tid) : Outside s tid ∨ HoldsPid s tid := by
  generalize tag : Phase.setup j = ph at walk
  induction walk generalizing j with
  | born held => exact .inr initial
  | @step xs a b e prev edge change _ ih =>
    subst b
    cases a with
    | setup n =>
      apply advance (rest := []) rfl prev edge
      apply ih _ rfl
      intro pre x rest k split prior ran old
      apply advance (rest := rest ++ [e]) _ prior ran old
      simp [split]
    | reporter _ | engine | retired | engineExit | reporterExit | loaderDeath | killed => cases change

theorem atWalk {h s w tid pre f tail p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (spill : ForkWordSrc 0x447a98 0x44e008) (config : ForkWordSrc 0x44e018 pathAddress)
    (kept : PathState.OutsideKept) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ n ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take n) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) : Outside s tid ∨ HoldsPid s tid := by
  obtain ⟨⟨_,_⟩,atFork⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  apply walkRows walk (born birth atFork.extra.pendingFork)
  intro xs e rest k split prior edge old
  have cut' : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
  obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut'
  have stay (n) (bound : n ≤ xs.length) : outstandingChild ((pre ++ [f]) ++ xs.take n) = some tid := by
    simpa only [split,List.take_append_of_le_length bound] using live n (by simp [split]; omega)
  have index : outstandingChild ((pre ++ [f]) ++ xs) = some tid := by simpa using stay xs.length (Nat.le_refl _)
  by_cases outside : Outside e.before tid
  · exact .inl (kept before facts other index edge outside)
  rcases old with bad | saved
  · exact (outside bad).elim
  rcases SetupFrame.along_uninterrupted_of_exec before facts other spill config
    Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth kept (by simp) birth stay prior with bad | ⟨frame,plain⟩
  · exact (outside bad).elim
  exact stepPid before facts other index outside prior.last frame plain saved edge

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.LimitPid
