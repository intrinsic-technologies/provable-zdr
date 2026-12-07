import ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupKernelOperands
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRunFrameSource
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.ExecReplyPath

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack CallSetup KernelFrame
open Sub.ExecIsolation.ExecReplyPathProof

private def Uninterrupted (s : KernelState) (tid : Tid) : Prop :=
  ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code

private theorem no_wait {s tid p j} (plain : Uninterrupted s tid) (held : Holds rules tid p (.setup j) s)
    (inside : ¬ Outside s tid) {t e} (hit : s.external.task? tid = some t) (wait : ChildWaiting t.phase e) : False := by
  rcases wait with ⟨w, blocked⟩ | ⟨code, intr⟩
  · have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
    have saved : taskResume? s tid = some (entryView e) := by simp [taskResume?, entryView, hit, blocked]
    have pos : e.returnPoint.rip.toNat = 0x4001b6 ∨ e.returnPoint.rip.toNat = 0x400170 := by
      rcases held.1.2 gate _ _ _ hit blocked with ⟨pc, _⟩ | ⟨pc, _⟩
      · exact .inl (congrArg BitVec.toNat pc)
      · exact .inr (congrArg BitVec.toNat pc)
    rcases setup_pending_site held saved rfl with dup | ⟨wrap, member, addr, _⟩
    · change e.returnPoint.rip.toNat = 0x400192 at dup
      rw [dup] at pos; rcases pos with bad | bad <;> contradiction
    · change e.returnPoint.rip.toNat = wrap.sys + 2 at addr
      rw [addr] at pos
      exact (by decide +kernel : ∀ w ∈ postWrappers, ¬ (w.sys + 2 = 0x4001b6 ∨ w.sys + 2 = 0x400170)) _ member pos
  · exact plain t e code hit intr

private theorem uninterrupted_run {s u tid p j i es} (plain : Uninterrupted s tid) (held : Holds rules tid p (.setup j) s)
    (inside : ¬ Outside s tid) (mi : MachineInv s) (step : Engine.step P s (.run i) = .next u es) :
    Uninterrupted u tid := by
  have transfer {k : KernelData} (kept : ChildKept s.external k) {t e code}
      (found : k.task? tid = some t) (phase : t.phase = .interrupted e code) : False := by
    obtain ⟨old, hit, fields⟩ := kept.tasks _ _ found
    exact no_wait plain held inside hit (fields.2.2.2.1 e (.inr ⟨code, phase⟩))
  intro t e code found phase
  rcases (KernelFrame.run mi step).tasks with kept | ⟨actor, mid, caller, entry, _, kept, _, eq⟩
  · exact transfer kept found phase
  · rw [eq, task?_setTask] at found
    split at found
    · cases found; cases phase
    · exact transfer kept found phase

private theorem kernel_step {h s w u d es tid p j} (old : PathState s tid) (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (index : outstandingChild h = some tid)
    (inside : ¬ Outside s tid) (held : Holds rules tid p (.setup j) s) (step : Engine.step P s d = .next u es)
    (kind : KernelDecision s d) (noGrowth : ExecNoGrowth) : Outside u tid ∨ KernelPath s u tid := by
  have actor {id t} (found : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have who := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some found))
    simpa only [index, Option.some.injEq] using who
  cases d with
  | schedule t => exact .inr (old.schedule_frame src.machine other held step)
  | resume id ans =>
    have same : id = pid1 := kind
    subst id
    exact .inr (old.parent_resume_frame src other held step)
  | reply ans =>
    cases KernelFrame.reply src.machine step with
    | @syscall id call r pending ran done_ =>
      rcases actor (TaskAt.lookup call.toTaskAt) with a | a
      · subst id
        exact .inr (old.parent_reply_frame inv src other index held call.selected step)
      · subst id
        have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
        have allowed := setup_call_numbers src.machine other held gate call
        rcases (by decide : ∀ n ∈ ([33,117,119,302,59] : List Nat), n ∈ ([33,117,119] : List Nat) ∨
          n = 302 ∨ n = 59) _ allowed with admin | limit | exec
        · exact .inr (old.child_admin_frame src.machine other held call pending admin ran done_)
        · exact .inr (old.child_limit_frame src.machine other held call pending (BitVec.eq_of_toNat_eq limit) ran done_)
        have nr : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq exec
        cases out : r.outcome with
        | executes ip sp => exact .inl (executes_outside inv src.machine other old call nr ran out done_)
        | exits => exact .inl (exits_outside out done_)
        | blocked => exact (not_blocked call src.machine nr ran out).elim
        | restores ctx fp => exact ((KernelFrame.childExecveFilesFilters src.machine call nr ran).2 ctx fp out).elim
        | returns v =>
          have returned := returns_kernel call src.machine nr (noGrowth call src other old pending nr) ran out
          obtain ⟨entry, memory⟩ := returns_frame call returned
          exact .inr (old.child_return_frame src.machine other held call pending ran out entry memory done_)
    | @exit id task work r current found phase =>
      rcases actor found with a | a
      · subst id; exact .inr (old.parent_reply_frame inv src other index held current step)
      · subst id
        apply False.elim (inside ?_)
        intro t hit
        cases Option.some.inj (found.symm.trans hit)
        exact .inr ⟨work, phase⟩
    | start _ found phase => exact (src.extra.prefixRest.noStarting _ _ _ _ found phase).elim
  | run _ | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => cases kind

private theorem nonkernel_uninterrupted {h s u d es tid j p} (src : SourceFacts h s) (old : Uninterrupted s tid)
    (inside : ¬ Outside s tid) (held : Holds rules tid p (.setup j) s) (step : Engine.step P s d = .next u es)
    (domain : ∀ id task, s.external.task? id = some task → id = pid1 ∨ id = tid)
    (off : ¬ KernelDecision s d) : Uninterrupted u tid := by
  cases d with
  | run _ => exact uninterrupted_run old held inside src.machine step
  | schedule id =>
    by_cases same : s.external.current = some id
    · obtain ⟨rfl, _⟩ := Procs.schedule_current_identity same step
      exact old
    · exact (off same).elim
  | network id ev =>
    exact fun t e code found => old t e code ((PeerView.network step tid).task ▸ found)
  | reply => exact (off trivial).elim
  | resume id ans =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases domain id _ found with parent | child
    · exact (off parent).elim
    · subst id
      have gate : childExecutable s tid ≠ some 4 := fun eq => inside (fun _ _ => .inl eq)
      exact (setup_no_resume src.machine held gate step).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

/-- The setup induction carries the absence of an interrupted syscall from birth. A distinct
task's reply or retry cannot introduce one, and the setup child itself cannot resume a blocked
reporter syscall. Thus every kernel context preserves the number required by its wrapper. -/
theorem along_uninterrupted_of_exec {h s w tid j} (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (spill : ForkWordSrc 0x447a98 0x44e008) (config : ForkWordSrc 0x44e018 pathAddress)
    (noGrowth : ExecNoGrowth) (kept : PathState.OutsideKept)
    {pre f tail p} (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) : Outside s tid ∨ SetupFrame s tid p ∧
      (∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code) := by
  obtain ⟨⟨_, prior⟩, origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have fork := (last_segment (cut ▸ inv.reached)).1
  obtain ⟨_, afterFork⟩ := Contracts.Reply.after_edge inv cut
  have bytes := birth_bytes_src spill config prior origin birth fork
  have born : SetupFrame f.after tid p := ⟨.born prior origin afterFork birth fork bytes,
    .born birth origin.extra.pendingFork, birth.savedOperands origin.extra.pendingFork⟩
  have plain : Uninterrupted f.after tid := by
    obtain ⟨_, _, _, child, found, parked⟩ := birth.2.2.2.1
    intro t e code hit ph
    cases Option.some.inj (found.symm.trans hit)
    cases parked.symm.trans ph
  have small := (birth.statusFd_bounds prior origin.machine fork).2
  have result : Outside s tid ∨ SetupFrame s tid p ∧ Uninterrupted s tid := by
    apply (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.LiveArchive ProvableZdr.Gate.Proof.Sub.ChildExecPath.along)
      (base := pre ++ [f]) walk ?_ (fun _ x => Outside x tid ∨ SetupFrame x tid p ∧ Uninterrupted x tid) (.inr ⟨born, plain⟩)
    · intro hist w' v' k n e before facts after_ index held next step _ old
      by_cases outside : Outside e.before tid
      · exact .inl (kept before facts other index step outside)
      rcases old with bad | ⟨frame, clean⟩
      · exact (outside bad).elim
      by_cases kernel : KernelDecision e.before e.decision
      · rcases kernel_step frame.path before facts other index outside held step kernel noGrowth with end_ | row
        · exact .inl end_
        refine .inr ⟨row.operands frame held next (fun t en => clean t en _), ?_⟩
        intro t en c found ph
        obtain ⟨b, was, intr⟩ := row.interrupted t en c found ph
        exact clean b en c was intr
      · rcases frame.advance before facts after_ other index outside held next step small
          (fun hit => (kernel hit).elim) (execReplyPath_of noGrowth) with end_ | row
        · exact .inl end_
        refine .inr ⟨row, nonkernel_uninterrupted facts clean outside held step ?_ kernel⟩
        intro id task found
        have who := before.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
          (Option.isSome_of_eq_some found))
        simpa only [index, Option.some.injEq] using who
    · intro xs x rest split
      have at_ : h = ((pre ++ [f]) ++ xs) ++ x :: rest := by simp [cut, split]
      obtain ⟨⟨v, before⟩, facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
        ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src at_
      exact ⟨v, before, facts, by simpa [split] using live xs.length (by simp [split]), Contracts.Reply.after_edge inv at_⟩
  exact result

theorem along_of_exec {h s w tid j} (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (spill : ForkWordSrc 0x447a98 0x44e008) (config : ForkWordSrc 0x44e018 pathAddress)
    (noGrowth : ExecNoGrowth) (kept : PathState.OutsideKept)
    {pre f tail p} (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) : Outside s tid ∨ SetupFrame s tid p :=
  (along_uninterrupted_of_exec inv src other spill config noGrowth kept cut birth live walk).imp_right And.left

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame


namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser Sub.ChildExecPath Sub.ExecIsolation.ExecReplyPathProof

/-- The setup kernel steps are discharged at the actual archived sources. The remaining setup
inputs are PID-1's two words, the execve copy bound, and the outside-child lifetime frame. -/
theorem preExecRunOperands_of_reporter {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (spill : ForkWordSrc 0x447a98 0x44e008) (config : ForkWordSrc 0x44e018 pathAddress)
    (noGrowth : ExecNoGrowth) (kept : PathState.OutsideKept) (reporter : ReporterWalkFrame h s) :
    PreExecRunOperands h s :=
  preExecRunOperands_of_walks inv src
    (fun other cut birth live walk => SetupFrame.along_of_exec inv src other spill config noGrowth kept cut birth live walk)
    reporter

end ProvableZdr.Gate.Proof.Extra.ChildTrack
