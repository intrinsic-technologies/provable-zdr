import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExitCommit
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCatalog

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Procs Procs.ExitGroupCall

private theorem skip {α β} {op : SysM α} {after : α → SysM β} {c u v why}
    (first : op.run c = .ok (v,u)) (failure : (op >>= after).run c = .error why) :
    (after v).run u = .error why := by
  rw [StateT.run_bind,first] at failure
  exact failure

private theorem yieldTotal (c : Context) :
    ∃ y u, Exit.YieldChoice.read.run c = .ok (y,u) ∧ u.kernel = c.kernel := by
  rcases c with ⟨k, answers, events, growths, cpu⟩
  cases answers with
  | nil => exact ⟨.runs, _, rfl, rfl⟩
  | cons head tail =>
    by_cases yes : head = .yield
    · subst yes
      exact ⟨.yields, _, rfl, rfl⟩
    · refine ⟨.runs, ⟨k, head :: tail, events, growths, cpu⟩, ?_, rfl⟩
      simp [Exit.YieldChoice.read, readIfNext, peekAnswer?, StateT.run_bind, StateT.run_get, yes] <;> rfl

/-- With no outside user and the caller as the lone holder, a last-holder answer of 0 is not
admitted. -/
private theorem holderZero {e : Bool} {hs : List Tid} {tid : Tid}
    (admitted : e = true ∨ hs.length ≠ 1) (ext : e = false) (single : hs = [tid]) : False := by
  subst single
  simp [ext] at admitted

/-- An admitted nonzero last-holder answer with the caller as the lone holder names the caller. -/
private theorem holderNonzero {e : Bool} {hs : List Tid} {tid : Tid} {holder : Nat}
    (admitted : e = false ∧ hs.any (·.val == holder) = true) (single : hs = [tid]) : holder = tid.val := by
  subst single
  have h := admitted.2
  simp at h
  omega

private theorem skipPeers {tid : Tid} {t : Task} (rows : List (Tid × Task))
    (f : Tid × Task → PUnit → SysM (ForInStep PUnit))
    (skip : ∀ x r, (x.1 != tid && [(tid,t)].any fun m => m.1 == x.1) = false → f x r = pure (.yield ⟨⟩)) :
    forIn rows PUnit.unit f = pure PUnit.unit := by
  induction rows with
  | nil => rfl
  | cons x more ih =>
    have no : (x.1 != tid && [(tid,t)].any fun m => m.1 == x.1) = false := by
      by_cases eq : x.1 = tid <;> simp [eq,Ne.symm]
    rw [List.forIn_cons, skip _ _ no,pure_bind]
    exact ih

/-- The synchronous exit-group path asks for a valid last-holder packet.
Every model refusal is a missing or an invalid packet. -/
theorem packetRefused {ctx : Context} {tid t entry child status why}
    (a : Active child ctx.kernel) (tables : ReleaseTables ctx.kernel) (off : tid ≠ pid1)
    (sel : ctx.kernel.current = some tid) (row : ctx.kernel.task? tid = some t) (phase : t.phase = .syscall entry)
    (robust : t.robustHead = 0) (separate : ∀ id task, id ≠ tid → ctx.kernel.task? id = some task → task.space ≠ t.space)
    (bad : (Exit.group status).run ctx = .error why) : why = .input .missing ∨ why = .input .invalid := by
  have lookup : ctx.kernel.currentTask? = some t := by simp [KernelData.currentTask?,sel,row]
  have selected : getCurrent.run ctx = .ok (tid,ctx) := by simp [getCurrent,StateT.run_bind,sel]; rfl
  have task : getCurrentTask.run ctx = .ok (t,ctx) := by simp [getCurrentTask,StateT.run_bind,lookup]; rfl
  have childPid : t.process ≠ .namespaceInit := fun eq => off
    (congrArg ProcessId.leaderTid ((a.handler.facts.leaders _ _ row).symm.trans eq))
  have safe : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit) ctx.kernel t.process).run ctx =
      .ok ((),ctx) := by
    rw [Files.check_init_exit_eq]
    simp [ProcessId.requireNotGlobalInit,childPid,liftRequire]; rfl
  obtain ⟨committed,commit,ready,noExternal⟩ := commitReady (.exited (status.setWidth 8).toNat) a tables off row phase robust separate
  unfold Exit.group at bad
  have bad := skip selected bad
  have bad := skip task bad
  have bad := skip (show (get : SysM Context).run ctx = .ok (ctx,ctx) from rfl) bad
  have bad := skip safe bad
  have bad := skip commit bad
  dsimp only at bad
  have sameSpace : ([(tid,t)] : List (Tid × Task)).any (fun x => x.2.space != t.space) = false := by simp
  simp only [sameSpace,Bool.false_eq_true,↓reduceIte] at bad
  obtain ⟨y,u,asked,same⟩ := yieldTotal committed
  have bad := skip asked bad
  cases y with
  | yields => nomatch bad
  | runs =>
    try dsimp only at bad
    have bad := skip (show (get : SysM Context).run u = .ok (u,u) from rfl) bad
    try dsimp only at bad
    unfold Exit.LastHolderChoice.read at bad
    simp only [bind_assoc] at bad
    cases packet : u.answers with
    | nil =>
      have missing : readAnswer.run u = .error (.input .missing) := by
        simp [readAnswer,StateT.run_bind,StateT.run_get,packet]; rfl
      rw [StateT.run_bind,missing] at bad
      cases bad
      exact .inl rfl
    | cons head tail =>
      let c := {u with answers := tail}
      have consume : readAnswer.run u = .ok (head,c) := by
        simp [c,readAnswer,StateT.run_bind,StateT.run_get,packet]; rfl
      have bad := skip consume bad
      cases head <;> try (cases bad; exact .inr rfl)
      rename_i holder
      have ext : externalUser t u.kernel = false := same ▸ noExternal
      have holds : t.holdsResources = true := by simp [Task.holdsResources,Task.exitWork,phase]
      try dsimp only at bad
      -- lean-x86: `split` takes the `holder = 0` test inside the admission condition
      -- first, then the admission itself.
      split at bad
      · split at bad
        · rename_i admitted
          exact (holderZero (tid := tid) admitted ext (by simp [holds])).elim
        · cases bad
          exact .inr rfl
      split at bad
      · rename_i admitted
        obtain rfl := holderNonzero (tid := tid) admitted (by simp [holds])
        simp only [pure_bind] at bad
        try dsimp only at bad
        simp only [bne_self_eq_false] at bad
        have atC : StageReady tid child c.kernel := same ▸ ready
        obtain ⟨next,staged⟩ := runStagesTotal [.cleanup, .release, .notify] off atC
        have bad := skip staged bad
        rw [skipPeers (tid := tid) (t := t) _ _ ?peer] at bad
        · cases bad
        case peer =>
          intro ⟨id, task'⟩ r miss
          simp only [List.any_cons,List.any_nil,Bool.or_false] at miss
          simp only [List.any_cons,List.any_nil,Bool.or_false,miss,Bool.false_eq_true,↓reduceIte]
      · cases bad
        exact .inr rfl

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExitGroup
