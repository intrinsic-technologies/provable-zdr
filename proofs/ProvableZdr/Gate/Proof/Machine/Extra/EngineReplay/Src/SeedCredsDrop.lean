import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SrcPremises
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentials

/-! Copy of the measured credential setters in T47 CredentialDrop. -/
namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- Both measured credential setters pass the same real, effective, and saved ID. -/
def dropIds : Setresid.Arguments := ⟨some 65534,some 65534,some 65534⟩

def beforeDrop : Setresid.Kind → Credentials
  | .group => Credentials.initCred
  | .user => dropIds.install .group Credentials.initCred

theorem credentials_after_drops (limits : ResourceLimits) (root : RootImage)
    (sys user : List UInt8) :
    Sub.ExecIsolation.execCredentials (dropIds.install .user (beforeDrop .user)) =
      (Llama2c.deployment limits root sys user).credentials := by
  change Sub.ExecIsolation.execCredentials (dropIds.install .user (beforeDrop .user)) =
    (Llama2c.deployment {} (bootRoot gateElf 0) [] []).credentials
  decide +kernel

/-- Run from kernel `k`, a body that replies 0 gives the caller the credentials `next`. -/
private def SeedDropEnd (k : KernelData) (tid : Tid) (task : LinuxUser.Task) (next : Credentials)
    (m : SysM (BitVec 64)) : Prop :=
  ∀ c u, c.kernel = k → m.run c = .ok (0, u) → u.kernel = k.setTask tid {task with credentials := next}

/-- A body that leaves the kernel unchanged. -/
private def SeedSameKernel {α : Type} (m : SysM α) : Prop :=
  ∀ c v u, m.run c = .ok (v, u) → u.kernel = c.kernel

private theorem sd_same_pure {α : Type} (x : α) : SeedSameKernel (pure x : SysM α) := by
  intro c v u ran
  cases ran
  rfl

private theorem sd_same_throw {α : Type} (e : Stop) : SeedSameKernel (throw e : SysM α) := by
  intro c v u ran
  contradiction

private theorem sd_same_get : SeedSameKernel (get : SysM Context) := by
  intro c v u ran
  cases ran
  rfl

private theorem sd_same_bind {α β : Type} {m : SysM α} {f : α → SysM β}
    (first : SeedSameKernel m) (later : ∀ x, SeedSameKernel (f x)) : SeedSameKernel (m >>= f) := by
  intro c v u ran
  obtain ⟨x, mid, run, rest⟩ := run_bind_ok ran
  exact (later x mid v u rest).trans (first c x mid run)

private theorem sd_same_ite {α : Type} (cond : Prop) [Decidable cond] {a b : SysM α}
    (yes : SeedSameKernel a) (no : SeedSameKernel b) : SeedSameKernel (if cond then a else b) := by
  split <;> assumption

private theorem sd_same_readAnswer : SeedSameKernel readAnswer := by
  intro c v u ran
  unfold readAnswer at ran
  cases a : c.answers with
  | nil =>
    simp only [StateT.run_bind, StateT.run_get, a, pure_bind] at ran
    contradiction
  | cons x xs =>
    simp only [StateT.run_bind, StateT.run_get, a, pure_bind, StateT.run_set, StateT.run_pure] at ran
    cases ran
    rfl

private theorem sd_throw {k tid task next} (e : Stop) : SeedDropEnd k tid task next (throw e) := by
  intro c u same ran
  contradiction

private theorem sd_throw_bind {α : Type} {k tid task next} (e : Stop) (f : α → SysM (BitVec 64)) :
    SeedDropEnd k tid task next (throw e >>= f) := by
  intro c u same ran
  obtain ⟨x, mid, run, rest⟩ := run_bind_ok ran
  contradiction

private theorem sd_errno {k tid task next} (e : Errno) : SeedDropEnd k tid task next (pure e.result) := by
  intro c u same ran
  exact (ForkHistory.errno_result_ne_zero e (Prod.mk.inj (Except.ok.inj ran)).1).elim

private theorem sd_ite {k tid task next} (cond : Prop) [Decidable cond] {a b : SysM (BitVec 64)}
    (yes : SeedDropEnd k tid task next a) (no : SeedDropEnd k tid task next b) :
    SeedDropEnd k tid task next (if cond then a else b) := by
  split <;> assumption

private theorem sd_ite_neg {k tid task next} {cond : Prop} [Decidable cond] {a b : SysM (BitVec 64)}
    (h : ¬cond) (no : SeedDropEnd k tid task next b) :
    SeedDropEnd k tid task next (if cond then a else b) := by
  rw [if_neg h]
  exact no

private theorem sd_bind {α : Type} {k tid task next} {m : SysM α} {f : α → SysM (BitVec 64)}
    (first : SeedSameKernel m) (later : ∀ x, SeedDropEnd k tid task next (f x)) :
    SeedDropEnd k tid task next (m >>= f) := by
  intro c u same ran
  obtain ⟨x, mid, run, rest⟩ := run_bind_ok ran
  exact later x mid u ((first c x mid run).trans same) rest

private theorem sd_getCurrentTask {k tid task next} {f : LinuxUser.Task → SysM (BitVec 64)}
    (caller : k.currentTask? = some task) (later : SeedDropEnd k tid task next (f task)) :
    SeedDropEnd k tid task next (getCurrentTask >>= f) := by
  intro c u same ran
  obtain ⟨x, mid, read, rest⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := run_getCurrentTask read
  rw [same, caller] at found
  cases found
  exact later _ _ same rest

private theorem sd_modify {k tid task next} {f : LinuxUser.Task → LinuxUser.Task}
    (selected : k.current = some tid) (caller : k.currentTask? = some task)
    (shape : f task = {task with credentials := next}) :
    SeedDropEnd k tid task next (modifyCurrentTask f >>= fun _ => pure 0) := by
  intro c u same ran
  obtain ⟨x, mid, run, rest⟩ := run_bind_ok ran
  have hu : u = mid := by cases rest; rfl
  have written : mid.kernel = k.setTask tid (f task) := by
    subst same
    unfold modifyCurrentTask at run
    obtain ⟨tid', c1, r1, run⟩ := run_bind_ok run
    obtain ⟨t, c2, r2, run⟩ := run_bind_ok run
    unfold getCurrent at r1
    simp only [StateT.run_bind, StateT.run_get, pure_bind, selected] at r1
    cases r1
    unfold getCurrentTask at r2
    simp only [StateT.run_bind, StateT.run_get, pure_bind, caller] at r2
    cases r2
    unfold modifyKernel setKernel at run
    cases run
    rfl
  rw [hu, written, shape]

/-- The dropped user ID is not 0, so the RLIMIT_NPROC flag is install's default. -/
private theorem limitFlag_drop (k : KernelData) (u : UserId) :
    Setresid.limitFlag k (dropIds.real.getD u) = .possible := by
  unfold Setresid.limitFlag
  rw [show (dropIds.real.getD u == 0) = false from rfl, Bool.and_false]
  all_goals rfl

set_option maxHeartbeats 1000000 in

/-- A successful measured setresgid or setresuid applies its ID change to the
calling task. Failing environmental answers cannot give a zero result. -/
theorem drop_body {c last : Context} {tid task raw} (kind : Setresid.Kind)
    (selected : c.kernel.current = some tid) (caller : c.kernel.currentTask? = some task)
    (old : task.credentials = beforeDrop kind) (packet : Setresid.Arguments.decode raw = dropIds)
    (run : (Setresid.execute kind raw).run c = .ok (0,last)) :
    last.kernel = c.kernel.setTask tid {task with credentials := dropIds.install kind (beforeDrop kind)} := by
  have finished : SeedDropEnd c.kernel tid task (dropIds.install kind (beforeDrop kind))
      (Setresid.execute kind raw) := by
    unfold Setresid.execute
    simp only [packet]
    cases kind <;> (try dsimp only) <;>
    repeat' first
      | exact sd_throw_bind _ _
      | exact sd_throw _
      | exact sd_errno _
      | refine sd_ite_neg (by decide +kernel) ?_
      | (refine sd_modify selected caller ?_; (try rw [limitFlag_drop]); all_goals rfl)
      | (refine sd_getCurrentTask caller ?_; try simp only [old])
      | refine sd_ite _ ?_ ?_
      | refine sd_bind ?_ (fun _ => ?_)
      | exact sd_same_pure _
      | exact sd_same_throw _
      | exact sd_same_get
      | exact sd_same_readAnswer
      | refine sd_same_ite _ ?_ ?_
      | refine sd_same_bind ?_ (fun _ => ?_)
      | unfold getCurrentTask
      | unfold getProcess
      | unfold getCurrent
      | unfold peekError?
      | unfold peekAnswer?
      | unfold readErrorAnswer?
      | unfold Recorded.require
      | unfold liftRequire
      | split
      | dsimp only
  exact finished c last rfl run

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
