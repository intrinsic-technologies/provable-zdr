import ProvableZdr.Gate.Proof.ProcessDomain
import LinuxUser.Syscalls.Wait4
import ProvableZdr.Gate.LinuxLemmas.Syscall

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

theorem wait_live_run {ctx : Context} {child : LinuxUser.Process} {t : Task} {tid : Tid}
    (current : ctx.kernel.currentTask? = some t)
    (found : ctx.kernel.process? tid.toProcessId = some child)
    (parent : ctx.kernel.parentProcess? child = some t.process) (live : child.exitStatus = none)
    (status : BitVec 64) :
    (Wait4.resume (.pid tid) status 0).run ctx = (block (.child (.pid tid) status 0)).run ctx := by
  unfold Wait4.resume
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait))))
  simp [getCurrentTask,StateT.run_bind,StateT.run_get,StateT.run_pure,current,found,parent,live,
    bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure]

private theorem block_outcome {w : Wait} {ctx out last} (ran : (block w).run ctx = .ok (out,last)) :
    out = .blocked := by
  unfold block at ran
  simp only [StateT.run_bind, StateT.run_pure] at ran
  cases first : getSyscallEntry.run ctx with
  | error err => rw [first] at ran; contradiction
  | ok pair =>
    obtain ⟨entry,mid⟩ := pair
    rw [first] at ran
    dsimp only [bind,Except.bind] at ran
    split at ran
    · contradiction
    · cases ran; rfl

/-- A blocking wait for the outstanding, still-live matching child cannot
return an errno. This also covers the syscall body's first child scan. -/
theorem wait_live_child_blocks {ctx : Context} {t : Task} {child : LinuxUser.Process} {tid : Tid}
    (current : ctx.kernel.currentTask? = some t) (found : ctx.kernel.process? tid.toProcessId = some child)
    (parent : ctx.kernel.parentProcess? child = some t.process) (live : child.exitStatus = none)
    {status out after} (ran : (Wait4.resume (.pid tid) status 0).run ctx = .ok (out,after)) : out = .blocked := by
  rw [wait_live_run current found parent live] at ran
  exact block_outcome ran

/-- If the recorded target has already disappeared, the same wait returns
ECHILD and leaves the kernel untouched. Its return does not clear the monitor's ID. -/
theorem wait_missing_target {ctx : Context} {t : Task} {tid : Tid}
    (current : ctx.kernel.currentTask? = some t) (missing : ctx.kernel.process? tid.toProcessId = none)
    (status : BitVec 64) :
    (Wait4.resume (.pid tid) status 0).run ctx = .ok (.returns Errno.ECHILD.result,ctx) := by
  unfold Wait4.resume
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.doWait))))
  simp [getCurrentTask,StateT.run_bind,StateT.run_get,StateT.run_pure,current,missing,
    bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,StateT.run,Except.bind,Except.pure]

private def tables (k : KernelData) := (k.tasks,k.processes)

private theorem page_tables (k : KernelData) (space page) :
    tables ((k.copyFilePage space page).getD k) = tables k := by
  cases copied : k.copyFilePage space page with
  | none => rfl
  | some u =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copied
    rfl

private theorem failed_tables (k : KernelData) (addr n) : tables (k.failedStore addr n) = tables k := by
  unfold KernelData.failedStore
  split <;> try rfl
  split <;> try rfl
  dsimp only
  split <;> try rfl
  apply List.foldlRecOn (motive := fun u => tables u = tables k) _ _ rfl
  exact fun u old page _ => (page_tables u _ page).trans old

theorem copyToUser_keeps_wait_tables {k u : KernelData} {addr bs} (copied : k.copyToUser addr bs = some u) :
    tables u = tables k := by
  unfold KernelData.copyToUser at copied
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copied
  obtain ⟨t,_,sp,_,back,_,rfl⟩ := copied
  have go (s : KernelData) (page count : Nat) : tables (KernelData.copyFilePages.go t.space s page count) = tables s := by
    induction count generalizing s page with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | rfl | exact ih _ _ | exact (ih _ _).trans (page_tables ..) | split
  change tables (k.copyFilePages t.space addr bs.length) = tables k
  unfold KernelData.copyFilePages
  split <;> first | rfl | exact go _ _ _

local macro "waitStatus" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))

private theorem wait_bind_ok {α β} {x : SysM α} {f : α → SysM β} {ctx last value}
    (ok : (x >>= f).run ctx = .ok (value,last)) :
    ∃ v mid, x.run ctx = .ok (v,mid) ∧ (f v).run mid = .ok (value,last) := by
  rw [StateT.run_bind] at ok
  cases eq : x.run ctx with
  | error err => rw [eq] at ok; contradiction
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    exact ⟨v,mid,rfl,by rwa [eq] at ok⟩

private def KernelKept {α} (act : SysM α) :=
  ∀ {ctx next v}, act.run ctx = .ok (v,next) → next.kernel = ctx.kernel

private theorem keep_bind {α β} {act : SysM α} {f : α → SysM β}
    (one : KernelKept act) (two : ∀ x, KernelKept (f x)) : KernelKept (act >>= f) := by
  intro ctx next v ran
  obtain ⟨x,mid,first,last⟩ := wait_bind_ok ran
  exact (two x last).trans (one first)

private theorem keep_answer : KernelKept readAnswer := by
  rintro ⟨k,a,es,fg,cpu⟩ last x eq
  cases a <;> cases eq; rfl

private theorem keep_get : KernelKept (get : SysM Context) := by intro _ _ _ eq; cases eq; rfl
private theorem keep_pure {α} (x : α) : KernelKept (pure x) := by intro _ _ _ eq; cases eq; rfl
private theorem keep_stop {α} (e : Stop) : KernelKept (throw e : SysM α) := by intro _ _ _ eq; cases eq
private theorem keep_branch {α} (c : Prop) [Decidable c] (l r : SysM α)
    (a : KernelKept l) (b : KernelKept r) : KernelKept (if c then l else r) := by split <;> assumption

local macro "kernel_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact keep_get
  | with_reducible exact keep_answer
  | with_reducible apply keep_pure
  | with_reducible apply keep_stop
  | with_reducible apply keep_branch
  | with_reducible refine keep_bind ?_ (fun _ => ?_)
  | split)

private theorem keep_succeeds (e) : KernelKept (readSucceedsOr e) := by
  unfold readSucceedsOr
  repeat' kernel_step

private theorem access_kernel (kind addr n) : KernelKept (checkUserAccess kind addr n) := by
  unfold checkUserAccess checkUserAccessFor
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first
    | apply keep_succeeds
    | (intro _ _ _ eq; cases eq; rfl)
    | kernel_step

private theorem keep_dump : KernelKept Wait4.DumpChoice.read := by
  unfold Wait4.DumpChoice.read
  repeat' kernel_step

private theorem status_kernel {core st} : KernelKept (waitStatus core st) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Wait4 `LinuxUser.Syscalls.Wait4.statusWord))))
  repeat' first
    | exact keep_dump
    | kernel_step

private theorem write_tables {ctx next : Context} {addr v result}
    (ran : (writeUser32 addr v).run ctx = .ok (result,next)) : tables next.kernel = tables ctx.kernel := by
  unfold writeUser32 at ran
  rw [LinuxLemmas.writeUserScalar_def] at ran
  obtain ⟨_,mid,checked,body⟩ := wait_bind_ok ran
  apply Eq.trans _ (congrArg tables (access_kernel _ _ _ checked))
  rw [StateT.run_bind,StateT.run_get] at body
  simp only [pure_bind] at body
  cases user : AddressSpace.isUserRange addr.toNat 4
  · simp only [user,Bool.false_eq_true,ite_false] at body
    cases body; exact failed_tables ..
  · simp only [user,ite_true] at body
    cases copied : mid.kernel.copyToUser addr.toNat (littleEndianBytes v.toNat 4) with
    | none =>
      rw [copied] at body
      cases body; exact failed_tables ..
    | some k =>
      rw [copied] at body
      obtain ⟨works,after,read,finish⟩ := wait_bind_ok body
      cases works
      · cases finish
        exact (failed_tables ..).trans (congrArg tables (keep_succeeds _ read))
      · cases finish; exact copyToUser_keeps_wait_tables copied

/-- A status-copy failure still leaves both tables in their physically reaped
state. The wait target can remain in the monitor's history after this step. -/
theorem zombie_wait_domain_of_departed {ctx last : Context} {caller : Task} {child : LinuxUser.Process}
    {tid : Tid} {status : ExitStatus} (address : BitVec 64)
    (current : ctx.kernel.currentTask? = some caller) (found : ctx.kernel.process? tid.toProcessId = some child)
    (parent : ctx.kernel.parentProcess? child = some caller.process) (dead : child.exitStatus = some status)
    (previous : ProcessDomain ctx.kernel (some tid)) (departed : tid ∉ ctx.kernel.tasks) {out}
    (ran : (Wait4.resume (.pid tid) address 0).run ctx = .ok (out,last)) : ProcessDomain last.kernel none := by
  have reaped := previous.waited departed
  unfold Wait4.resume at ran
  conv at ran => lhs; arg 1; whnf
  simp [getCurrentTask,current,found,parent,dead,selectChild,bind,StateT.bind,StateT.run,pure,
    StateT.pure,get,getThe,MonadStateOf.get,StateT.get,Except.bind,Except.pure] at ran
  repeat' first
    | contradiction
    | (cases ran; apply reaped)
    | (split at ran)
    | (simp only [setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,bind,StateT.bind,
        Except.bind,pure,Except.pure] at ran)
  all_goals
    first | cases ran | skip
    have kept := write_tables (by assumption)
    have statusKept := status_kernel (by assumption)
    have both := kept.trans (congrArg tables statusKept)
    have eqTasks := congrArg Prod.fst both
    have eqGroups := congrArg Prod.snd both
    dsimp only [tables,Prod.fst,Prod.snd] at eqTasks eqGroups
    apply (reaped _ _).of_domains
    · intro t member
      exact eqTasks ▸ member
    · intro g member
      exact eqGroups ▸ member

end ProvableZdr.Gate.Proof.Cleanup

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls Cleanup

/-- Consistent task entries point to live processes. If the exact wait target's
process is absent, its leader is absent from the task table as well. -/
theorem missing_wait_leader_absent {initial : KernelData} {tid : Tid}
    (missing : initial.process? tid.toProcessId = none)
    (leader : ∀ t, initial.task? tid = some t → t.process = tid.toProcessId)
    (tasks : initial.tasksValid = true) : tid ∉ initial.tasks := by
  intro member
  obtain ⟨t,lookup⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp member)
  have owns := leader t lookup
  simp only [KernelData.tasksValid,Bool.and_eq_true] at tasks
  have valid := List.all_eq_true.mp tasks.2 (tid,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr lookup)
  simp only [Bool.and_eq_true] at valid
  obtain ⟨_,registered,_⟩ := (Option.any_eq_true _ _).mp valid.1.1.1.1.1.2
  rw [owns,missing] at registered
  contradiction

/-- Stack growth can change the handler's address space. Equal task and process
tables suffice to transport source validity into the exact-child wait proof. -/
theorem returned_wait_domain_of_tables {ctx last : Context} {initial : KernelData}
    {caller : Task} {tid : Tid} {value address}
    (sameTasks : ctx.kernel.tasks = initial.tasks) (sameGroups : ctx.kernel.processes = initial.processes)
    (current : ctx.kernel.currentTask? = some caller) (domain : ProcessDomain initial (some tid))
    (parent : ∀ p, ctx.kernel.process? tid.toProcessId = some p →
      ctx.kernel.parentProcess? p = some caller.process)
    (leader : ∀ t, initial.task? tid = some t → t.process = tid.toProcessId)
    (tasks : initial.tasksValid = true) (groups : initial.processesValid = true)
    (ran : (Wait4.resume (.pid tid) address 0).run ctx = .ok (.returns value,last)) :
    ProcessDomain last.kernel none := by
  have inner := domain.of_domains (u := ctx.kernel) (fun _ h => sameTasks ▸ h) (fun _ h => sameGroups ▸ h)
  cases found : ctx.kernel.process? tid.toProcessId with
  | none =>
    have missing : initial.process? tid.toProcessId = none := by simpa only [KernelData.process?,sameGroups] using found
    have absent := missing_wait_leader_absent missing leader tasks
    have noGroup : tid.toProcessId ∉ ctx.kernel.processes := by
      intro member
      have present := Std.TreeMap.mem_iff_isSome_getElem?.mp member
      change (ctx.kernel.process? tid.toProcessId).isSome = true at present
      simp [found] at present
    rw [wait_missing_target current found address] at ran
    cases ran
    constructor
    · intro id mem
      rcases inner.task id mem with init | same
      · exact .inl init
      · exact (absent (sameTasks ▸ (Option.some.inj same ▸ mem))).elim
    · intro id mem
      rcases inner.group id mem with init | same
      · exact .inl init
      · exact (noGroup (Option.some.inj same ▸ mem)).elim
  | some child =>
    cases status : child.exitStatus with
    | none =>
      have blocked := wait_live_child_blocks current found (parent _ found) status ran
      contradiction
    | some result =>
      have original : initial.process? tid.toProcessId = some child := by
        simpa only [KernelData.process?,sameGroups] using found
      have departed : tid ∉ initial.tasks := ProcessDomain.departed tasks groups original (by simp [status])
      exact zombie_wait_domain_of_departed address current found (parent _ found) status inner (sameTasks ▸ departed) ran

end ProvableZdr.Gate.Proof
