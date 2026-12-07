import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCatalog
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitCall
import ProvableZdr.Gate.Proof.Sub.KfFields.LaunchSettings

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.PrlimitStop
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls

-- lean-x86: `Prlimit64.Choice.read` is public.
private abbrev choice := Prlimit64.Choice.read

private theorem choiceStop {a t read} {ctx : Context} {why} (err : (choice a t read).run ctx = .error why) :
    Boot.QuietStop why := by
  revert err
  unfold choice Prlimit64.Choice.read
  intro err
  cases packet : ctx.answers with
  | nil =>
    have missing : readAnswer.run ctx = .error (.input .missing) := by
      simp [readAnswer,StateT.run_bind,StateT.run_get,packet]; rfl
    rw [StateT.run_bind,missing] at err
    cases err
    exact .input _
  | cons head tail =>
    have consume : readAnswer.run ctx = .ok (head,{ctx with answers := tail}) := by
      simp [readAnswer,StateT.run_bind,StateT.run_get,packet]; rfl
    rw [StateT.run_bind,consume] at err
    cases head <;> dsimp only [bind,Except.bind] at err <;> (try split at err) <;> cases err
    all_goals exact .input _

private theorem skip {α β} {op : SysM α} {after : α → SysM β} {c u v why}
    (first : op.run c = .ok (v,u)) (failure : (op >>= after).run c = .error why) :
    (after v).run u = .error why := by
  rw [StateT.run_bind,first] at failure
  exact failure

private theorem knownPair {proc : Process} (complete : proc.limits.isComplete = true)
    (n) (inside : n < RLIM_NLIMITS) : ∃ lim, proc.limits.limit n = .known lim := by
  have has := List.all_eq_true.mp complete n (List.mem_range.mpr inside)
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at has
  obtain ⟨lim, present⟩ := Option.isSome_iff_exists.mp has
  exact ⟨lim, by simp [ResourceLimits.limit,Std.TreeMap.get?_eq_getElem?,present,Recorded.ofOption,Recorded.known]⟩

private theorem afterCheck {α : Type} {c : Context} {flag : Bool} {check : SysM Unit}
    {rest : Unit → SysM α} {why} (safe : flag = true → check.run c = .ok ((),c))
    (failure : ((if flag then check >>= rest else rest ())).run c = .error why) :
    (rest ()).run c = .error why := by
  cases flag <;> first | exact failure | exact skip (safe rfl) failure

/-- A self limit setter with a readable input and no output buffer can refuse
only its oracle packet when the boot ceiling and all process limits are known. -/
theorem body {ctx : Context} {a : Prlimit64.Arguments} {why tid task space proc ceiling}
    (current : ctx.kernel.current = some tid) (running : ctx.kernel.currentTask? = some task)
    (mapped : ctx.kernel.currentSpace? = some space) (group : ctx.kernel.currentProcess? = some proc)
    (complete : proc.limits.isComplete = true) (host : ctx.kernel.hostFacts.descriptorCeiling = .known ceiling)
    (self : a.pid = 0) (output : a.oldLimit = 0)
    (readable : a.newLimit ≠ 0 → VM.AccessOk ctx.kernel .read a.newLimit.toNat Prlimit64.pairSize)
    (cpu : a.resource.toNat ≠ RLIMIT_CPU)
    (failure : (Prlimit64.execute a).run ctx = .error why) : Boot.QuietStop why := by
  have notCpu : (a.resource.toNat == RLIMIT_CPU) = false := beq_false_of_ne cpu
  have access (yes : (a.newLimit != 0) = true) :
      (checkUserAccess .read a.newLimit.toNat Prlimit64.pairSize).run ctx = .ok ((),ctx) :=
    VM.checkUserAccess_run_of_ok _ _ _ _ _ (readable (bne_iff_ne.mp yes)) _
  have row : getCurrentTask.run ctx = .ok (task,ctx) := by simp [getCurrentTask,StateT.run_bind,running]; rfl
  have vm : getAddressSpace.run ctx = .ok (space,ctx) := by simp [getAddressSpace,StateT.run_bind,mapped]; rfl
  have sel : getCurrent.run ctx = .ok (tid,ctx) := by simp [getCurrent,StateT.run_bind,current]; rfl
  unfold Prlimit64.execute at failure
  have failure := afterCheck access failure
  have failure := skip (show (get : SysM Context).run ctx = .ok (ctx,ctx) from rfl) failure
  have failure := skip row failure
  have failure := skip vm failure
  have failure := skip sel failure
  dsimp only at failure
  generalize inp : (if a.newLimit == 0 then some (none : Option ResourceLimit)
    else if AddressSpace.isUserRange a.newLimit.toNat Prlimit64.pairSize then
      (space.readBytes ctx.kernel.backing a.newLimit.toNat Prlimit64.pairSize).map (some ∘ Prlimit64.decode)
    else none) = data at failure
  cases h : (choice a (.of ctx.kernel a tid task.process) data.isSome).run ctx with
  | error err =>
    rw [StateT.run_bind,h] at failure
    cases failure
    exact choiceStop h
  | ok result =>
    obtain ⟨answer,mid⟩ := result
    have same := KernelFrame.prlimit_choice_reads _ _ _ h
    have group' : getProcess.run mid = .ok (proc,mid) := by
      simp [getProcess,StateT.run_bind,same,group]; rfl
    have failure := skip h failure
    have pidInt : a.pid.toInt = 0 := by rw [self]; rfl
    have loop : ¬ a.pid ≠ 0 := fun bad => bad self
    cases answer <;> cases data <;>
      simp only [pidInt,Int.lt_irrefl,bne_iff_ne,loop,ite_false,output,beq_self_eq_true,ite_true] at failure
    all_goals repeat' first
      | contradiction
      | (cases failure; exact .input _)
      | (simp only [notCpu,Bool.false_and,Bool.false_eq_true,ite_false,if_false,↓reduceIte] at failure)
      | (split at failure)
      | (have failure := skip group' failure)
      | (have failure := skip (show ((Recorded.known ceiling).require .prlimit64NofileCeiling).run mid = .ok (ceiling,mid) from rfl) failure)
      | (rw [host] at failure)
      | (obtain ⟨lim,lookup⟩ := knownPair complete a.resource.toNat (Nat.lt_of_not_ge (by assumption)); rw [lookup] at failure;
         have failure := skip (show ((Recorded.known lim).require .getrlimitLimitPair).run mid = .ok (lim,mid) from rfl) failure)

/-- The retry driver cannot rescue a malformed packet or create a frame gap.
The return sweep sees the same selected task and KVM tables. -/
theorem dispatch {k : KernelData} {raw answers cpu why tid task space proc ceiling}
    (current : k.current = some tid) (running : k.currentTask? = some task)
    (mapped : k.currentSpace? = some space) (group : k.currentProcess? = some proc)
    (complete : proc.limits.isComplete = true) (host : k.hostFacts.descriptorCeiling = .known ceiling)
    (clean : VM.NoKvm k)
    (self : (Prlimit64.Arguments.decode raw).pid = 0) (output : (Prlimit64.Arguments.decode raw).oldLimit = 0)
    (readable : (Prlimit64.Arguments.decode raw).newLimit ≠ 0 →
      VM.AccessOk k .read (Prlimit64.Arguments.decode raw).newLimit.toNat Prlimit64.pairSize)
    (notCpu : (Prlimit64.Arguments.decode raw).resource.toNat ≠ RLIMIT_CPU)
    (ran : execute k 302 raw answers cpu = .error why) : Boot.QuietStop why := by
  let args := Prlimit64.Arguments.decode raw
  let ctx : Context := ⟨k,answers,[],none,cpu⟩
  let first := {ctx with failedGrowths := some []}
  apply catalogStopped (show catalog.lookup 302 = some (Handler.returning fun a =>
    growingStacks (Prlimit64.execute (.decode a))) from rfl) _ _ ran
  · intro stop bad
    change (Outcome.returns <$> growingStacks (Prlimit64.execute args)).run ctx = .error stop at bad
    rw [StateT.run_map] at bad
    cases initial : (Prlimit64.execute args).run first with
    | error err =>
      have noGrowth (sid start count left) : err ≠ .input (.grewStack sid start count left) := by
        rintro rfl
        exact ChildTrack.limit_no_retry args output readable first rfl _ _ _ _ initial
      rw [VM.growingStacks_run_error _ _ _ initial noGrowth] at bad
      cases bad
      exact body (ctx := first) current running mapped group complete host self output readable notCpu initial
    | ok pair =>
      obtain ⟨v,last⟩ := pair
      rw [VM.growingStacks_run_ok _ _ _ _ initial] at bad
      cases bad
  · intro v last accepted
    obtain ⟨_,pass,_⟩ := Walk.returning_run accepted
    obtain ⟨mid,firstRun,atMid⟩ := ChildTrack.limit_first_pass args output readable (ctx := ctx) rfl pass
    let kept := fun u : KernelData => VM.NoKvm u ∧ u.currentTask? = some task
    have initial : kept k := ⟨clean,running⟩
    have held : kept mid.kernel := ChildTrack.limit_null_body (Φ := kept)
      (fun _ _ _ _ prev => ⟨⟨prev.1.files,prev.1.vms⟩,prev.2⟩) args output initial firstRun
    rw [atMid]
    exact ⟨held.1,Option.isSome_of_eq_some held.2⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.PrlimitStop
