import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsDrop
import ProvableZdr.Gate.Proof.Sub.KfFields.CredentialHistory
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Extra.ChildTrack

/-- The task created by a successful fork inherits the caller’s complete credential row. -/
private theorem forkCreatedCredentials {k : KernelData} {entry : SyscallEntry} {parent : Task} {owner : Tid}
    {proc : Process} {space : AddressSpace} {files : FileTable} {fs : FsContext}
    (cur : k.current = some owner) (task : k.currentTask? = some parent)
    (phase : parent.phase = .syscall entry) (process : k.currentProcess? = some proc)
    (vm : k.currentSpace? = some space) (table : k.currentFileTable? = some files)
    (context : k.currentFsContext? = some fs) (spec : k.driverLeavesUnspecified .fork = false)
    (id : Nat) (lo : 1 < id) (hi : id < pidMaxLimit) (fresh : k.pidInUse ⟨id⟩ = false)
    (rest : List Answer) (cpu : CpuInfo) {last : Context}
    (ran : Fork.execute.run {kernel := k,answers := .value id :: rest,cpu} = .ok (BitVec.ofNat 64 id,last)) :
    ∃ t, last.kernel.task? ⟨id⟩ = some t ∧ t.credentials = parent.credentials := by
  let args : Clone.Arguments := ⟨BitVec.ofNat 32 Signal.SIGCHLD,0,0,0,0⟩
  change (Clone.execute args).run _ = _ at ran
  have fork : args.isFork = true := by decide +kernel
  have flag (f : BitVec 32) (member : f ∈ [Clone.CLONE_THREAD,Clone.CLONE_PARENT,Clone.CLONE_SIGHAND,
      Clone.CLONE_PARENT_SETTID,Clone.CLONE_SETTLS,Clone.CLONE_FILES,Clone.CLONE_FS,
      Clone.CLONE_CHILD_SETTID,Clone.CLONE_CHILD_CLEARTID,Clone.CLONE_VM]) : args.has f = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel
  have flags : (args.flags &&& ~~~Clone.modeledFlags != 0) = false := by decide +kernel
  have stack : (args.stack != 0) = false := by decide +kernel
  generalize hv : BitVec.ofNat 64 id = v at ran
  simp (config := {zeta := false}) (disch := decide) only [Clone.execute, fork, flag, flags, stack,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at ran
  simp [getCurrentTask,getSyscallEntry,getProcess,getAddressSpace,getFileTable,
    getFsContext,getCurrent,setKernel,
    task,phase,process,vm,table,context,cur,spec,pure,StateT.pure,Except.pure,
    bind,StateT.bind,Except.bind,StateT.run,get,MonadStateOf.get,set,modify,modifyGet,getThe,
    StateT.get,StateT.set,StateT.modifyGet,MonadStateOf.modifyGet,MonadStateOf.set,
    throw,MonadExceptOf.throw] at ran
  split at ran
  · contradiction
  · rename_i r read
    obtain ⟨choice, ctx⟩ := r
    obtain ⟨same, value⟩ := clone_choice_read read
    obtain ⟨_, _, _, _, made⟩ := Procs.clone_choice_created rfl read
    subst made
    rename_i tid valid unused copied
    have head := value tid valid unused copied rfl
    obtain ⟨kc, ac, ec, gc, cc⟩ := ctx
    have hk : kc = k := congrArg Context.kernel same
    subst kc
    obtain ⟨tv⟩ := tid
    simp only [List.cons.injEq, Answer.value.injEq] at head
    obtain ⟨htv, -⟩ := head
    subst tv
    simp [StateT.bind,StateT.get,StateT.pure,StateT.modifyGet,Except.bind,bind,pure,Except.pure,cur,
      getThe,MonadStateOf.get,get,modify,modifyGet,MonadStateOf.modifyGet,throw,MonadExceptOf.throw,
      StateT.set,set,MonadStateOf.set] at ran
    obtain ⟨-, hl⟩ := ran
    -- The child is `{parent with ...}` (`Rseq.onFork false` keeps credentials); only the caller's
    -- row is settled (`forkSettled`, lean-x86).
    have rows : ∃ t, last.kernel.tasks = (k.tasks.modify owner forkSettled).insert ⟨id⟩ t ∧
        t.credentials = parent.credentials := by
      subst hl
      exact ⟨_, rfl, rfl⟩
    obtain ⟨t, tasks, creds⟩ := rows
    exact ⟨t, by simp [KernelData.task?, tasks], creds⟩

private theorem forkCredentials {h s w u es answers tid args} (inv : Invariant installed h s w)
    (mi : MachineInv s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩) :
    ∃ t, u.external.task? tid = some t ∧ t.credentials = call.task.credentials := by
  obtain ⟨v,last,returned,raw,seen,bounds,finalKernel⟩ := fork_return_rows inv mi pending nr step
  have signed : v.toInt = Int.ofNat tid.val :=
    Option.some.inj (congrArg Call.result (Option.some.inj (seen.symm.trans observed)))
  rw [signed] at bounds
  rcases bounds with negative | ⟨pos,small⟩
  · exact (Int.not_lt.mpr (Int.natCast_nonneg _) negative).elim
  have lo : 1 < tid.val := Int.ofNat_lt.mp pos
  have hi : tid.val < pidMaxLimit := Int.ofNat_lt.mp small
  have other : tid ≠ pid1 := fun equal => by have := congrArg Tid.val equal; change tid.val = 1 at this; omega
  obtain ⟨rest,answer,fresh⟩ := fork_answer_of_positive call.selected (by rw [signed]; exact Int.ofNat_lt.mpr (Nat.zero_lt_of_lt lo)) raw
  rw [signed] at answer fresh
  have value : v = BitVec.ofNat 64 tid.val := by simpa using congrArg (BitVec.ofInt 64) signed
  rw [answer,value] at raw
  obtain ⟨p,entry,group,space,table,fs,task,phase,proc,vm,ft,cwd,spec⟩ := fork_success_lookups raw
  obtain ⟨sel,found,issued⟩ := pendingSyscall_lookup call
  have taskAt : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,found]
  cases Option.some.inj (task.symm.trans taskAt)
  cases Task.Phase.syscall.inj (phase.symm.trans issued)
  obtain ⟨child,created,inherited⟩ :=
    forkCreatedCredentials sel taskAt issued proc vm ft cwd spec tid.val lo hi fresh rest (Engine.cpuInfo P) raw
  have createdAt : u.external.task? tid = some child := by
    simpa [finalKernel,task?_setTask,other,Ne.symm other] using created
  exact ⟨child,createdAt,inherited⟩

/-- The child starts with PID 1's actual credentials at the recorded fork. -/
theorem initialChildCredentials {h s w pre f tail tid p} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (split : h = pre ++ f :: tail) (birth : Birth pre f tid p) :
    ∃ t, f.after.external.task? tid = some t ∧ t.credentials = Credentials.initCred := by
  obtain ⟨⟨_,cut⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src split
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,pending,nr,_,_,_⟩ := birth.2.2.2.1
  have step := (CallSetup.last_segment (split ▸ inv.reached)).1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  rcases fork_observation_origin seen rfl rfl with
    ⟨a,decision,_⟩ | ⟨_,_,_,_,_,hit,blocked,_⟩
  · obtain ⟨s,d,u,es⟩ := f
    change d = .reply a at decision
    subst d
    obtain ⟨child,found,inherited⟩ := forkCredentials cut facts.machine pending nr step seen
    have creds := Sub.KfFields.Pid1Credentials.of_prefix cut facts.prefixMachine call
    exact ⟨child,found,inherited.trans creds⟩
  · cases Option.some.inj (row.symm.trans hit)
    rw [phase] at blocked
    contradiction

/-- The returning handler and its driver cleanup keep the exact IDs installed
by a successful measured setter. -/
theorem drop_dispatch {k : KernelData} {tid raw answers cpu r}
    (kind : Setresid.Kind) (free : VM.NoKvm k) (call : KernelData.PendingSyscall k tid)
    (old : call.task.credentials = beforeDrop kind) (packet : Setresid.Arguments.decode raw = dropIds)
    (ran : Syscalls.execute k (setresNumber kind) raw answers cpu = .ok r) (returned : r.outcome = .returns 0) :
    r.kernel = k.setTask tid {call.task with credentials := dropIds.install kind (beforeDrop kind)} := by
  have which : catalog.lookup (setresNumber kind) = some (Handler.returning (Setresid.execute kind)) := by
    cases kind <;> rfl
  obtain ⟨v,last,space,post,body,out,sweep,kernel⟩ := Files.dispatch_return which ran
  cases Outcome.returns.inj (out.symm.trans returned)
  have found := (pendingSyscall_lookup call).2.1
  have caller : k.currentTask? = some call.task := by
    simp only [KernelData.currentTask?,call.selected,found,Option.bind_some]
  have change := drop_body kind call.selected caller old packet body
  have clean : VM.NoKvm last.kernel := by rw [change]; exact ⟨free.files,free.vms⟩
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact kernel ▸ change

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds
