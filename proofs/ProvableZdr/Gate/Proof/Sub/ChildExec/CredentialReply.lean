import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialDrop
import ProvableZdr.Gate.Proof.Sub.KfFields.ForkCredentials
import ProvableZdr.Gate.Proof.Machine.Extra.ForkBirth

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Extra.ChildTrack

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
  obtain ⟨child,created,inherited,_⟩ :=
    fork_created_resources_and_credentials sel taskAt issued proc vm ft cwd spec tid.val lo hi fresh rest (Engine.cpuInfo P) raw
  have createdAt : u.external.task? tid = some child := by
    simpa [finalKernel,task?_setTask,other,Ne.symm other] using created
  exact ⟨child,createdAt,inherited⟩

/-- The child starts with PID 1's actual credentials at the recorded fork. -/
theorem initialChildCredentials {h s w pre f tail tid p} (inv : Invariant installed h s w)
    (split : h = pre ++ f :: tail) (birth : Birth pre f tid p) :
    ∃ t, f.after.external.task? tid = some t ∧ t.credentials = Credentials.initCred := by
  obtain ⟨_,cut⟩ := inv.prefix pre.length f (by rw [split]; simp)
  rw [split,List.take_left] at cut
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,pending,nr,_,_,_⟩ := birth.2.2.2.1
  have step := (CallSetup.last_segment (split ▸ inv.reached)).1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  rcases fork_observation_origin seen rfl rfl with
    ⟨a,decision,_⟩ | ⟨_,_,_,_,_,hit,blocked,_⟩
  · obtain ⟨s,d,u,es⟩ := f
    change d = .reply a at decision
    subst d
    obtain ⟨child,found,inherited⟩ := forkCredentials cut cut.sourceFacts.machine pending nr step seen
    have creds := Sub.KfFields.Pid1Credentials.at_fork call cut cut.sourceFacts.machine nr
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

end ProvableZdr.Gate.Proof.Sub.ChildExec
