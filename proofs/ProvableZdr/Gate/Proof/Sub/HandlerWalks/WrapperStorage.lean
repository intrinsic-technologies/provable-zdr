import ProvableZdr.Gate.Proof.Sub.HandlerWalks.Close
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ForkReturnStorage
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.WrapperReturn

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem close_storage {h s w u es c answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 3)
    (pipe : ∀ f, (Edge.mk s (.reply answers) u es).callFile c = some f → ∃ id, f.target = .pipe id) :
    WrapperStorage h ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨p,v,k,_,outcome,_,_,_,post,_⟩ := close_reply_frame inv mi step seen who nr pipe
  obtain ⟨_,_,spaces,store⟩ := outcome.kept inv.endpoint.noKvm
  have fs : k.fileSystem = s.external.fileSystem := by
    cases outcome with
    | badf => rfl
    | closed => exact (VM.closeKernel_releaseKept inv.endpoint.noKvm _ _ _).fileSystem
  have after : u.external.task? pid1 = some {p.task with phase := .user} := by simp [post,task?_setTask]
  apply wrapper_storage_of_reads (e := ⟨s,.reply answers,u,es⟩) inv (Contracts.Attempt.ref_task p).1 after rfl
  · change u.external.space? _ = _
    simp only [post,KernelData.setTask,KernelData.space?,spaces]
  · change _ ≤ u.external.backing.nextPage
    rw [post]; exact store ▸ Nat.le_refl _
  · intro sp _ a
    change sp.readByte? u.external.backing .read a = _
    rw [post]; exact store ▸ rfl
  · intro bp present
    change bp ∈ u.external.fileSystem.pages at present
    simpa only [post,KernelData.setTask,fs] using present

private theorem kill_memory {k u : KernelData} {group tid}
    (effect : Contracts.Sink.ChildKillEffect k group tid u) :
    u.spaces = k.spaces ∧ u.fileSystem = k.fileSystem ∧ u.backing = k.backing := by
  have wake : let g := (k.wakeForSignal group tid Signal.SIGKILL).1
      g.spaces = k.spaces ∧ g.fileSystem = k.fileSystem ∧ g.backing = k.backing := by
    unfold KernelData.wakeForSignal
    repeat' first | exact ⟨rfl,rfl,rfl⟩ | dsimp only [Id.run,pure] | split
  cases effect <;> first | exact ⟨rfl,rfl,rfl⟩ | exact wake

theorem kill_storage {h s w u es c answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 62) :
    WrapperStorage h ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨p,pending,num,args,_⟩ := Contracts.Attempt.call_reply rfl seen
  revert p pending num args
  rw [who]
  intro p hit num args
  obtain ⟨r,dispatch,finish⟩ := launch_reply_dispatch inv hit step
  have number : Engine.syscallNumber p.entry.context = 62 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
  rw [number] at dispatch
  have route : Syscalls.catalog.lookup 62 = some Syscalls.Kill.execute := rfl
  obtain ⟨last,body,_,_,sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release route dispatch
  obtain ⟨v,tid,group,ret,_,change,other,separate⟩ := Nsm.kill_body_effect inv p (num.symm.trans nr) body
  obtain ⟨_,_,_,parent,tables,vms⟩ := Nsm.kill_body_frame inv p (num.symm.trans nr) body
  obtain ⟨spaces,fs,store⟩ := kill_memory change
  have clean : VM.NoKvm last.kernel :=
    ⟨fun i f got => inv.endpoint.noKvm.files i f ((Prod.mk.inj tables).2 ▸ got),vms ▸ inv.endpoint.noKvm.vms⟩
  have raw := sweep clean
  obtain ⟨caller,resumed⟩ := Contracts.Attempt.complete_returns ret (fun t row => by
    rw [raw] at row
    cases Option.some.inj (parent.symm.trans row)
    exact ⟨inv.endpoint.pid1Quiet.not_pending (Contracts.Attempt.ref_task p).1,
      (mi.pid1.settled _ (Contracts.Attempt.ref_task p).1).notify⟩) finish
  have old : s.external.task? pid1 = some caller.task := by
    obtain ⟨_,row,_⟩ := pendingSyscall_lookup caller
    have sameTask := Option.some.inj (parent.symm.trans ((congrArg (fun k : KernelData => k.task? pid1) raw.symm).trans row))
    exact (Contracts.Attempt.ref_task p).1.trans (congrArg some sameTask)
  have post : u.external = last.kernel.setTask pid1 {caller.task with phase := .user} := by rw [resumed]; exact congrArg (fun k : KernelData => k.setTask pid1 _) raw
  have after : u.external.task? pid1 = some {caller.task with phase := .user} := by simp [post,task?_setTask]
  apply wrapper_storage_of_reads (e := ⟨s,.reply answers,u,es⟩) inv old after rfl
  · change u.external.space? _ = _
    simp only [post,KernelData.setTask,KernelData.space?,spaces]
  · change _ ≤ u.external.backing.nextPage
    rw [post]; exact store ▸ Nat.le_refl _
  · intro sp _ a
    change sp.readByte? u.external.backing .read a = _
    rw [post]; exact store ▸ rfl
  · intro bp present
    change bp ∈ u.external.fileSystem.pages at present
    simpa only [post,KernelData.setTask,fs] using present

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
