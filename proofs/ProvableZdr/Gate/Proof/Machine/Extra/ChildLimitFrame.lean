import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitCall
import ProvableZdr.Gate.Proof.Machine.Extra.ChildSignal

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- At each setrlimit wrapper, R10 is zero and the new pair was placed in
the caller's stack frame. An accepted packet returns a value, with all
child resources and the physical return word preserved. -/
theorem limit_dispatch {s : KernelState} {raw answers cpu r}
    (mi : MachineInv s) (zero : (Prlimit64.Arguments.decode raw).oldLimit = 0)
    (readable : (Prlimit64.Arguments.decode raw).newLimit ≠ 0 →
      VM.AccessOk s.external .read (Prlimit64.Arguments.decode raw).newLimit.toNat Prlimit64.pairSize)
    (run : Syscalls.execute s.external 302 raw answers cpu = .ok r) :
    ∃ v, r.outcome = .returns v ∧ ReturnFrame s.external r.kernel ∧ Files.DeliveryReady r.kernel ∧ Procs.TaskLeaders r.kernel := by
  let args := Prlimit64.Arguments.decode raw
  let Φ := fun k => ReturnFrame s.external k ∧ Files.DeliveryReady k ∧ Procs.TaskLeaders k ∧ VM.NoKvm k
  have initial : Φ s.external := ⟨.refl _,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,
    mi.procs.choose_spec.leaders,mi.pid1.noKvm⟩
  have update (k : KernelData) pid res (n : ResourceLimit) (old : Φ k) :
      Φ (k.modifyProcess pid fun p => {p with limits := p.limits.insert res n}) := by
    rcases old with ⟨frame,ready,leaders,free⟩
    have next : ReturnFrame k (k.modifyProcess pid fun p => {p with limits := p.limits.insert res n}) :=
      ⟨fun _ => rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine ⟨frame.trans next,⟨ready.root,ready.init,?_⟩,next.leaders leaders,⟨free.files,free.vms⟩⟩
    exact (privconst% ProvableZdr.Gate.Proof.Files.SignalActions ProvableZdr.Gate.Proof.Files.change_actions) ready.actions pid _ (fun _ => rfl)
  have which : catalog.lookup 302 = some (Handler.returning fun raw =>
      growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw))) := rfl
  obtain ⟨v,last,space,post,body,out,sweep,kernel⟩ := Files.dispatch_return which run
  obtain ⟨mid,first,eq⟩ := limit_first_pass args zero readable rfl body
  obtain ⟨frame,ready,leaders,free⟩ := limit_null_body (Φ := Φ) update args zero initial first
  have clean : VM.NoKvm last.kernel := eq ▸ free
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [kernel,eq]
  exact ⟨v,out,frame,ready,leaders⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
