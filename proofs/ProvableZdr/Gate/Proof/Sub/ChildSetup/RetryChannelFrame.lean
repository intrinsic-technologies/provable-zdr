import ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryResources
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RetainedResources
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra KernelFrame

private theorem reapResources (k : KernelData) (pid : ProcessId) : MarkerResources k (k.reapProcess pid) := by
  refine ⟨rfl,rfl,?_,fun _ _ _ hit _ => hit⟩
  intro who
  simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  cases k.tasks[who]? with
  | none => rfl
  | some t => dsimp only [Option.map_some]; split <;> first | rfl | split <;> rfl

private theorem childWait {c last : Context} {out} (target addr usage)
    (ran : (Wait4.resume target addr usage).run c = .ok (out,last)) : MarkerResources c.kernel last.kernel := by
  cases Procs.WaitCall.scan ran with
  | unchanged _ eq => exact eq ▸ .refl _
  | parked act =>
    obtain ⟨_,_,_,_,_,row,_,eq⟩ := Contracts.Attempt.block_run_frame act
    exact eq ▸ MarkerResources.setTask row _ rfl
  | reaped _ caller pid _ acct _ _ _ _ writes =>
    have memory {k u : KernelData} (frame : Procs.MemoryFrame k u) : MarkerResources k u := by
      cases frame; exact ⟨rfl,rfl,fun _ => rfl,fun _ _ _ h _ => h⟩
    exact ((reapResources c.kernel pid).trans
      (show MarkerResources (c.kernel.reapProcess pid) ((c.kernel.reapProcess pid).modifyProcess caller.process
        (fun p => {p with reapedUsage := p.reapedUsage.add acct})) from ⟨rfl,rfl,fun _ => rfl,fun _ _ _ h _ => h⟩)).trans (memory writes)

private theorem chosen {k tid t e w op} {c last : Context} {out} (state : RetryResources.StateAt k c.kernel)
    (gate : GateWait w) (pick : Resume.ChosenBody tid t e w op) (ran : op.run c = .ok (out,last)) :
    MarkerResources k last.kernel := by
  by_cases wait : ∃ target a u, w = .child target a u
  · obtain ⟨target,a,u,rfl⟩ := wait
    cases pick <;> rename_i eq <;> cases eq
    · cases ran; exact state.1
    · exact state.1.trans (childWait _ _ _ ran)
  · exact (RetryResources.chosen_nonchild gate (fun t a u eq => wait ⟨t,a,u,eq⟩) pick state ran).1

private theorem traced {k u tid t e w} (free : VM.NoKvm k) (net : OnlyVsockSockets k)
    (ready : Files.DeliveryReady k) (row : k.task? tid = some t)
    (gate : GateWait w) (trace : Resume.RetryTrace k u tid t e w) : RetainedResources k u ∧ VM.NoKvm u := by
  cases trace with
  | @intro op c mid out committed es pick source ran record release =>
    have start : MarkerResources k c.kernel := source ▸ MarkerRetry.start row e
    have init := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) (entry := e) row ready
    have atReady : Files.DeliveryReady c.kernel := source ▸ init
    have atNet : OnlyVsockSockets c.kernel := source ▸ net
    have atFree : VM.NoKvm c.kernel := source ▸ (show VM.NoKvm (Resume.started k tid t e) from ⟨free.files,free.vms⟩)
    have body := chosen (k := k) ⟨start,atReady,atNet⟩ gate pick ran
    letI : KfFields.RetryWalk.BodyProperty (fun _ => True) := by constructor <;> intros <;> trivial
    have safety := KfFields.RetryWalk.chosen (F := fun _ => True) gate pick ⟨trivial,atReady,atFree,atNet⟩ ran
    have end_ : MarkerResources k committed ∧ VM.NoKvm committed ∧ OnlyVsockSockets committed := by
      cases record with
      | returns who task val _ found =>
        exact ⟨body.trans (MarkerResources.setTask found _ rfl),
          ⟨safety.2.2.1.files,safety.2.2.1.vms⟩,safety.2.2.2⟩
      | blocked | exits => exact ⟨body,safety.2.2⟩
    let final := {committed with current := Resume.restoredSelection k committed out}
    have before : MarkerResources k final := end_.1.trans (MarkerRetry.current _ _)
    have clean : VM.NoKvm final := ⟨end_.2.1.files,end_.2.1.vms⟩
    have socks : OnlyVsockSockets final := end_.2.2
    exact ⟨before.retained.trans (.release clean socks release),(SealSite.ChildGate.releaseTables clean socks release).free⟩

/-- Every reached wait retry, including a wait4 status copy or a fatal signal,
keeps the full pipe descriptions in the unchanged descriptor slots. -/
theorem retained_resume {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : RetainedResources s.external u.external := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,kernel⟩ := Resume.run_value ran
  change RetainedResources s.external r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_,facts⟩ := mi.procs
  apply Installs.retry_fields (P := fun g => Quiet s.external g ∧ MarkerResources s.external g ∧
      VM.NoKvm g ∧ OnlyVsockSockets g) (Q := RetainedResources s.external)
    _ _ ⟨.refl _,.refl _,mi.pid1.noKvm,mi.sockets⟩ body
  · rintro g id a n p kind ⟨quiet,resources,clean,net⟩
    refine ⟨quiet.trans (Quiet.grow ..),?_⟩
    unfold StackGrowth.grow; split <;>
      exact ⟨resources.trans ⟨rfl,rfl,fun _ => rfl,fun _ _ _ hit _ => hit⟩,⟨clean.files,clean.vms⟩,net⟩
  · rintro c last value ⟨quiet,h,free,net⟩ acted
    unfold withDriverReleaseOnCompletion at acted
    have tail := Transfers.run_get_bind acted
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_,mid,body,tail⟩ := Contracts.Attempt.run_bind_ok tail
    have lookup : c.kernel.task? tid = s.external.task? tid := by simp only [KernelData.task?,quiet.tasks]
    have live := (Handled.of_quiet quiet).ready ready
    obtain ⟨t,e,w,row,phase,_,_,trace⟩ := Resume.resumeStep_trace live net
      (fun a saved w hit => facts.waits tid a saved w (lookup ▸ hit)) body
    obtain ⟨kept,clean⟩ := traced free net live row (facts.waits tid t e w (lookup ▸ row) phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_,next,sweep,fin⟩ := Contracts.Attempt.run_bind_ok tail
      cases fin
      change Kvm.releaseUnheld _ mid = .ok (_,_) at sweep
      rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
      cases sweep; exact h.retained.trans kept
    · cases tail; exact h.retained.trans kept

end ProvableZdr.Gate.Proof.Sub.ChildSetup
