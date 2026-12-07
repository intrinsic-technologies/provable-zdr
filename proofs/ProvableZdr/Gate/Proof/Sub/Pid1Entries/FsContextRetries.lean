import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRetryIO
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextRows
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan
import ProvableZdr.Gate.Proof.Files.SocketRelease

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

variable {base : KernelData}

private theorem childRetry (target addr usage) {c l : Context} {out}
    (h : RetryIO.StateAt base c.kernel) (ran : (Wait4.resume target addr usage).run c = .ok (out,l)) :
    l.kernel.fsContexts = base.fsContexts ∧ OnlyVsockSockets l.kernel := by
  cases Procs.WaitCall.scan ran with
  | unchanged v eq => exact eq ▸ ⟨h.1,h.2.2⟩
  | parked act =>
    obtain ⟨_,_,_,_,_,_,_,changed⟩ := Contracts.Attempt.block_run_frame act
    exact changed ▸ ⟨h.1,h.2.2⟩
  | reaped _ _ _ _ _ _ _ _ _ writes =>
    have keep {k u : KernelData} (m : Procs.MemoryFrame k u)
        (prior : k.fsContexts = base.fsContexts ∧ OnlyVsockSockets k) :
        u.fsContexts = base.fsContexts ∧ OnlyVsockSockets u := by cases m; exact prior
    exact keep writes ⟨h.1,h.2.2⟩

private theorem chosen {tid t e w op} (gate : GateWait w) (pick : Resume.ChosenBody tid t e w op)
    {c l : Context} {out} (h : RetryIO.StateAt base c.kernel) (ran : op.run c = .ok (out,l)) :
    l.kernel.fsContexts = base.fsContexts ∧ OnlyVsockSockets l.kernel := by
  by_cases child : ∃ target a u, w = .child target a u
  · obtain ⟨target,a,u,rfl⟩ := child
    cases pick <;> rename_i eq <;> cases eq
    · cases ran; exact ⟨h.1,h.2.2⟩
    · exact childRetry target a u h ran
  · have kept := RetryIO.chosen_nonchild gate (fun t a u eq => child ⟨t,a,u,eq⟩) pick h ran
    exact ⟨kept.1,kept.2.2⟩

/-- lean-x86: `releaseOpenFilesChecked` folds the pure `releaseOpenFile` behind the pipe
gap check (`LinuxLemmas.Close.releaseFold_rec`); each step keeps the filesystem contexts and VSOCK-only
sockets. -/
private theorem released {k u : KernelData} {fs es} (h : k.fsContexts = base.fsContexts) (net : OnlyVsockSockets k)
    (ran : k.releaseOpenFilesChecked fs = .ok (u,es)) : u.fsContexts = base.fsContexts :=
  (KernelData.releaseFold_rec (fun g => g.fsContexts = base.fsContexts ∧ OnlyVsockSockets g) ⟨h, net⟩
    (fun g file v prior _ e => by
      subst e
      have ctx : (g.releaseOpenFile file).fsContexts = g.fsContexts :=
        congrArg (fun p => p.2.2) (Files.release_file_tables g file)
      exact ⟨ctx.trans prior.1, (Files.release_file_survivors g file).protocols prior.2⟩)
    (KernelData.releaseOpenFilesChecked_ok ran).1).1

private theorem retryTrace {k u tid t e w} (h : RetryIO.StateAt base k) (row : k.task? tid = some t)
    (gate : GateWait w) (trace : Resume.RetryTrace k u tid t e w) : u.fsContexts = base.fsContexts := by
  cases trace with
  | @intro op c mid out committed es pick source ran record release =>
    have ready := (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready)
      (entry := e) row h.2.1
    have start : RetryIO.StateAt base (Resume.started k tid t e) := ⟨h.1,ready,h.2.2⟩
    obtain ⟨stored,protocols⟩ := chosen gate pick (source ▸ start) ran
    have end_ : committed.fsContexts = base.fsContexts ∧ OnlyVsockSockets committed := by cases record <;> exact ⟨stored,protocols⟩
    let final := {committed with current := Resume.restoredSelection k committed out}
    exact released (k := final) end_.1 end_.2 release

/-- The selected wait body, commit, descriptor releases and driver sweep of an
accepted resume preserve the filesystem-context table. -/
theorem retry_table {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    u.external.fsContexts = s.external.fsContexts := by
  obtain ⟨r,ran,rfl⟩ := Resume.resume_cases step
  obtain ⟨_,last,body,kernel⟩ := Resume.run_value ran
  change r.kernel.fsContexts = s.external.fsContexts
  rw [kernel]
  unfold Syscalls.resume at body
  let k := s.external
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  obtain ⟨_,facts⟩ := mi.procs
  apply Installs.retry_fields (P := fun g => Quiet k g ∧ g.fsContexts = k.fsContexts ∧ OnlyVsockSockets g)
    (Q := fun g => g.fsContexts = k.fsContexts)
    _ _ ⟨.refl _,rfl,mi.sockets⟩ body
  · rintro g id a n p kind ⟨quiet,h,net⟩
    refine ⟨quiet.trans (Quiet.grow ..), ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨h,net⟩
  · rintro c last value ⟨quiet,h,net⟩ ran
    unfold withDriverReleaseOnCompletion at ran
    have tail := Transfers.run_get_bind ran
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_,mid,acted,tail⟩ := run_bind_ok tail
    have lookup : c.kernel.task? tid = k.task? tid := by simp only [KernelData.task?,quiet.tasks]
    have live := (Handled.of_quiet quiet).ready ready
    obtain ⟨t,e,w,row,phase,_,_,trace⟩ := Resume.resumeStep_trace live net
      (fun a saved w hit => facts.waits tid a saved w (lookup ▸ hit)) acted
    have m := retryTrace (base := k) ⟨h,live,net⟩ row (facts.waits tid t e w (lookup ▸ row) phase) trace
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨answer,next,sweep,fin⟩ := run_bind_ok tail
      cases fin; cases answer
      exact (Files.driver_fs_contexts sweep).trans m
    · cases tail; exact m

theorem retries (q : FsContext → Prop) : Retries q :=
  fun mi step prior => of_table_eq (retry_table mi step) prior

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
