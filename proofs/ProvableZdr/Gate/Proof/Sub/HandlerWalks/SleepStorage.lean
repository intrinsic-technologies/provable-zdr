import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WrapperStorage
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PeerKernel
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitInput
import ProvableZdr.Gate.Proof.Machine.Extra.SleepReturn

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts
open Pid1OpenSites.Launch

/-- A successful monitor sample witnesses a readable request even when the native copy
subsequently receives EFAULT. Checking this request cannot grow the stack. -/
private theorem sample_access {s : KernelState} {t p deadline}
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some t)
    (sample : timespec s p = some deadline) : VM.AccessOk s.external .read p.toNat 16 := by
  unfold timespec at sample
  cases mem : memory s pid1 p.toNat 16 with
  | none => simp [mem] at sample
  | some bytes => exact KfFields.ExecLimits.access_of_memory current found (by decide) mem

/-- Kernel operations after the buffer check can fail without requesting a stack retry. -/
private def NoRetry {α : Type} (m : SysM α) : Prop :=
  ∀ c id st n left, m.run c ≠ .error (.input (.grewStack id st n left))

private theorem NoRetry.bind {α β} {m : SysM α} {f : α → SysM β}
    (first : NoRetry m) (next : ∀ a, NoRetry (f a)) : NoRetry (m >>= f) := by
  intro c id st n left bad
  rw [StateT.run_bind] at bad
  cases hr : m.run c with
  | error e => rw [hr] at bad; cases bad; exact first c _ _ _ _ hr
  | ok pair => rw [hr] at bad; exact next pair.1 pair.2 _ _ _ _ bad

private theorem NoRetry.answer : NoRetry readAnswer := by
  intro c id st n left
  cases c with | mk k ans => cases ans <;> intro impossible <;> cases impossible

private theorem NoRetry.ret {α : Type} (a : α) : NoRetry (pure a) := by intros _ _ _ _ _ eq; cases eq
private theorem NoRetry.get : NoRetry (get : SysM Context) := by intros _ _ _ _ _ eq; cases eq
private theorem NoRetry.set (c : Context) : NoRetry (set c) := by intros _ _ _ _ _ eq; cases eq

local macro "retry_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact NoRetry.answer
  | with_reducible apply NoRetry.ret
  | with_reducible exact NoRetry.get
  | with_reducible apply NoRetry.set
  | with_reducible refine NoRetry.bind ?_ (fun _ => ?_)
  | split
  | exact fun _ _ _ _ _ eq => by cases eq)

private theorem sleep_checked {raw : RawArguments} (clock : raw.arg1 = 1) (flags : raw.arg2 = 1) :
    ∃ tail : SysM Syscalls.Outcome, NoRetry tail ∧ Time.Nanosleep.execute (.decode raw) =
      (checkUserAccess .read raw.arg3.toNat 16 >>= fun _ => tail) := by
  unfold Time.Nanosleep.execute Time.Nanosleep.Arguments.decode
  simp only [clock,flags]
  change ∃ _, _ ∧ ((pure (some Clock.monotonic) : SysM _) >>= _) = _
  simp only [pure_bind,readUserTimeSpec,readUserBytes,bind_assoc]
  refine ⟨_, ?_, rfl⟩
  unfold readSucceedsOr getAddressSpace block getSyscallEntry modifyCurrentTask getCurrent getCurrentTask
    modifyKernel setKernel
  simp only [show ((1 : BitVec 64).setWidth 32 &&& Time.Nanosleep.TIMER_ABSTIME != 0) = true by decide,
    ite_true] at *
  repeat' retry_step

private theorem sleep_no_growth {c : Context} {raw : RawArguments} {id start count left}
    (clock : raw.arg1 = 1) (flags : raw.arg2 = 1)
    (access : VM.AccessOk c.kernel .read raw.arg3.toNat 16) :
    (Time.Nanosleep.execute (.decode raw)).run c ≠ .error (.input (.grewStack id start count left)) := by
  obtain ⟨tail,safe,eq⟩ := sleep_checked clock flags
  have checked : (checkUserAccess .read raw.arg3.toNat 16).run c = .ok ((),c) :=
    VM.checkUserAccess_run_of_ok _ _ _ _ _ access _
  rw [eq,StateT.run_bind,checked]
  exact safe c _ _ _ _

open Extra.KernelStop (sleepMemory sleep_body_memory)

/-- The buffer check succeeds before any retry, so every accepted non-timer nanosleep reply
keeps the space table, backing store and inode pages. -/
theorem sleep_reply_storage {h s w u es c answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .launch) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 230)
    (sleep : SleepSite) : WrapperStorage h ⟨s,.reply answers,u,es⟩ := by
  obtain ⟨p,hit,num,args,_⟩ := Attempt.call_reply rfl call
  revert p hit num args
  rw [who]
  intro p hit num args
  obtain ⟨r,dispatch,finish⟩ := launch_reply_dispatch inv hit step
  obtain ⟨found,phase,selected⟩ := Attempt.ref_task p
  have op := num.symm.trans nr
  have saved : SavedCall h s p.task p.entry 230 := ⟨site,found,.inl phase,op⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,clock,flags,sample⟩ := sleep inv saved
  have access := sample_access selected found sample
  have dispatch' := dispatch
  rw [BitVec.eq_of_toNat_eq op (y := (230 : BitVec 64))] at dispatch'
  let body := Time.Nanosleep.execute (.decode (Engine.syscallArguments p.entry.context))
  obtain ⟨last,run,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) rfl dispatch'
  have memory : sleepMemory last.kernel = sleepMemory s.external := by
    apply KernelFrame.stack_retries_with (body := body) (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩)
      (S := fun k => k = s.external) (Q := fun _ k => sleepMemory k = sleepMemory s.external) rfl _ _ run
    · intro ctx id start n rem stack same failed _
      exact (sleep_no_growth clock flags (by simpa only [same] using access : VM.AccessOk ctx.kernel .read _ 16) failed).elim
    · intro ctx mid out same actual
      simpa only [← same] using sleep_body_memory _ actual
  have clean : VM.NoKvm last.kernel := by
    have files := congrArg KernelData.openFiles memory
    have vms := congrArg (fun k : KernelData => k.drivers.kvm) memory
    change last.kernel.openFiles = s.external.openFiles at files
    change last.kernel.drivers.kvm = s.external.drivers.kvm at vms
    exact ⟨fun id f seen => inv.endpoint.noKvm.files id f (files ▸ seen),vms ▸ inv.endpoint.noKvm.vms⟩
  have raw := (congrArg sleepMemory (release clean)).trans memory
  obtain ⟨handled,noRestore⟩ := Handlers.clock_nanosleep dispatch'
  have ready := handled.ready (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
  have endFrame := KernelFrame.completion ready noRestore.1 finish
  have stored := endFrame.stored (mi.childCalls.rseq.of_replied (u := {s with external := r.kernel}) handled.replied)
  obtain ⟨t,new,_⟩ := (Fields.Pid1.step_reply inv mi step).pid1Process.task
  obtain ⟨m,during,late⟩ := endFrame.child.tasks pid1 t new
  obtain ⟨t0,old,space,_⟩ := handled.replied.tasks pid1 m during
  have srvSpaces := congrArg KernelData.spaces raw
  have srvStore := congrArg KernelData.backing raw
  have srvFiles := congrArg KernelData.fileSystem raw
  have spaces : u.external.spaces = s.external.spaces := stored.spaces.trans srvSpaces
  have backing : u.external.backing = s.external.backing := stored.backing.trans srvStore
  have fs : u.external.fileSystem = s.external.fileSystem :=
    endFrame.files.filesystem.trans srvFiles
  exact wrapper_storage_of_reads (e := ⟨s,.reply answers,u,es⟩) inv old new (late.1.trans space)
    (by simp only [KernelData.space?,spaces]) (by simp [backing])
    (fun _ _ _ => by simp only [backing]) (fun _ present => by simpa only [fs] using present)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
