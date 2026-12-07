import ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryChannelFrame
import ProvableZdr.Gate.Proof.Sub.ChildSetup.PeerChannels
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorWait
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pause

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.OrdinaryChannels
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs
open Files.WriteActions (KernelKeeps)

abbrev State (base k : KernelData) : Prop := MarkerResources base k ∧ VM.NoKvm k

theorem same {base k u : KernelData} (old : State base k) (tasks : u.tasks = k.tasks := by rfl)
    (tables : u.fileTables = k.fileTables := by rfl) (cwd : u.fsContexts = k.fsContexts := by rfl)
    (opened : u.openFiles = k.openFiles := by rfl) (vms : u.drivers.kvm.vms = k.drivers.kvm.vms := by rfl) : State base u :=
  ⟨old.1.trans ⟨tables,cwd,fun _ => by simp only [KernelData.task?,tasks],
    fun _ _ _ found _ => opened ▸ found⟩,⟨by simpa only [opened] using old.2.files,by simpa only [vms] using old.2.vms⟩⟩

theorem memory {base k u} (old : State base k) (frame : MemoryFrame k u) : State base u := by
  cases frame; exact same old

theorem grow {base k} (old : State base k) (id a n perm kind) :
    State base (StackGrowth.grow k id a n perm kind) := by
  unfold StackGrowth.grow
  split <;> exact same old

theorem growing {base} {α : Type} {op : SysM α} (body : KernelKeeps (State base) op) :
    KernelKeeps (State base) (growingStacks op) :=
  fun held ran => Installs.retry_fields (P := State base) (Q := State base) (fun _ _ _ _ _ _ h => grow h ..) body held ran

theorem task {base} (f : Task → Task) (keep : ∀ t, ((f t).fileTable,(f t).fsContext) = (t.fileTable,t.fsContext)) :
    KernelKeeps (State base) (modifyCurrentTask f) := by
  intro c last v h ran
  obtain ⟨_,t,_,row,eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact ⟨h.1.trans (MarkerResources.setTask row _ (keep t)),⟨h.2.files,h.2.vms⟩⟩

theorem block {base} (reason) : KernelKeeps (State base) (Syscalls.block reason) := by
  intro c last v h ran
  obtain ⟨_,_,_,_,_,row,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact ⟨h.1.trans (MarkerResources.setTask row _ rfl),⟨h.2.files,h.2.vms⟩⟩

private theorem fill {base k} (old : State base k) (file : FileId) (indices : List Nat) :
    State base (k.fillHoles file indices) := by
  induction indices generalizing k with
  | nil => exact old
  | cons i tail ih =>
    unfold KernelData.fillHoles
    rw [List.foldl_cons]
    apply ih
    repeat' first | exact old | exact same old | split

theorem sync {base k} (old : State base k) (file : FileId) : State base (k.syncFile file) := by
  unfold KernelData.syncFile
  generalize k.spaces.foldl (init := ([] : List Nat)) _ = indices
  dsimp only
  split
  · exact old
  · split
    · exact same (fill old file indices)
    · exact fill old file indices

private theorem wait {base} (raw : RawArguments) : KernelKeeps (State base) (Wait4.execute raw) := by
  have scan (target status usage nohang) : KernelKeeps (State base)
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target status usage nohang) := by
    intro c last out old ran
    cases WaitCall.scan ran with
    | unchanged _ eq => exact eq ▸ old
    | parked act => exact block _ old act
    | reaped _ caller pid _ acct _ _ _ _ written =>
      apply memory _ written
      apply same (k := c.kernel.reapProcess pid)
      exact ⟨old.1.trans ((privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.RetryChannelFrame
        ProvableZdr.Gate.Proof.Sub.ChildSetup.reapResources) c.kernel pid),⟨old.2.files,old.2.vms⟩⟩
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact scan ..
    | with_reducible apply KernelKeeps.ret
    | with_reducible apply KernelKeeps.stop
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem kill {k u group tid} (free : VM.NoKvm k) (changed : Contracts.Sink.ChildKillEffect k group tid u) :
    State k u := by
  have old : State k k := ⟨.refl k,free⟩
  have wake : State k (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    have set {v} (held : State k v) (id) : State k (v.modifyTask id fun t => {t with sharedSignalWake := true}) :=
      ⟨held.1.trans ((privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.ResourceDelivery
        ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources.modify) _ _ _ (fun _ => rfl)),⟨held.2.files,held.2.vms⟩⟩
    unfold KernelData.wakeForSignal
    dsimp only
    split <;> try exact old
    split
    · exact set old _
    · split <;> first | exact old | exact set (same old) _
  cases changed <;> first | exact old | exact same wake

/-- The wait, signal, random and time handlers keep the physical descriptor
and filesystem rows even when they block, reap or interrupt another task. -/
theorem process {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [9,16,34,42,61,62,228,230,318])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : MarkerResources s.external r.kernel := by
  have start : State s.external s.external := ⟨.refl _,mi.pid1.noKvm⟩
  suffices after_ : State s.external r.kernel from after_.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n|n|n|n|n|n|n|n|n
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact Walk.returning_noKvm start And.right (f := fun raw => Memory.Mmap.execute (.decode raw)) rfl
      (MmapCall.body_preserves (S := State s.external) memory sync _) ran
  · have nr : Engine.syscallNumber call.entry.context = 16 := BitVec.eq_of_toNat_eq n
    apply Walk.dispatch_noKvm (R := State s.external) And.right
      (handler := fun raw => growingStacks (Ioctl.execute (.decode raw))) rfl _ (nr ▸ ran)
    exact fun body => (ioctl_body_preserves (S := State s.external) _ (fun _ _ _ _ _ _ held => grow held ..)
      memory (fun _ held => same held) start (KernelFrame.ioctlSite mi call nr) body).1
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]
    exact ⟨MarkerResources.setTask (Option.get_mem call.present) _ rfl,⟨start.2.files,start.2.vms⟩⟩
  · rw [BitVec.eq_of_toNat_eq (y := 42#64) n] at ran
    apply Walk.dispatch_noKvm (R := State s.external) And.right
      (handler := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl _ ran
    intro last out body
    apply Walk.retry_exit (P := fun k => State s.external k ∧ OnlyVsockSockets k)
      (Q := fun _ k => State s.external k) _ _ ⟨start,mi.sockets⟩ body
    · intro k id a n p kind held
      refine ⟨grow held.1 ..,?_⟩
      unfold StackGrowth.grow
      split <;> exact held.2
    · exact ConnectCall.body_preserves (S := State s.external) (Q := fun _ => State s.external) (fun _ {_} h => h)
        (fun _ _ {_ _ _} h ran => by cases ran; exact same h) (fun file => block (.socket (.vsock (.connect file)))) _
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact Walk.dispatch_noKvm (R := State s.external) And.right (handler := fun raw => growingStacks (Wait4.execute raw))
      rfl (fun body => growing (wait _) start body) ran
  · have nr : Engine.syscallNumber call.entry.context = 62 := BitVec.eq_of_toNat_eq n
    apply Walk.dispatch_noKvm (R := State s.external) And.right (handler := Kill.execute) rfl _ (nr ▸ ran)
    intro last out body
    obtain ⟨_,_,effect⟩ := KillCall.handlerEffect inv call nr body
    exact kill start.2 effect
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    exact Walk.returning_noKvm start And.right (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (growing (clock_body_preserves (property := State s.external) _ memory (fun _ _ old _ _ => same old) (fun v => task (fun t => {t with processCpuSample := v}) (fun _ => rfl)))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    exact Walk.dispatch_noKvm (R := State s.external) And.right (handler := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw)))
      rfl (fun body => growing (Files.NanosleepReturn.body_preserves _ block (task (fun t => {t with restartBlock := none}) (fun _ => rfl)) (fun h _ => same h)) start body) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact Walk.returning_noKvm start And.right (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (growing (random_body_preserves memory (fun old => same old) _)) ran

end ProvableZdr.Gate.Proof.Sub.ChildSetup.OrdinaryChannels
