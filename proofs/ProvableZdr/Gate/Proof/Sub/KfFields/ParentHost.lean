import ProvableZdr.Gate.Proof.Sub.KfFields.HostSettings
import ProvableZdr.Gate.Proof.Sub.KfFields.FileIODispatch
import ProvableZdr.Gate.Proof.Files.NanosleepReturn
import ProvableZdr.Gate.Proof.Machine.ProcessConnect
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessRandom
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.ProcessKill

namespace ProvableZdr.Gate.Proof.Sub.KfFields.HostSettings
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame LinuxUser.Syscalls Walk Procs
open Files.WriteActions (KernelKeeps)

private instance (origin : KernelData) : FileIO.RegularEdits (Same origin) where
  tables h _ _ _ host := host.trans h
  sync {k} file h := (Handlers.syncFile k file).host.trans h

private theorem memory {k a b} (old : Same k a) (frame : MemoryFrame a b) : Same k b := by
  cases frame
  exact old

private theorem grow {k a} (h : Same k a) (id lo n pm kind) : Same k (StackGrowth.grow a id lo n pm kind) := by
  unfold StackGrowth.grow
  split <;> exact h

private theorem growing {k} {α : Type} {op : SysM α} (body : KernelKeeps (Same k) op) :
    KernelKeeps (Same k) (growingStacks op) :=
  fun old ran => Installs.retry_fields (P := Same k) (Q := Same k) (fun _ _ _ _ _ _ h => grow h ..) body old ran

private theorem task {k} (f : Task → Task) : KernelKeeps (Same k) (modifyCurrentTask f) := by
  intro c last v h ran
  obtain ⟨_,_,_,_,eq⟩ := run_modifyCurrentTask ran
  rw [eq]; exact h

private theorem dispatch {k nr raw answers cpu r op} (which : catalog.lookup nr = some op)
    (body : ∀ {mid out}, (op raw).run ⟨k,answers,[],none,cpu⟩ = .ok (out,mid) → Same k mid.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Same k r.kernel := by
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,wrapped,finished⟩ := Walk.runOutcome_ok ran
  rw [finished]
  unfold withDriverReleaseOnReturn at wrapped
  obtain ⟨out,mid,act,tail⟩ := run_bind_ok wrapped
  have old := body act
  dsimp only at tail
  split at tail
  · obtain ⟨t,c1,lookup,tail⟩ := run_bind_ok tail
    rw [(run_getCurrentTask lookup).1] at tail
    obtain ⟨_,c2,sweep,tail⟩ := run_bind_ok tail
    have finish := (Prod.mk.inj (Except.ok.inj tail)).2
    exact finish ▸ ((privconst% ProvableZdr.Gate.Proof.Files.MetadataEdge ProvableZdr.Gate.Proof.Files.driver_hostFacts) sweep).trans old
  · exact (Prod.mk.inj (Except.ok.inj tail)).2 ▸ old

private theorem returning {k nr raw answers cpu r f} (which : catalog.lookup nr = some (Handler.returning f))
    (body : Files.WriteActions.KernelKeeps (Same k) (f raw))
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : Same k r.kernel := by
  obtain ⟨_,last,_,post,one,_,rel,eq⟩ := Files.dispatch_return which ran
  rw [eq]
  exact ((privconst% ProvableZdr.Gate.Proof.Files.MetadataEdge ProvableZdr.Gate.Proof.Files.driver_hostFacts) rel).trans (body (show Same k k from rfl) one)


private theorem block {k} (w : Wait) : KernelKeeps (Same k) (Syscalls.block w) := by
  intro c last v h ran
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]; exact h

private theorem socketWait {k : KernelData} {α} {op : SysM α} (sockets : OnlyVsockSockets k)
    (ready : Files.DeliveryReady k) (free : VM.NoKvm k) (keeps : RetryWalk.Keeps (Same k) op)
    {ctx last out} (init : ctx.kernel = k) (ran : (growingStacks op).run ctx = .ok (out,last)) : Same k last.kernel := by
  apply stack_retries (Q := fun _ u => Same k u) _ ran
  intro c next out g body
  have start : RetryWalk.State (Same k) ctx.kernel := by rw [init]; exact ⟨rfl,ready,free,sockets⟩
  have raised : RetryWalk.State (Same k) c.kernel := g.induct_state start fun _ id a n m hit prev => by
    have later := grow prev.1 id a n m.permissions m.kind
    unfold StackGrowth.grow at later ⊢
    split at later <;> rename_i eq <;> simp only [eq,ite_true] <;>
      exact ⟨later,⟨prev.2.1.root,prev.2.1.init,prev.2.1.actions⟩,⟨prev.2.2.1.files,prev.2.2.1.vms⟩,prev.2.2.2⟩
  exact (keeps raised body).1

private theorem wait {k} (raw : RawArguments) : RetryWalk.Keeps (Same k) (Wait4.execute raw) := by
  unfold Wait4.execute
  repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
    | with_reducible exact RetryWalk.doWait _ _ _ _
    | with_reducible apply KernelKeeps.ret (base := RetryWalk.State (Same k))
    | with_reducible apply KernelKeeps.stop (base := RetryWalk.State (Same k))
    | with_reducible refine KernelKeeps.seq (KernelKeeps.stop _) (fun _ => ?_)
    | split

private theorem connect {k} (args : Socket.Connect.Arguments) : RetryWalk.Keeps (Same k) (Socket.Connect.execute args) := by
  intro c last out held ran
  apply ConnectCall.body_preserves (S := RetryWalk.State (Same k)) (Q := fun _ u => RetryWalk.State (Same k) u)
    (fun _ {_} h => h) _ (fun _ => RetryWalk.block _) args ⟨held,held.2.2.2⟩ ran
  intro id st ctx last v h op
  have sock := Files.PreservesProtocols.setState id st h.2.2.2 op
  cases op; exact RetryWalk.bodyTables h (sock := sock)

private theorem kill {k u : KernelData} {group tid} (changed : Contracts.Sink.ChildKillEffect k group tid u) : Same k u := by
  have wake : Same k (k.wakeForSignal group tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    repeat' first | rfl | split | dsimp only
  cases changed <;> first | rfl | exact wake

theorem parent_raw {h s w answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Same s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨_,found,pending⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found pending
  have allowed := regs.1.allowed
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with n | n | n | n | n | n | n | n | n | n | n | n | n | n | n | n
  · exact FileIO.dispatch mi (show Same s.external s.external from rfl) call (by rw [n]; decide) ran
  · exact FileIO.dispatch mi (show Same s.external s.external from rfl) call (by rw [n]; decide) ran
  · exact Files.open_dispatch_hostFacts ((BitVec.eq_of_toNat_eq (y := 2#64) n) ▸ ran)
  · rw [BitVec.eq_of_toNat_eq (y := 3#64) n] at ran
    obtain ⟨_,last,_,_,body,_,sweep,eq⟩ := Files.dispatch_return
      (show catalog.lookup 3 = some (Handler.returning fun raw => Syscalls.Files.Close.execute (.decode raw)) from rfl) ran
    have same : Same s.external last.kernel := by
      rcases Files.close_run_release _ body with eq | ⟨tbl,fd,opened,ev,rel⟩
      · rw [eq]; rfl
      · exact (Quiet.releaseChecked (k := s.external.modifyFileTable tbl (·.erase fd)) mi.sockets rel).host
    rw [eq]; exact ((privconst% ProvableZdr.Gate.Proof.Files.MetadataEdge ProvableZdr.Gate.Proof.Files.driver_hostFacts) sweep).trans same
  · rw [BitVec.eq_of_toNat_eq (y := 9#64) n] at ran
    exact returning (f := fun a => Memory.Mmap.execute (.decode a)) rfl
      (MmapCall.body_preserves (S := Same s.external) memory (fun h file => (Handlers.syncFile _ file).host.trans h) _) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 16#64) n
    apply dispatch (op := fun a => growingStacks (Ioctl.execute (.decode a))) rfl _ (nr ▸ ran)
    intro last out body
    exact (ioctl_body_preserves (S := Same s.external) _ (fun _ _ _ _ _ _ h => grow h ..)
      memory (fun _ h => h) (show Same s.external s.external from rfl) (ChildCases.ioctlSite mi call nr) body).1
  · rw [(pause_kernel call ((BitVec.eq_of_toNat_eq (y := 34#64) n) ▸ ran)).1]; rfl
  · rw [BitVec.eq_of_toNat_eq (y := 41#64) n] at ran
    exact returning (f := fun a => Socket.Create.execute (.decode a)) rfl
      (Installs.socket_preserves_at (Same s.external) (fun _ _ _ h _ => h) (fun _ _ _ _ _ _ _ h _ => h) _) ran
  · rw [BitVec.eq_of_toNat_eq (y := 42#64) n] at ran
    exact dispatch (op := fun a => growingStacks (Socket.Connect.execute (.decode a))) rfl
      (fun body => socketWait mi.sockets ready mi.pid1.noKvm (connect _) rfl body) ran
  · have keep {a b : KernelData} (frame : ForkRows.Frame a b) : b.hostFacts = a.hostFacts := by
      cases frame with
      | unchanged => rfl
      | allocated _ _ _ _ rows => exact rows.host
    exact keep (ForkRows.pending mi call (BitVec.eq_of_toNat_eq n) ran).1
  · rw [BitVec.eq_of_toNat_eq (y := 61#64) n] at ran
    exact dispatch (op := fun a => growingStacks (Wait4.execute a)) rfl
      (fun body => socketWait mi.sockets ready mi.pid1.noKvm (wait _) rfl body) ran
  · have nr := BitVec.eq_of_toNat_eq (y := 62#64) n
    exact dispatch (op := Kill.execute) rfl (fun body => by
      obtain ⟨_,_,effect⟩ := KillCall.handlerEffect inv call nr body
      exact kill effect) (nr ▸ ran)
  · rw [BitVec.eq_of_toNat_eq (y := 228#64) n] at ran
    exact returning (f := fun a => growingStacks (Time.ClockGettime.execute (.decode a))) rfl
      (growing (clock_body_preserves _ memory (fun _ _ h _ _ => h) (fun _ => task _))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 230#64) n] at ran
    exact dispatch (op := fun a => growingStacks (Time.Nanosleep.execute (.decode a))) rfl
      (fun body => growing (Files.NanosleepReturn.body_preserves _ block (task _) (fun h _ => h)) (show Same s.external s.external from rfl) body) ran
  · rw [BitVec.eq_of_toNat_eq (y := 293#64) n] at ran
    exact returning (f := fun a => growingStacks (Pipe.create a.arg1 (a.arg2.setWidth 32))) rfl
      (growing (Procs.pipe_body_preserves (S := Same s.external) (owns := fun _ => True) _ _ (fun _ _ => trivial)
        (fun _ _ _ {_ _ _} h body => memory h (MemoryFrame.write body))
        (fun _ _ _ _ _ _ _ _ _ h body => by cases body; exact h)
        (fun _ _ _ _ h body => by cases body; exact h))) ran
  · rw [BitVec.eq_of_toNat_eq (y := 318#64) n] at ran
    exact returning (f := fun a => growingStacks (Getrandom.execute (.decode a))) rfl
      (growing (random_body_preserves memory (fun h => h) _)) ran

end ProvableZdr.Gate.Proof.Sub.KfFields.HostSettings
