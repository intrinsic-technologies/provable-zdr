import ProvableZdr.Gate.Proof.Machine.KernelFrame.HandlerBytes
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorDevices
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitFrame
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentStores

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame LinuxUser.Syscalls

/-- The mapping tables and the physical store seen by every task. -/
structure SameMemory (k u : KernelData) : Prop where
  spaces : u.spaces = k.spaces
  backing : u.backing = k.backing

namespace SameMemory

theorem refl (k) : SameMemory k k := ⟨rfl,rfl⟩

theorem trans {k v u} (first : SameMemory k v) (last : SameMemory v u) : SameMemory k u :=
  ⟨last.spaces.trans first.spaces,last.backing.trans first.backing⟩

private structure State (k u : KernelData) : Prop extends SameMemory k u where
  free : VM.NoKvm u
  pages : PageStep k u

private theorem tables {k u : KernelData} (tasks : u.tasks = k.tasks := by rfl)
    (spaces : u.spaces = k.spaces := by rfl) (fs : u.fileSystem = k.fileSystem := by rfl)
    (back : u.backing = k.backing := by rfl) : PageStep k u :=
  .of_frame (.of_tables spaces fs (fun _ t row => ⟨t,by simpa only [KernelData.task?,tasks] using row,rfl⟩)
    (Nat.le_of_eq (congrArg BackingStore.nextPage back).symm))

private theorem State.task {k} (f : Task → Task) (sid : ∀ t, t.space = (f t).space) :
    Files.WriteActions.KernelKeeps (State k) (modifyCurrentTask f) := by
  intro c last val old ran
  obtain ⟨tid,t,_,found,eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact ⟨⟨old.spaces,old.backing⟩,⟨old.free.files,old.free.vms⟩,
    old.pages.trans (PageStep.setTask _ _ _ found (sid t))⟩

private theorem State.install {k u : KernelData} (old : State k u) (table fd)
    (file : OpenFile) (flag : Bool) (safe : ∀ obj, file.target ≠ .driver (.kvm obj)) :
    State k (u.installOpenFile table fd file flag) := by
  refine ⟨⟨old.spaces,old.backing⟩,⟨?_,old.free.vms⟩,old.pages.trans (tables (k := u))⟩
  intro id opened got
  rw [openFiles_installOpenFile] at got
  split at got
  · cases got; exact safe
  · exact old.free.files _ _ got

/-- The close, dup2, pause, socket and identity handlers preserve VM and backing,
including driver release on replacing or closing a descriptor. -/
theorem handler {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33,34,41,117,119])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    SameMemory s.external r.kernel ∧ PageStep s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  have old : State s.external s.external := ⟨.refl _,mi.pid1.noKvm,.refl _⟩
  suffices frame : State s.external r.kernel from ⟨frame.toSameMemory,frame.pages⟩
  have release {k u : KernelData} {f es} (done_ : k.releaseOpenFileCheckedE f = .ok (u,es))
      (source : State s.external k) (sockets : OnlyVsockSockets k) : State s.external u := by
    have v := release_checked_storage source.free sockets done_
    exact ⟨source.toSameMemory.trans ⟨v.spaces,v.backing⟩,v.free,
      source.pages.trans (tables v.tasks v.spaces v.fs v.backing)⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n | n | n | n | n | n
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun x : State s.external _ => x.free)
      (handler := Handler.returning fun raw => Syscalls.Files.Close.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := Walk.returning_run body
    rcases Files.close_run_selected _ inner with eq | ⟨caller, f, es, _, closed⟩
    · exact eq ▸ old
    · exact release closed ⟨⟨old.spaces,old.backing⟩,⟨old.free.files,old.free.vms⟩,tables⟩ mi.sockets
  · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun x : State s.external _ => x.free)
      (handler := Handler.returning fun raw => Syscalls.Files.Dup2.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := Walk.returning_run body
    rcases Installs.dup2_run _ inner with eq | ⟨_, caller, d, _, _, _, placed | ⟨f, es, closed⟩⟩
    · exact eq ▸ old
    · rw [placed]; exact ⟨⟨old.spaces,old.backing⟩,⟨old.free.files,old.free.vms⟩,tables⟩
    · exact release closed ⟨⟨old.spaces,old.backing⟩,⟨old.free.files,old.free.vms⟩,tables⟩ mi.sockets
  · have num : Engine.syscallNumber call.entry.context = 34 := BitVec.eq_of_toNat_eq n
    rw [(pause_kernel call (num ▸ ran)).1]
    exact ⟨⟨old.spaces,old.backing⟩,⟨old.free.files,old.free.vms⟩,
      PageStep.setTask _ _ _ (pendingSyscall_lookup call).2.1 rfl⟩
  · rw [show Engine.syscallNumber call.entry.context = 41 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.returning_noKvm old (fun x => x.free) (f := fun a => Socket.Create.execute (.decode a)) rfl _ ran
    apply Installs.socket_preserves
    · intro k table fd h
      exact ⟨⟨h.spaces,h.backing⟩,⟨h.free.files,h.free.vms⟩,h.pages.trans (tables (k := k))⟩
    · intro k table fd sockets id status flag h
      have mid : State s.external {k with sockets} := ⟨⟨h.spaces,h.backing⟩,⟨h.free.files,h.free.vms⟩,h.pages.trans (tables (k := k))⟩
      exact mid.install table fd _ flag (fun _ eq => nomatch eq)
  · rw [show Engine.syscallNumber call.entry.context = 117 from BitVec.eq_of_toNat_eq n] at ran
    exact Walk.returning_noKvm old (fun x => x.free) (f := Setresid.execute .user) rfl
      (Procs.setresid_preserves .user raw (fun f => State.task (fun t => {t with credentials := f t}) (fun _ => rfl))) ran
  · rw [show Engine.syscallNumber call.entry.context = 119 from BitVec.eq_of_toNat_eq n] at ran
    exact Walk.returning_noKvm old (fun x => x.free) (f := Setresid.execute .group) rfl
      (Procs.setresid_preserves .group raw (fun f => State.task (fun t => {t with credentials := f t}) (fun _ => rfl))) ran

end SameMemory
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
