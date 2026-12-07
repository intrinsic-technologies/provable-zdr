import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileWrites
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentSignal

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls KernelFrame

/-- File I/O may synchronize VMAs in other processes. The caller and the
device tables remain available for the rest of the syscall. -/
structure FileState (base k : KernelData) : Prop where
  memory : ParentFileMemory base k
  allocated : PageAlloc base
  now : ParentState k k

namespace FileState
variable {base k u : KernelData}

theorem from_parent (h : ParentState base k) : FileState base k :=
  ⟨.of_parent h.memory,h.allocated,⟨.refl _,h.alloc,h.caller,h.ready,h.free,h.sockets⟩⟩

theorem strong (h : FileState base k) (next : ParentState k u) : FileState base u :=
  ⟨h.memory.trans (.of_parent next.memory) h.allocated,h.allocated,
    ⟨.refl _,next.alloc,next.caller,next.ready,next.free,next.sockets⟩⟩

theorem lift {α : Type} {op : SysM α} (action : ∀ {origin}, ParentAction (ParentState origin) op) :
    ParentAction (FileState base) op := by
  constructor
  · intro c last v h ran
    exact h.strong (action.ok h.now ran)
  · intro c sid first n rem h fail
    exact action.grew h.now fail

theorem grow {start n stack} (h : FileState base k)
    (upper : k.mappingAt? ⟨0⟩ ((start+n)*BackingStore.pageSize) = some stack) :
    FileState base (StackGrowth.grow k ⟨0⟩ start n stack.permissions stack.kind) :=
  h.strong (h.now.grow upper)

private theorem filesystem (h : FileState base k) (frame : ParentFileMemory k u)
    (q : Quiet k u) (opened : u.openFiles = k.openFiles) (kv : u.drivers.kvm = k.drivers.kvm) (sockets : u.sockets = k.sockets) :
    FileState base u := by
  have alloc := h.now.alloc.step (frame.pages h.now.alloc)
  refine ⟨h.memory.trans frame h.allocated,h.allocated,⟨.refl _,alloc,?_,(Handled.of_quiet q).ready h.now.ready,?_,?_⟩⟩
  · intro t found
    have same : u.task? = k.task? := funext fun _ => by simp only [KernelData.task?,q.tasks]
    exact h.now.caller t (by simpa only [KernelData.currentTask?,q.current,same] using found)
  · exact ⟨fun id file hit => h.now.free.files id file (opened ▸ hit),by simpa only [kv] using h.now.free.vms⟩
  · intro id sk found
    exact h.now.sockets id sk (by simpa only [KernelData.socket?,sockets] using found)

theorem strip (h : FileState base k) (id : FileId) (cred : Credentials) :
    FileState base (k.removeFilePrivileges id cred) :=
  filesystem h (.storage rfl rfl (Nat.le_refl _) (fun _ p => .inl p) (fun _ _ _ _ => rfl))
    (Quiet.removePrivileges k id cred) rfl rfl rfl

private theorem file_tables (id : FileId) (pos : Nat) (bytes : List UInt8) :
    let u := k.writeFile id pos bytes
    u.openFiles = k.openFiles ∧ u.drivers.kvm = k.drivers.kvm ∧ u.sockets = k.sockets := by
  unfold KernelData.writeFile
  repeat' first
    | exact ⟨rfl,rfl,rfl⟩
    | exact ⟨(BssStep.syncFile_meta _ _).2.2.1,(BssStep.syncFile_meta _ _).2.2.2.2.1,
        (BssStep.syncFile_meta _ _).2.2.2.1⟩
    | split

theorem written (h : FileState base k) (id pos bytes cred) :
    FileState base ((k.writeFile id pos bytes).removeFilePrivileges id cred) := by
  obtain ⟨opened,kv,sockets⟩ := file_tables (k := k) id pos bytes
  exact (filesystem h (.writeFile k h.now.alloc id pos bytes) (Quiet.writeFile k id pos bytes) opened kv sockets).strip id cred

theorem offset (h : FileState base k) {id file} (found : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    FileState base (k.setOpenFileOffset id file n) := h.strong <|
  h.now.tables (u := k.setOpenFileOffset id file n)
    (ready := ⟨h.now.ready.root,h.now.ready.init,h.now.ready.actions⟩) (sock := h.now.sockets)
    (free := VM.noKvm_setOpenFileOffset h.now.free id file n (h.now.free.files id file found))

theorem written_offset (h : FileState base k) (i pos bytes cred) {id file}
    (found : k.openFiles.openFiles.get? id = some file) (n : Nat) :
    FileState base (((k.writeFile i pos bytes).removeFilePrivileges i cred).setOpenFileOffset id file n) := by
  apply (written h i pos bytes cred).offset _ n
  change (k.writeFile i pos bytes).openFiles.openFiles.get? id = some file
  rw [(file_tables i pos bytes).1]
  exact found

end FileState
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
