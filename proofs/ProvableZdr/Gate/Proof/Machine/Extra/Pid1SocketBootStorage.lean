import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketScan
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.LinuxLemmas.LoadInit

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame

/-- Storage properties needed only along the prefix before a successful fork: init's table is
the only one. -/
def BootStorage (k : KernelData) : Prop :=
  ∀ id table, k.fileTable? id = some table → id = ⟨0⟩

namespace BootStorage
variable {k m : KernelData}

private theorem load {p exe argv envp cfg inherited choice s}
    (loaded : (Loader.loadInit p exe argv envp cfg inherited choice).toOption = some s)
    (isFresh : LinuxLemmas.Fresh inherited) : BootStorage s.external := by
  obtain ⟨_, rfl⟩ := LinuxLemmas.loadInit_build_fresh isFresh loaded
  rintro ⟨n⟩ table entry
  cases n with
  | zero => rfl
  | succ n => contradiction

theorem boot {b s} (loaded : sBoot installed gateElf b = some s) : BootStorage s.external := by
  unfold sBoot at loaded
  cases exe : readExecutable gateElf with
  | error err => simp [exe,Except.toOption] at loaded
  | ok image =>
    simp only [exe,Except.toOption] at loaded
    exact load (p := P) (exe := image) (argv := b.arguments) (envp := b.environmentOptions)
      (choice := b.choice) (cfg := _) (inherited := _) loaded ⟨rfl, rfl, rfl⟩

theorem table (h : BootStorage k) (id : FileTableId) (f : FileTable → FileTable) :
    BootStorage (k.modifyFileTable id f) := by
  intro key t hit
  rw [fileTable?_modifyFileTable] at hit
  split at hit
  · subst key
    obtain ⟨before,was,_⟩ := Option.map_eq_some_iff.mp hit
    exact h id before was
  · exact h key t hit

theorem install (h : BootStorage k) (table fd f fl) : BootStorage (k.installOpenFile table fd f fl) :=
  h.table table (·.insert fd ⟨k.freshOpenFile,fl⟩)

/-- A descriptor property depending only on table entries.
The PID-1 handlers may grow table capacity, remove a descriptor or install a fresh description. -/
structure DescriptorStorage where
  test : Std.TreeMap FileTableId FileTable compare → Prop
  reserve : ∀ (k : KernelData) tb fd, test k.fileTables →
    test (k.modifyFileTable tb (·.retainCapacity fd)).fileTables
  erase : ∀ (k : KernelData) tb fd, test k.fileTables →
    test (k.modifyFileTable tb (·.erase fd)).fileTables
  install : ∀ (k : KernelData) tb fd file flag, test k.fileTables →
    test (k.installOpenFile tb fd file flag).fileTables

namespace DescriptorStorage

def Holds (shape : DescriptorStorage) (k : KernelData) : Prop :=
  shape.test k.fileTables

theorem snapshot {shape : DescriptorStorage} (h : shape.Holds k)
    (eq : ForkHistory.Pid1FdsEq.TablesOpenEq k m) : shape.Holds m := by
  unfold Holds at *
  rw [eq.tables]
  exact h

theorem memory {shape : DescriptorStorage} (h : shape.Holds k) (fr : Procs.MemoryFrame k m) :
    shape.Holds m := by cases fr; exact h

theorem grow {shape : DescriptorStorage} (h : shape.Holds k) (id a n p kind) :
    shape.Holds (StackGrowth.grow k id a n p kind) := by unfold StackGrowth.grow; split <;> exact h

def boot : DescriptorStorage where
  test tabs := ∀ id table, tabs.get? id = some table → id = ⟨0⟩
  reserve k tb fd h := BootStorage.table (k := k) h tb (·.retainCapacity fd)
  erase k tb fd h := BootStorage.table (k := k) h tb (·.erase fd)
  install k tb fd file flag h := BootStorage.install (k := k) h tb fd file flag

end DescriptorStorage

theorem sole_of_site (site : LastSocketCloseBeforeFork)
    {h s w} (inv : Invariant installed h s w) (stored : AttemptPriorForksFail h → BootStorage s.external)
    (call : KernelData.PendingSyscall s.external pid1)
    (nr : Engine.syscallNumber call.entry.context = 3) : SoleAtClose s call := by
  intro id f sid fd old tag unique
  have nf := site inv call nr id f sid fd old tag unique
  have single := stored nf
  obtain ⟨_,actor,_⟩ := pendingSyscall_lookup call
  have tableAt := fd
  simp only [slot,actor,Option.bind_some,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at tableAt
  obtain ⟨table,hit,_⟩ := tableAt
  have taskId := single _ _ hit
  have domain := inv.endpoint.refined.lifetime.domain
  rw [noChild_before_fork nf] at domain
  exact scan call domain (fun key table was => (single _ table was).trans taskId.symm)
    id f sid fd old tag unique

end BootStorage
end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
