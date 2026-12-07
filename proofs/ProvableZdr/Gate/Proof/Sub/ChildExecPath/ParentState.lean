import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentCopies

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- During a parent handler, every successful lookup of the caller gives
space zero. The property also permits the handler to relinquish the CPU. -/
structure ParentState (base k : KernelData) : Prop where
  memory : ParentMemory base k
  allocated : PageAlloc base
  caller : ∀ t, k.currentTask? = some t → t.space = ⟨0⟩
  ready : Files.DeliveryReady k
  free : VM.NoKvm k
  sockets : OnlyVsockSockets k

namespace ParentState

theorem start {s : KernelState} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (selected : s.external.current = some pid1) : ParentState s.external s.external := by
  refine ⟨.refl _,mi.peerPages.2,?_,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,
    mi.pid1.noKvm,mi.sockets⟩
  intro t found
  exact pk.pid1Space _ (by simpa only [KernelData.currentTask?,selected,Option.bind_some] using found)

theorem alloc {base k} (h : ParentState base k) : PageAlloc k := h.allocated.step (h.memory.pages h.allocated)

theorem tables {base k u : KernelData} (h : ParentState base k)
    (tasks : u.tasks = k.tasks := by rfl) (sel : u.current = k.current := by rfl)
    (spaces : u.spaces = k.spaces := by rfl) (fs : u.fileSystem = k.fileSystem := by rfl)
    (back : u.backing = k.backing := by rfl)
    (ready : Files.DeliveryReady u := by exact ⟨h.ready.root,h.ready.init,h.ready.actions⟩)
    (free : VM.NoKvm u := by first | exact ⟨h.free.files,h.free.vms⟩ | exact VM.noKvm_mapEpolls h.free _)
    (sock : OnlyVsockSockets u := by exact h.sockets) : ParentState base u := by
  have rows : TaskSpaceOrigins k u := fun _ t found => ⟨t,by simpa only [KernelData.task?,tasks] using found,rfl⟩
  refine ⟨h.memory.trans (.of_tables rows spaces fs back) h.allocated,h.allocated,?_,ready,free,sock⟩
  intro t found
  have same : u.task? = k.task? := funext fun _ => by simp only [KernelData.task?,tasks]
  exact h.caller _ (by simpa only [KernelData.currentTask?,sel,same] using found)

theorem of_copy {base k u : KernelData} (h : ParentState base k) (memory : ParentMemory k u)
    (frame : Procs.MemoryFrame k u) : ParentState base u := by
  cases frame
  exact ⟨h.memory.trans memory h.allocated,h.allocated,h.caller,⟨h.ready.root,h.ready.init,h.ready.actions⟩,
    ⟨h.free.files,h.free.vms⟩,h.sockets⟩

theorem copy {base k u : KernelData} {addr bytes} (h : ParentState base k) (written : k.copyToUser addr bytes = some u) :
    ParentState base u := h.of_copy (.copy h.alloc h.caller written) (.copy written)

theorem failed {base k : KernelData} (h : ParentState base k) (addr n : Nat) : ParentState base (k.failedStore addr n) :=
  h.of_copy (.failed k addr n h.alloc h.caller) (.failedStore k addr n)

theorem grow {base k : KernelData} {start count : Nat} {stack : AddressSpace.Mapping} (h : ParentState base k)
    (upper : k.mappingAt? ⟨0⟩ ((start+count)*BackingStore.pageSize) = some stack) :
    ParentState base (StackGrowth.grow k ⟨0⟩ start count stack.permissions stack.kind) := by
  have f := h.memory.trans (.grow upper) h.allocated
  refine ⟨f,h.allocated,?_,?_,?_,?_⟩
  all_goals unfold StackGrowth.grow; split <;> first
    | exact h.caller
    | exact ⟨h.ready.root,h.ready.init,h.ready.actions⟩
    | exact ⟨h.free.files,h.free.vms⟩
    | exact h.sockets

theorem setTask {base k : KernelData} {i t} (h : ParentState base k) (found : k.task? i = some t)
    (v : Task) (space : t.space = v.space := by rfl) (group : t.process = v.process := by rfl) :
    ParentState base (k.setTask i v) := by
  refine ⟨h.memory.trans (.of_same (PageStep.setTask _ _ _ found space) ⟨rfl,rfl⟩) h.allocated,h.allocated,
    ?_,⟨h.ready.root,?_,h.ready.actions⟩,⟨h.free.files,h.free.vms⟩,h.sockets⟩
  · intro actor active
    obtain ⟨tid,sel,row⟩ := Option.bind_eq_some_iff.mp active
    rw [task?_setTask] at row
    split at row
    · rename_i here
      subst tid
      cases row
      exact space ▸ h.caller _ (by simpa only [KernelData.currentTask?,show k.current = some i from sel,
        Option.bind_some] using found)
    · exact h.caller _ (by simpa only [KernelData.currentTask?,show k.current = some tid from sel,
        Option.bind_some] using row)
  · rw [task?_setTask]
    split
    · rename_i here
      subst i
      simpa only [found,Option.map_some,group] using h.ready.init
    · exact h.ready.init

end ParentState
end ProvableZdr.Gate.Proof.Sub.ChildExecPath
