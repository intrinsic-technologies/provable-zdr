import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStorage
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkStore

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStorage
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack KernelFrame

theorem same {s u : KernelState} {tid} (old : WalkStorage s tid) (eq : u.external = s.external) :
    WalkStorage u tid := by
  exact ⟨by simpa only [ForkMemory,eq] using old.memory,
    by simpa only [PrivateMappings,eq] using old.isolated,by simpa only [ChildRegions,eq] using old.regions,
    fun _ found => (old.bytes _ (eq ▸ found)).same eq,
    fun _ found => (old.literals _ (eq ▸ found)).of_reads (fun _ => by simp only [taskByte,eq])⟩

/-- A concrete store by the child changes its own backing. The child still
owns the original pages and its gate image and protected words still read
correctly after the store. -/
theorem word {s u : KernelState} {tid addr n} (old : WalkStorage s tid)
    (mi : MachineInv s) (owner : KernelData.UserExecution s.external tid) {i es}
    (step : Engine.step P s (.run i) = .next u es) (value : BitVec n)
    (store : u.external = memStore s.external addr value)
    (inside : ∀ j < n / 8, Pid1BssAddress ((addr + BitVec.ofNat 64 j).toNat))
    (apart : StoreApart addr (n/8)) (argsApart : literalStoreApart addr (n/8)) : WalkStorage u tid := by
  obtain ⟨back,same⟩ := memStore_kernel_eq s.external addr value
  have tables : u.external = {s.external with backing := back} := store.trans same
  have pages := (KernelFrame.run mi step).pages mi.peerPages.2
  refine ⟨old.memory.word owner inside store,?_,?_,fun _ _ =>
    (old.bytes _ (TaskAt.lookup owner.toTaskAt)).store value store apart,fun _ _ =>
    (old.literals _ (TaskAt.lookup owner.toTaskAt)).store value store argsApart⟩
  · intro t found sp vm a m pb atPage cell
    rw [tables] at found vm
    exact (old.isolated t found sp vm a m pb atPage cell).of_frame pages
  · intro t found sp vm
    rw [tables] at found vm
    exact old.regions _ found _ vm

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkStorage
