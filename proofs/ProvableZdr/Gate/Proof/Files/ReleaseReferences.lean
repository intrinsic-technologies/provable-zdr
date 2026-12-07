import ProvableZdr.Gate.LinuxLemmas.Close
import ProvableZdr.Gate.Proof.Files.OpenReferences
import ProvableZdr.Gate.Proof.Files.Dispatch

namespace ProvableZdr.Gate.Proof.Files
open LinuxUser LinuxUser.Syscalls

private def descriptionsBelow (n : Nat) (t : OpenFileTable) :=
  ∀ p ∈ t.openFiles.toList, match p.2.target with
    | .file id => id < n
    | .driver d => ∀ id, d.node? = some id → id < n
    | _ => True

private theorem map_epolls {n table} (h : descriptionsBelow n table) (f) :
    descriptionsBelow n (table.mapEpolls f) := by
  rintro ⟨id,after⟩ member
  have eq := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  change (table.openFiles.map _)[id]? = some after at eq
  rw [Std.TreeMap.getElem?_map] at eq
  obtain ⟨before,was,eq⟩ := Option.map_eq_some_iff.mp eq
  have prior := h (id,before) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr was)
  split at eq <;> cases eq <;> first | trivial | exact prior

private theorem erased {k n} (old : BoundedReferences n k) (id : OpenFileId) :
    BoundedReferences n {k with openFiles := k.openFiles.erase id} := by
  refine ⟨old.tree,old.cwd,map_epolls ?_ _,old.spaces,old.execs⟩
  rintro ⟨fd,f⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.openFiles.openFiles.erase id)[fd]? = some f at found
  rw [Std.TreeMap.getElem?_erase] at found
  split at found <;> first | contradiction | exact old.opened (fd,f) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

private theorem eventfd {k n} (old : BoundedReferences n k) (id : OpenFileId) :
    BoundedReferences n (k.consumeEventfdCounter id).2 := by
  unfold KernelData.consumeEventfdCounter
  split <;> try exact old
  split <;> try exact old
  refine ⟨old.tree,old.cwd,?_,old.spaces,old.execs⟩
  rintro ⟨fd,f⟩ mem
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  change (k.openFiles.openFiles.insert id _)[fd]? = some f at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found; trivial
  · exact old.opened (fd,f) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

private theorem notify {k n} (old : BoundedReferences n k) (id events) :
    BoundedReferences n (k.notifyReady id events) :=
  ⟨old.tree,old.cwd,map_epolls old.opened _,old.spaces,old.execs⟩

private theorem irqfds {k n} (old : BoundedReferences n k) (vm) :
    BoundedReferences n (k.releaseKvmVmIrqfds vm) := by
  unfold KernelData.releaseKvmVmIrqfds
  split <;> try exact old
  rename_i v found
  generalize eq : List.foldl _ k v.irqfdRegistrations = endState
  have bound : BoundedReferences n endState := by
    rw [← eq]
    apply List.foldlRecOn (motive := BoundedReferences n) _ _ old
    intro state ih reg _
    dsimp only
    split <;> first | exact notify (eventfd ih _) _ _ | exact eventfd ih _
  exact ⟨bound.tree,bound.cwd,bound.opened,bound.spaces,bound.execs⟩

local macro "modifySpaceRefs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.StackReferences `ProvableZdr.Gate.Proof.Files.modSpace))
local macro "unmappedRefs" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Proof.Files.StackReferences `ProvableZdr.Gate.Proof.Files.unmapped))

private theorem destroy_vm {k n} (old : BoundedReferences n k) (sid id vm «slots») :
    BoundedReferences n (k.destroyKvmVm sid id vm «slots») := by
  unfold KernelData.destroyKvmVm
  split <;> try exact ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩
  split <;> try exact ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩
  rename_i address _ _
  have changeSpace : BoundedReferences n (k.unmapPages vm.space (address / KernelData.pageSize) 1) :=
    modifySpaceRefs old vm.space _ (fun sp h => unmappedRefs h (address / KernelData.pageSize) 1)
  exact ⟨changeSpace.tree,changeSpace.cwd,changeSpace.opened,changeSpace.spaces,changeSpace.execs⟩

private theorem driver_reference_cleanup {k n} (old : BoundedReferences n k) (file) :
    BoundedReferences n ((k.releaseDriverFile file).releaseDriverReferences file) := by
  have driver : BoundedReferences n (k.releaseDriverFile file) := by
    unfold KernelData.releaseDriverFile
    repeat' first | exact old | exact irqfds old _ | split
  have irq {s : KernelData} (prior : BoundedReferences n s) :
      BoundedReferences n (s.releaseEventfdIrqfd file) := by
    unfold KernelData.releaseEventfdIrqfd
    apply List.foldlRecOn (motive := BoundedReferences n) _ _ prior
    rintro _ h ⟨_,_⟩ _
    exact ⟨h.tree,h.cwd,h.opened,h.spaces,h.execs⟩
  have io {s : KernelData} (prior : BoundedReferences n s) :
      BoundedReferences n (s.releaseEventfdIoeventfds file) := by
    unfold KernelData.releaseEventfdIoeventfds
    apply List.foldlRecOn (motive := BoundedReferences n) _ _ prior
    rintro _ h ⟨_,_⟩ _
    exact ⟨h.tree,h.cwd,h.opened,h.spaces,h.execs⟩
  unfold KernelData.releaseDriverReferences
  repeat' first | exact driver | exact io (irq driver) | split

local macro "releaseResources" : term => `(LinuxUserProofs.VM.releasedFileResources)

theorem release_resource_references {k n} (old : BoundedReferences n k) (file) :
    BoundedReferences n (releaseResources k file) := by
  have readers {s : KernelData} (p : BoundedReferences n s) (id mask) :
      BoundedReferences n (s.notifyPipeReaders id mask) :=
    ⟨p.tree,p.cwd,map_epolls p.opened _,p.spaces,p.execs⟩
  have writers {s : KernelData} (p : BoundedReferences n s) (id mask) :
      BoundedReferences n (s.notifyPipeWriters id mask) :=
    ⟨p.tree,p.cwd,map_epolls p.opened _,p.spaces,p.execs⟩
  have drop {s : KernelData} (p : BoundedReferences n s) :
      BoundedReferences n s.dropUnopenedPipes :=
    ⟨p.tree,p.cwd,p.opened,p.spaces,p.execs⟩
  unfold LinuxUserProofs.VM.releasedFileResources
  apply drop
  have removed := erased (driver_reference_cleanup old file) file
  repeat' first | exact removed | exact writers (readers removed _ _) _ _ | split

theorem release_references {k n} (old : BoundedReferences n k) (space «slots») :
    BoundedReferences n (k.releaseKvm space «slots») := by
  have released : BoundedReferences n k.releaseKvmFiles := by
    unfold KernelData.releaseKvmFiles
    apply List.foldlRecOn (motive := BoundedReferences n) _ _ old
    rintro u prior ⟨id,f⟩ _
    dsimp only
    repeat' first | exact prior | exact erased prior _ | exact erased (irqfds prior _) _ | split
  unfold KernelData.releaseKvm
  apply List.foldlRecOn (motive := BoundedReferences n) _ _ released
  rintro u prior ⟨_,vm⟩ _
  dsimp only
  split <;> first | exact prior | exact destroy_vm prior _ _ _ _

theorem driver_references {ctx last : Context} {space : AddressSpaceId} {n}
    (old : BoundedReferences n ctx.kernel)
    (ran : (Driver.releaseUnheld space).run ctx = .ok ((),last)) :
    BoundedReferences n last.kernel := by
  unfold Driver.releaseUnheld Kvm.releaseUnheld at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  simp only [bind,Except.bind] at ran
  split at ran <;> try contradiction
  rename_i pair parsed
  cases ran
  exact release_references old space (fun id => !pair.1.contains id)

/-- The driver sweep runs on every returning syscall, including after an error
return from the handler. Its APIC teardown can remove a region. -/
theorem dispatch_references {k nr raw answers cpu result body}
    (which : catalog.lookup nr = some (Handler.returning body))
    (handler : ∀ {ctx next v}, BoundedReferences ctx.kernel.fileSystem.nextFile ctx.kernel →
      (body raw).run ctx = .ok (v,next) → BoundedReferences next.kernel.fileSystem.nextFile next.kernel)
    (old : BoundedReferences k.fileSystem.nextFile k)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) :
    BoundedReferences result.kernel.fileSystem.nextFile result.kernel := by
  obtain ⟨v,last,space,post,ran,_,sweep,eq⟩ := dispatch_return which done
  have atReturn := handler old ran
  have tree := (driver_frame sweep).2.1
  rw [eq,tree]
  exact driver_references atReturn sweep

/-- Full syscall 2 dispatch preserves the file allocator invariant, for all
arguments, all accepted answers and every return value. -/
theorem open_dispatch_references {k raw answers cpu result}
    (old : BoundedReferences k.fileSystem.nextFile k)
    (done : Syscalls.execute k 2 raw answers cpu = .ok result) :
    BoundedReferences result.kernel.fileSystem.nextFile result.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Files.Open.execute (Files.Open.Arguments.decode raw))) := rfl
  exact dispatch_references which (open_dispatch_body_references _) old done

end ProvableZdr.Gate.Proof.Files
