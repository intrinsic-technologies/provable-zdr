import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileMemory

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentFileMemory
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame

private theorem space_at_child {s u : KernelState} {tid t} (frame : ParentFileMemory s.external u.external)
    (alloc : PageAlloc s.external) (other : tid ≠ pid1) (source : ForkMemory s tid)
    (regions : ChildRegions s tid) (found : s.external.task? tid = some t) :
    u.external.space? t.space = s.external.space? t.space := by
  obtain ⟨⟨sp,vm,_⟩,_⟩ := source _ found
  exact (frame.space _ (alloc.peers _ _ other found).1 _ vm (regions _ found _ vm)).trans vm.symm

theorem still_private {s u : KernelState} {tid} (frame : ParentFileMemory s.external u.external)
    (alloc : PageAlloc s.external) (other : tid ≠ pid1) (source : ForkMemory s tid)
    (regions : ChildRegions s tid) (old : PrivateMappings s tid) : PrivateMappings u tid := by
  intro t found vm space a m pb mapped back
  obtain ⟨v,was,same⟩ := (frame.pages alloc).tasks _ _ found
  have before := (space_at_child frame alloc other source regions was).symm.trans (same ▸ space)
  exact (old _ was _ before _ _ _ mapped back).of_frame (frame.pages alloc)

theorem still_regions {s u : KernelState} {tid} (frame : ParentFileMemory s.external u.external)
    (alloc : PageAlloc s.external) (other : tid ≠ pid1) (source : ForkMemory s tid)
    (regions : ChildRegions s tid) : ChildRegions u tid := by
  intro t found sp vm
  obtain ⟨v,was,same⟩ := (frame.pages alloc).tasks _ _ found
  exact regions _ was _ ((space_at_child frame alloc other source regions was).symm.trans (same ▸ vm))

theorem task_read {s u : KernelState} {tid t} (frame : ParentFileMemory s.external u.external)
    (alloc : PageAlloc s.external) (other : tid ≠ pid1) (source : ForkMemory s tid)
    (regions : ChildRegions s tid) (old : PrivateMappings s tid) (found : u.external.task? tid = some t)
    (a : Nat) : taskByte u tid a = taskByte s tid a := by
  obtain ⟨v,was,same⟩ := (frame.pages alloc).tasks _ _ found
  have spaces := space_at_child frame alloc other source regions was
  obtain ⟨⟨sp,vm,_⟩,_⟩ := source _ was
  simp only [taskByte,found,was,Option.bind_eq_bind,Option.bind_some,← same,spaces,vm]
  split <;> try rfl
  exact ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.reads_at) sp a (fun m pb hit back =>
      frame.read pb (old _ was _ vm _ _ _ hit back) _ (Nat.mod_lt _ (by decide)))).2

theorem fork_memory {s u : KernelState} {tid} (frame : ParentFileMemory s.external u.external)
    (alloc : PageAlloc s.external) (other : tid ≠ pid1) (regions : ChildRegions s tid)
    (old : PrivateMappings s tid) (source : ForkMemory s tid) : ForkMemory u tid := by
  intro later found
  obtain ⟨v,was,same⟩ := (frame.pages alloc).tasks _ _ found
  have spaces := space_at_child frame alloc other source regions was
  obtain ⟨⟨sp,vm,image⟩,bss⟩ := source _ was
  rw [← same]
  refine ⟨⟨sp,spaces.trans vm,?_⟩,?_⟩
  · intro x member
    obtain ⟨low,m,mapped,executable,byte⟩ := image x member
    refine ⟨low,m,mapped,executable,Eq.trans ?_ byte⟩
    exact ((privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.PeerBytes
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.reads_at) sp x.1.toNat (fun m pb hit back =>
        frame.read pb (old _ was _ vm _ _ _ hit back) _ (Nat.mod_lt _ (by decide)))).1
  · intro a inside
    obtain ⟨sp,m,pb,space,rest⟩ := bss a inside
    exact ⟨sp,m,pb,spaces.trans space,rest⟩

theorem complete {s u : KernelState} {tid answers r es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) (handler : ParentFileMemory s.external r.kernel) :
    ParentFileMemory s.external u.external := by
  obtain ⟨⟨_,ready,noRestore⟩,_⟩ := KernelFrame.handlerKept mi pending ran
  have after_ := KernelFrame.completion ready noRestore done_
  have store := after_.stored (handler_unregistered mi call ran)
  have origins : TaskSpaceOrigins r.kernel u.external := by
    intro id t found
    obtain ⟨old,was,keep⟩ := after_.child.tasks _ _ found
    exact ⟨old,was,keep.1.symm⟩
  have fs := congrArg KernelData.fileSystem store.fields
  exact handler.trans (of_parent (.of_tables origins store.spaces fs store.backing)) mi.peerPages.2

end ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentFileMemory
