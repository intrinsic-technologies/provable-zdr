import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault
import ProvableZdr.Gate.Proof.Machine.Extra.ChildEngineOpen

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem byte_mapping {sp : AddressSpace} {back : BackingStore} {a b}
    (read : sp.readByte? back .read a = some b) :
    ∃ m pb, sp.mappingAt? a = some m ∧ m.backing = some pb := by
  cases atM : sp.mappingAt? a with
  | none => simp [AddressSpace.readByte?,AddressSpace.resolve,atM] at read
  | some m =>
    cases backing : m.backing with
    | none => simp [AddressSpace.readByte?,AddressSpace.resolve,atM,backing] at read
    | some pb => exact ⟨m,pb,rfl,backing⟩

/-- A retry faults at or after the supplied pointer. Both ends of the
three-byte path are mapped, so its last byte is below the unmapped start. -/
private theorem path_after_growth {k : KernelData} {task : Task} {sp : AddressSpace} {start count perm kind a}
    (vm : k.space? task.space = some sp)
    (allocated : ∀ q pb : Nat, (sp.pages[q]?).bind (·.backing) = some pb → pb < k.backing.nextPage)
    (above : a / BackingStore.pageSize ≤ start) (hole : sp.mapping? start = none)
    {name : UInt8} (path : (sp.readPrefix k.backing .read a 3).bytes = [47,name,0]) :
    ∃ grown, (StackGrowth.grow k task.space start count perm kind).space? task.space = some grown ∧
      (grown.readPrefix (StackGrowth.grow k task.space start count perm kind).backing .read a 3).bytes =
        [47,name,0] := by
  obtain ⟨first,slash,tail⟩ := readPrefix_cons path
  obtain ⟨second,letter,tail⟩ := readPrefix_cons tail
  obtain ⟨third,nul,_⟩ := readPrefix_cons tail
  obtain ⟨left,_,atLeft,_⟩ := byte_mapping slash
  obtain ⟨right,_,atRight,_⟩ := byte_mapping nul
  have leftMapped : a / BackingStore.pageSize ≠ start := by rintro eq; unfold AddressSpace.mappingAt? at atLeft; rw [eq,hole] at atLeft; cases atLeft
  have rightMapped : (a+1+1) / BackingStore.pageSize ≠ start := by rintro eq; unfold AddressSpace.mappingAt? at atRight; rw [eq,hole] at atRight; cases atRight
  change a / 4096 ≤ start at above
  change a / 4096 ≠ start at leftMapped
  change (a+1+1) / 4096 ≠ start at rightMapped
  have below : (a+1+1) / 4096 < start := by omega
  obtain ⟨grown,space,keep⟩ := open_growth_space vm start count perm kind
  have byte {addr value} (lt : addr / 4096 < start) (read : sp.readByte? k.backing .read addr = some value) :
      grown.readByte? (StackGrowth.grow k task.space start count perm kind).backing .read addr = some value := by
    obtain ⟨m,pb,atM,back⟩ := byte_mapping read
    have loc : LinuxUserProofs.Memory.location sp addr = some (pb,addr % BackingStore.pageSize) := by
      simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,atM,back]
    have low := allocated _ _ (VM.location_backing_page loc)
    simpa only [AddressSpace.readByte?,AddressSpace.resolve,keep addr lt,atM,back,bind,Option.bind,Option.map_some,
      VM.stackGrowth_read_below _ _ _ _ _ _ _ _ low (Nat.mod_lt _ (by decide))] using read
  refine ⟨grown,space,?_⟩
  simp only [AddressSpace.readPrefix,first,second,third,Bool.not_true,Bool.false_eq_true,↓reduceIte,
    byte (by omega) slash,byte (by omega) letter,byte below nul]

/-- The three-byte pathname survives each fault actually raised by the open handler. -/
theorem open_path_after_retry {s tid} (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid)
    (child : tid ≠ pid1) {c : Context} {id start count rem stack}
    (growth : KernelFrame.Grows s.external c.kernel)
    (policy : Llama2c.OpenPathOk {s with external := c.kernel} (Engine.syscallArguments call.entry.context).arg1)
    (failed : (Open.execute (.decode (Engine.syscallArguments call.entry.context))).run c =
      .error (.input (.grewStack id start count rem)))
    (boundary : c.kernel.mappingAt? ⟨id⟩ ((start+count)*BackingStore.pageSize) = some stack) :
    Llama2c.OpenPathOk {s with external := StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind}
      (Engine.syscallArguments call.entry.context).arg1 := by
  obtain ⟨current,found,_⟩ := pendingSyscall_lookup call
  have q := growth.quiet
  have row : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?,q.tasks] using found
  have selected := q.current.trans current
  have active : c.kernel.currentTask? = some call.task := by simp only [KernelData.currentTask?,selected,Option.bind_some,row]
  obtain ⟨sp,vm,literal⟩ := policy
  have old : c.kernel.space? call.task.space = some sp := by simpa only [KernelData.currentSpace?,active,Option.bind_some] using vm
  obtain ⟨rfl,above,hole⟩ := open_fault_page active old failed
  have alloc : PageAlloc c.kernel := by
    apply growth.induct_state (A := PageAlloc) mi.peerPages.2
    intro k id start count stack bound pre
    exact pre.step (PageStep.retryGrowth bound pre)
  have low := (alloc.peers tid call.task child row).2 sp old
  have result {name : UInt8} (bytes : (sp.readPrefix c.kernel.backing .read
      (Engine.syscallArguments call.entry.context).arg1.toNat 3).bytes = [47,name,0]) :=
    path_after_growth (count := count) (perm := stack.permissions) (kind := stack.kind) old low above hole bytes
  have frame := Quiet.grow c.kernel call.task.space start count stack.permissions stack.kind
  have afterTask : (StackGrowth.grow c.kernel call.task.space start count stack.permissions stack.kind).currentTask? =
      some call.task := by
    simp only [KernelData.currentTask?,frame.current,selected,Option.bind_some]
    simpa only [KernelData.task?,frame.tasks] using row
  rcases literal with checkpoint | tokenizer
  · obtain ⟨grown,vm',bytes⟩ := result (checkpoint.trans (by decide +kernel : Llama2c.cPath "/m" = [47,109,0]))
    exact ⟨grown,by simpa only [KernelData.currentSpace?,afterTask,Option.bind_some] using vm',
      .inl (bytes.trans (by decide +kernel))⟩
  · obtain ⟨grown,vm',bytes⟩ := result (tokenizer.trans (by decide +kernel : Llama2c.cPath "/t" = [47,116,0]))
    exact ⟨grown,by simpa only [KernelData.currentSpace?,afterTask,Option.bind_some] using vm',
      .inr (bytes.trans (by decide +kernel))⟩

theorem engine_open_reply {h s w answers tid r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (stdio : EngineStdio s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : ReplyEffect s r :=
  engine_open_of_growth inv mi stdio call child number ran (open_path_after_retry mi call child)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
