import ProvableZdr.Llama2c.ReadCheckpoint.MappedFile
import ProvableZdr.Llama2c.ReadCheckpoint.WrapperState

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open Mallocng Musl.Mman Mmap.MmapFile Mmap

private theorem chosenMachine {k : KernelData} {id : AddressSpaceId} {sp m} (d : Source k)
    (choice : Mmap.Choice sp m fileArgs (.ofFile fileArgs false)) (ready : Musl.CallsReady k) :
    let dst := (chosenEffect k id d.file.file choice).kernel
    Musl.CallsReady dst ∧ dst.currentProcess? = k.currentProcess? := by
  let dst := (chosenEffect k id d.file.file choice).kernel
  have fields := chosen_fields d id choice
  have tasks (t : Tid) : dst.task? t=k.task? t := congrArg (fun tab => tab.get? t) fields.2.2.1
  have procs (p : ProcessId) : dst.process? p = k.process? p := congrArg (fun tab => tab.get? p) fields.2.2.2.2.1
  have current := chosen_currentTask d id choice
  refine ⟨⟨fun u hu => by
    obtain ⟨quiet,rseq⟩ := ready.quiet u (current ▸ hu)
    exact ⟨quiet,rseq.of_tasks fields.2.2.1⟩,chosen_noKvm d id choice ready.kvm,?_⟩,?_⟩
  · intro t pc handler
    apply ready.noHandler t pc
    exact (HandlerAt.congr (congrArg (Option.map Task.process) (tasks t)) fields.2.2.2.2.1).mp handler
  · change dst.currentProcess?=k.currentProcess?
    unfold KernelData.currentProcess?
    rw [show dst.currentTask?=k.currentTask? from current]
    cases k.currentTask? with
    | none => rfl
    | some u => exact procs u.process


/-- The private, read-only mapping leaves the program break in place and does
    not increase the allocator's writable data-page charge. -/
theorem mmapLayout {a : Activation} {o rs} (r : FileReady a) (post : fileSpec.post a o rs) :
    ∃ out, o.store.currentSpace? = some out ∧ Basic.Space.RegionsOk out ∧
      out.programBreak = (Memory.space a.caller.mem).programBreak ∧
      spaceDataPages out ≤ spaceDataPages (Memory.space a.caller.mem) := by
  obtain ⟨t,s,_,_,_,cur,_,before,_,effect,_,_,_,after_,_⟩ := post
  obtain ⟨task,sp,atTask,atSpace,src,choice,_,_,rfl⟩ := effect
  let dst := (chosenEffect s.external task.space src.file.file choice).kernel
  have sel := (before.currentSpace cur).symm.trans atSpace
  have view : Memory.space a.caller.mem = sp := by simp only [Memory.space,sel,Option.getD_some]
  have valid := r.valid sp sel
  have found : s.external.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?,atTask,Option.bind_some] using atSpace
  have target : ∃ out, dst.space? task.space = some out ∧ Basic.Space.RegionsOk out ∧
      out.programBreak=sp.programBreak ∧ Basic.Space.Budget.wp out ≤ Basic.Space.Budget.wp sp := by
    cases choice with
    | failed _ => exact ⟨sp,found,valid,rfl,Nat.le_refl _⟩
    | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
    | allocated addr =>
      obtain ⟨out,hit,ok,brk,budget⟩ := installedRegions (BitVec.ofNat 64 addr.val) 3 found src.contents src.dense
      unfold installed at hit
      rw [(placementOfCandidate addr.property).2] at hit
      exact ⟨out,hit,ok valid,brk,budget⟩
  obtain ⟨out,hit,good,brk,budget⟩ := target
  have now := (chosen_fields src task.space choice).2.2.2.1.trans (before.current.trans cur)
  refine ⟨out,(after_.currentSpace now).trans ?_,good,view ▸ brk,view ▸ budget⟩
  change dst.currentTask?.bind _ = some out
  rw [show dst.currentTask? = some task from (chosen_currentTask src _ choice).trans atTask]
  exact hit

/-- The actual checkpoint mmap wrapper preserves the kernel conditions needed
    by the allocator called from memory_map_weights. -/
theorem mmapHeapSysWithProcess {a : Activation} {o rs} (r : FileReady a) (post : fileSpec.post a o rs)
    (sys : HeapSys a.caller.mem) : HeapSys o.store ∧ o.store.currentProcess?=a.caller.mem.currentProcess? := by
  have layout := mmapLayout r post
  have ⟨allocated,apart,_⟩ := mmapFileMemory r post sys.allocated sys.files
  obtain ⟨t,s,_,_,_,cur,_,before,_,effect,_,_,_,after_,_⟩ := post
  have first := keptMachine before cur r.noTimer sys.ready
  have active := before.current.trans cur
  obtain ⟨_,_,_,front⟩ := keptQuiet before r.noTimer
  have quiet : NoArmedTimer s.external := front ▸ r.noTimer
  obtain ⟨task,sp,atTask,atSpace,src,choice,_,_,rfl⟩ := effect
  let dst := (chosenEffect s.external task.space src.file.file choice).kernel
  have fields := chosen_fields src task.space choice
  have nt : NoArmedTimer dst := fun id f state dl lookup => quiet id f state dl (fields.1 ▸ lookup)
  have now := fields.2.2.2.1.trans active
  have machine := chosenMachine (id:=task.space) src choice first.1
  have last := keptMachine after_ now nt machine.1
  obtain ⟨out,sel,ok,_⟩ := layout
  refine ⟨?_,last.2.trans (machine.2.trans first.2)⟩
  exact ⟨last.1,⟨out,sel,ok⟩,allocated,apart,last.2.trans (machine.2.trans first.2) ▸ sys.process⟩

theorem mmapHeapSys {a : Activation} {o rs} (r : FileReady a) (post : fileSpec.post a o rs)
    (sys : HeapSys a.caller.mem) : HeapSys o.store :=
  (mmapHeapSysWithProcess r post sys).1

/-- The wrapper keeps global injectivity when the inode has distinct physical
    pages and none of those pages is present in the input address space. -/
theorem mmapTimerInjective {a : Activation} {o rs} (r : ReadyWith a True) (post : timerFileSpec.post a o rs)
    (inj : AllInjective a.caller.mem)
    (unique : ∀ i j page, a.src.pages.get? i = some page → a.src.pages.get? j = some page → i = j)
    (separate : ∀ x i page off, a.src.pages.get? i = some page →
      Memory.location (Memory.space a.caller.mem) x ≠ some (page,off)) : AllInjective o.store := by
  obtain ⟨t,s,_,_,_,cur,_,before,_,effect,_,_,_,after_,_⟩ := post
  obtain ⟨task,sp,atTask,atSpace,src,choice,id_,_,rfl⟩ := effect
  have srcSpace := before.space (fun _ => rfl)
  have view : Memory.space s.external=sp := by simp only [Memory.space,atSpace,Option.getD_some]
  have actual : Memory.space a.caller.mem=sp := srcSpace.symm.trans view
  have sel := before.currentSpace cur
  have found : s.external.space? task.space=some sp := by
    simpa only [KernelData.currentSpace?,atTask,Option.bind_some] using atSpace
  have valid := r.valid sp (sel ▸ atSpace)
  have fresh : ∀ x mp pg, sp.mappingAt? x = some mp → mp.kind.filePage? = some pg → pg.file ≠ src.file.file :=
    fun x mp pg hm hp => id_ ▸ r.fresh x mp pg (actual ▸ hm) hp
  have pre := (keptFileViews before).2
  have same : src.pages=a.src.pages := by
    have orig : s.external.fileSystem.contents.get? src.file.file = some (.known Spec.Llama2c.ckptLen a.src.pages) := by
      rw [id_,pre]; exact a.src.contents
    injection src.contents.symm.trans orig with info
    injection info
  have prior : AllInjective s.external := by unfold AllInjective Injective at *; rw [srcSpace]; exact inj
  unfold AllInjective Injective
  rw [after_.space (fun _ => rfl)]
  cases choice with
  | failed _ => exact prior
  | failedAfterUnmap _ h => exact ((by decide : fileArgs.replaces ≠ true) h).elim
  | allocated addr =>
    have h := Basic.Space.mmapFileRO_injective atTask found valid src.contents src.dense addr.val lengthWord 3
      (fun x _ mp pg hm hp => fresh x mp pg hm hp) (fun _ => True) prior (same ▸ unique)
      (fun x _ _ i page off pg => actual ▸ separate x i page off (same ▸ pg))
    intro x y _ _ ne cell hx hy
    exact h x y (.inl trivial) (.inl trivial) ne cell hx hy

theorem mmapInjective {a : Activation} {o rs} (r : FileReady a) (post : fileSpec.post a o rs)
    (inj : AllInjective a.caller.mem)
    (unique : ∀ i j page, a.src.pages.get? i = some page → a.src.pages.get? j = some page → i = j)
    (separate : ∀ x i page off, a.src.pages.get? i = some page →
      Memory.location (Memory.space a.caller.mem) x ≠ some (page,off)) : AllInjective o.store :=
  mmapTimerInjective {r with noTimer := True.intro} post inj unique separate

end ProvableZdr.Llama2c.ReadCheckpoint
