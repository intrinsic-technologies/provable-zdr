import ProvableZdr.Llama2c.Musl.Stdio.FopenRoom
import ProvableZdr.Linux.LoaderState

/-!
# `open`'s kernel room across the wrapper's phase change and stack stores

`openSpec.post` describes the state at the `open` syscall only as a task phase change and a new
backing (`CallsKeptApart`); it does not give `PhaseChanged` (its `heldWait` conditions). These
lemmas carry `OpenEntry.KernelRoom` across a raw `setTask` and a backing change that keeps the
path word.
-/

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ProvableZdr.Llama2c.Musl.Stdio

theorem kernelSetTask {a : KernelData} {tid : Tid} {t : Task} {ptr : Ptr} {token : Bool} (p : Task.Phase)
    (h : OpenEntry.KernelRoom a ptr token) (cur : a.current = some tid) (found : a.task? tid = some t) :
    Nonempty (OpenEntry.KernelRoom (a.setTask tid {t with phase := p}) ptr token) := by
  have old : a.currentTask? = some t := by simp [KernelData.currentTask?, cur, found]
  have updated : (a.setTask tid {t with phase := p}).currentTask? = some {t with phase := p} := by
    simp [KernelData.currentTask?, cur, task?_setTask]
  have sel : (a.setTask tid {t with phase := p}).currentSpace? = a.currentSpace? := by
    simp only [KernelData.currentSpace?, updated, old]; rfl
  have tbl : (a.setTask tid {t with phase := p}).currentFileTable? = a.currentFileTable? := by
    simp only [KernelData.currentFileTable?, updated, old]; rfl
  have process : (a.setTask tid {t with phase := p}).currentProcess? = a.currentProcess? := by
    rw [KernelData.currentProcess?, updated, KernelData.currentProcess?, old]; rfl
  have cwd : (a.setTask tid {t with phase := p}).currentFsContext? = a.currentFsContext? := by
    rw [KernelData.currentFsContext?, updated, KernelData.currentFsContext?, old]; rfl
  have avail : OpenLookup.Available (a.setTask tid {t with phase := p}) (if token then 4 else 3) :=
    fun tab found' => h.available tab (tbl.symm.trans found')
  have nk : NoKvm (a.setTask tid {t with phase := p}) := ⟨h.noKvm.files, h.noKvm.vms⟩
  obtain rfl := Option.some.inj (h.current.symm.trans old)
  exact ⟨⟨_, h.proc, h.limit, h.space, h.table, h.ctx, updated, process.trans h.process, h.descriptorLimit,
    sel.trans h.selected, tbl.trans h.descriptors, cwd.trans h.cwd, h.mapped, nk, h.path, avail⟩⟩

/-- At every admitted launch the raw fd 3 is free and fds 0–2 are occupied. -/
theorem launchFdTable {elf initial tid launch input body sys user tty ckpt tok}
    (h : Spec.Llama2c.L2LaunchFor elf initial tid launch input body sys user tty ckpt tok) :
    OpenLookup.Available initial.external 3 := by
  intro table selected
  obtain ⟨prog, choice, _, _, loaded⟩ := h.loaded
  -- The launch's table does not depend on the interpreter the loader opens.
  obtain ⟨interp, rfl⟩ := load_ok_build loaded
  have built : (Loader.build Spec.P prog input launch choice tid interp).external.currentFileTable? =
      some (Loader.closeOnExec launch.inherited).1 := by
    simp [Loader.build, LinuxUser.Machine.ThreadContext.installUser, LinuxUser.Machine.ThreadContext.install,
      LinuxUser.Machine.initialState,
      KernelData.setTask, KernelData.currentFileTable?, KernelData.currentTask?, KernelData.task?,
      KernelData.fileTable?]
    rfl
  obtain rfl := Option.some.inj (selected.symm.trans built)
  refine ⟨?_, ?_⟩
  · cases slot : (Loader.closeOnExec launch.inherited).1.descriptors.get? 3 with
    | none => rfl
    | some e =>
      exact ((by decide : 3 ∉ LinuxUserPrelude.standardDescriptors) (h.only012 3 (by rw [slot]; rfl))).elim
  · intro i hi
    have member : i ∈ LinuxUserPrelude.standardDescriptors := by
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl | rfl | rfl <;> decide
    obtain ⟨file, shared⟩ := h.oneDescription
    obtain ⟨entry, slot, _⟩ := Linux.keptFile?_some (shared i member)
    rw [slot]; rfl

/-- At the first checkpoint open the selected table retains the launch descriptors. -/
theorem kernelRoomFromLaunchTable {initial : KernelState} {k : KernelData} {ptr task proc limit space table ctx}
    {elf tid launch input body sys user tty ckpt tok}
    (h : Spec.Llama2c.L2LaunchFor elf initial tid launch input body sys user tty ckpt tok)
    (sameTable : k.currentFileTable?=initial.external.currentFileTable?)
    (current : k.currentTask?=some task) (process : k.currentProcess?=some proc)
    (bound : (Syscalls.Files.Open.nofileLimit proc).toOption=some limit) (selected : k.currentSpace?=some space)
    (descriptors : k.currentFileTable?=some table) (cwd : k.currentFsContext?=some ctx)
    (mapped : k.hostFacts.fileIdentitiesMapped=.known true) (noKvm : NoKvm k) (path : OpenLookup.PathWord space k.backing ptr false) :
    Nonempty (OpenEntry.KernelRoom k ptr false) :=
  ⟨⟨task,proc,limit,space,table,ctx,current,process,bound,selected,descriptors,cwd,mapped,noKvm,path,
    fun tab found => launchFdTable h tab (sameTable.symm.trans found)⟩⟩

/-- A new backing that keeps the path word. -/
theorem kernelBacking {a : KernelData} {ptr : Ptr} {token : Bool} (b : BackingStore)
    (h : OpenEntry.KernelRoom a ptr token) (path : OpenLookup.PathWord h.space b ptr token) :
    Nonempty (OpenEntry.KernelRoom {a with backing := b} ptr token) :=
  ⟨⟨h.task, h.proc, h.limit, h.space, h.table, h.ctx, h.current, h.process, h.descriptorLimit, h.selected,
    h.descriptors, h.cwd, h.mapped, ⟨h.noKvm.files, h.noKvm.vms⟩, path, h.available⟩⟩

end ProvableZdr.Llama2c.ReadCheckpoint
