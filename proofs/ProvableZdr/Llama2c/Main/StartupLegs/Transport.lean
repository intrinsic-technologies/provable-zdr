import ProvableZdr.Llama2c.Main.StartupLegs.Facts
import ProvableZdr.Llama2c.ReadCheckpoint.LaunchPages
import ProvableZdr.Llama2c.ReadCheckpoint.SingleSpace

/-! # Launch facts for the parsed cut, and their transport through crt and argv

The launch sources of C's `ParsedSlot.inodesUnmapped` and `ParsedSlot.singleSpace`, plus the
rodata/GOT image facts of `StdioInv`. Each one is carried across a store (`KeptBytes`), a phase
change, and a clear-child-TID update. These are the three kernel effects of an instruction step and
of the two TLS syscalls on the startup and parser path. -/

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c Mallocng
open ProvableZdr.Llama2c.ReadCheckpoint (InodesUnmapped SingleSpaceId)

/-! ## At launch -/

theorem inodesUnmappedAtLaunch (l : Launch) : InodesUnmapped l.initial.external :=
  InodesUnmapped.of_loaded l.ok.loaded

theorem singleSpaceAtLaunch (l : Launch) : SingleSpaceId l.initial.external :=
  SingleSpaceId.atLaunch (startupLaunch l).loaded

/-! ## Same address space and backing store -/

/-- A byte read depends only on the selected address space and the backing store. -/
theorem memByte_of_mem {m k : KernelData} (sel : k.currentSpace? = m.currentSpace?)
    (back : k.backing = m.backing) (a : BitVec 64) : memByte k a = memByte m a := by
  unfold memByte
  simp only [X86.Machine.PhysicalMemory.read, Machine.Platform.readByte, sel, back]

theorem memLoad_of_mem {m k : KernelData} (sel : k.currentSpace? = m.currentSpace?)
    (back : k.backing = m.backing) (a : BitVec 64) (n : Nat) : memLoad k a n = memLoad m a n := by
  simp only [memLoad, memByte_of_mem sel back]

/-- The rodata image depends only on the selected address space and the backing store. -/
theorem RodataAtLaunch.of_mem {m k : KernelData} (h : RodataAtLaunch m)
    (sel : k.currentSpace? = m.currentSpace?) (back : k.backing = m.backing) : RodataAtLaunch k := by
  have space : LinuxUserProofs.Memory.space k = LinuxUserProofs.Memory.space m := by
    unfold LinuxUserProofs.Memory.space; rw [sel]
  refine ⟨fun a n lo hi => ?_, fun a lo hi => (memByte_of_mem sel back a).trans (h.byte a lo hi),
    h.inj.of_space space⟩
  have r := h.access a n lo hi
  exact ⟨r.1, Llama2c.Accessible.of_space' space r.2⟩

theorem InodesUnmapped.of_mem {m k : KernelData} (h : InodesUnmapped m)
    (sel : k.currentSpace? = m.currentSpace?) (fs : k.fileSystem = m.fileSystem) : InodesUnmapped k :=
  h.of_view (by unfold LinuxUserProofs.Memory.space; rw [sel]) fs

/-! ## The three kernel effects on the startup and parser path -/

/-- A phase change of the current task keeps the selected space, the backing store, the file
    system and the space table. -/
theorem phase_mem {k k' : KernelData} {t : Tid} (p : PhaseChanged k k' t) (cur : k.current = some t) :
    k'.currentSpace? = k.currentSpace? ∧ k'.backing = k.backing ∧ k'.fileSystem = k.fileSystem := by
  have m := p.memory cur
  obtain ⟨_, _, _, _, _, rfl⟩ := p
  exact ⟨m.1, m.2, rfl⟩

theorem clearTid_mem {k k' : KernelData} {t : Tid} {ptr} (c : ClearChildTidSet k k' t ptr)
    (cur : k.current = some t) :
    k'.currentSpace? = k.currentSpace? ∧ k'.backing = k.backing ∧ k'.fileSystem = k.fileSystem := by
  obtain ⟨task, found, rfl⟩ := c
  exact ⟨currentSpace_setTask k t task _ cur found rfl, rfl, rfl⟩

theorem kept_mem {k k' : KernelData} {W} (fr : Llama2c.KeptBytes k k' W) :
    k'.currentSpace? = k.currentSpace? ∧ k'.fileSystem = k.fileSystem := by
  obtain ⟨b, rfl⟩ := fr.eq
  exact ⟨rfl, rfl⟩

/-- A store frame keeps the single address space. -/
theorem singleSpace_kept {k k' : KernelData} {W} (h : SingleSpaceId k) (fr : Llama2c.KeptBytes k k' W) :
    SingleSpaceId k' := SingleSpaceId.kept h fr

/-- A task update in the same address space keeps the single address space. -/
theorem singleSpace_setTask {k : KernelData} {t : Tid} {task next : Task} (h : SingleSpaceId k)
    (cur : k.current = some t) (found : k.task? t = some task) (space : next.space = task.space) :
    SingleSpaceId (k.setTask t next) := by
  obtain ⟨u, now, every⟩ := h
  have was : k.currentTask? = some task := by simp [KernelData.currentTask?, cur, found]
  obtain rfl := Option.some.inj (now.symm.trans was)
  refine ⟨next, by simp [KernelData.currentTask?, cur, task?_setTask], fun sid sp hs => ?_⟩
  rw [space]
  exact every sid sp hs

/-- The fdopen GOT word and rodata survive a store frame whose writes miss both. -/
theorem image_after_writes {m k : KernelData} {W} (rodata : RodataAtLaunch m)
    (got : memLoad m 0x416fd8 64 = 0x40ef2c) (frame : Llama2c.KeptBytes m k W)
    (separated : ∀ w ∈ W, w.1.toNat + w.2 ≤ LinuxUserProofs.Memory.userLimit ∧
      Llama2c.NumDisjoint (0x413000, 0x2de8) w ∧ Llama2c.NumDisjoint (0x416fd8, 8) w) :
    RodataAtLaunch k ∧ memLoad k 0x416fd8 64 = 0x40ef2c := by
  refine ⟨⟨fun a n lo hi => frame.readable (rodata.access a n lo hi), ?_,
    rodata.inj.of_space frame.space⟩, ?_⟩
  · intro a lo hi
    apply Eq.trans _ (rodata.byte a lo hi)
    apply frame.bytes a (Nat.lt_of_lt_of_le hi (by decide))
    intro w hw
    obtain ⟨bound, disjoint, _⟩ := separated w hw
    apply rodata.inj.apart (by change a.toNat + 1 ≤ 0x800000000000; omega) bound
    rcases disjoint with left | right
    · left
      change 0x413000 + 0x2de8 ≤ w.1.toNat at left
      change a.toNat + 1 ≤ w.1.toNat
      omega
    · right
      change w.1.toNat + w.2 ≤ 0x413000 at right
      exact Nat.le_trans right lo
  · exact (frame.load_disj rodata.inj (by decide)
      (fun w hw => ⟨(separated w hw).1, (separated w hw).2.2⟩)).trans got

end ProvableZdr.Llama2c.Composition.Concrete
