import ProvableZdr.Llama2c.Musl.Stdio.Heap
import ProvableZdr.Llama2c.MapWeights.TimerFrame

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio

/-- The reader uses static descriptions and the armed subset of the global table. -/
structure ReaderFiles (m next : KernelData) : Prop where
  static : ∀ (id : OpenFileId) (opened : OpenFile), m.openFiles.openFiles.get? id = some opened → StaticTarget opened.target →
    next.openFiles.openFiles.get? id = some opened
  armed : ∀ (id : OpenFileId) (opened : OpenFile), (armedTimers next)[id]? = some opened → (armedTimers m)[id]? = some opened
  count : armedCount next ≤ armedCount m

theorem ReaderFiles.same {m next : KernelData} (same : next.openFiles = m.openFiles) : ReaderFiles m next := by
  refine ⟨fun _ _ found _ => same ▸ found, ?_, ?_⟩
  · unfold armedTimers; rw [same]; exact fun _ _ h => h
  · unfold armedCount armedTimers; rw [same]; exact Nat.le_refl _

theorem ReaderFiles.trans {a b c} (h : ReaderFiles a b) (k : ReaderFiles b c) : ReaderFiles a c :=
  ⟨fun id f found st => k.static id f (h.static id f found st) st,
    fun id f found => h.armed id f (k.armed id f found), Nat.le_trans k.count h.count⟩

/-- The reader's current process, fd table, file descriptions, tty queues
    and filesystem survive the mapper's stores and quiet allocator calls. -/
structure ReaderKernel (m next : KernelData) : Prop where
  current : next.current=m.current
  process : next.currentProcess?=m.currentProcess?
  fileTable : next.currentFileTable?=m.currentFileTable?
  descriptions : ReaderFiles m next
  ttys : next.ttys=m.ttys
  files : next.fileSystem=m.fileSystem

theorem ReaderKernel.kept {m next W} (h : KeptBytes m next W) : ReaderKernel m next := by
  obtain ⟨b,rfl⟩ := h.eq
  exact ⟨rfl,rfl,rfl,.same rfl,rfl,rfl⟩

theorem ReaderKernel.heap {c o H depth request} (post : HeapPost c o H depth request) :
    ReaderKernel c.call.mem o.store := by
  have frame := TimerFrame.of_heap post.frame.kernel
  exact ⟨post.frame.current, post.frame.kernel.currentProcess, post.frame.currentFileTable,
    ⟨fun _ _ found st => post.frame.kernel.openFile_static found st,
      fun _ _ found => frame.armedAtEntry found, frame.count⟩, post.frame.ttys, post.frame.fileSystem⟩

theorem ReaderKernel.trans {a b c} (h : ReaderKernel a b) (k : ReaderKernel b c) : ReaderKernel a c :=
  ⟨k.current.trans h.current,k.process.trans h.process,k.fileTable.trans h.fileTable,
    h.descriptions.trans k.descriptions,k.ttys.trans h.ttys,k.files.trans h.files⟩

theorem ReaderKernel.quiet {m next} (h : ReaderKernel m next) (q : NoArmedTimer m) : NoArmedTimer next := by
  apply noArmedTimer_of_armedCount
  exact Nat.eq_zero_of_le_zero ((armedCount_eq_zero q) ▸ h.descriptions.count)

theorem ReaderKernel.tableQuiet {m next} (h : ReaderKernel m next) (q : TableQuiet m) : TableQuiet next := by
  intro tab selected fd entry member
  have absent := q tab (h.fileTable ▸ selected) fd entry member
  cases found : (armedTimers next)[entry.openFileId]? with
  | none => rfl
  | some f => rw [h.descriptions.armed _ _ found] at absent; contradiction

theorem ReaderKernel.descriptor {m next fd target} (h : ReaderKernel m next) (st : StaticTarget target)
    (d : DescriptorIs m fd target) : DescriptorIs next fd target := by
  obtain ⟨tab,entry,opened,table,member,found,dest⟩ := d
  exact ⟨tab,entry,opened,h.fileTable.trans table,member,h.descriptions.static _ _ found (dest ▸ st),dest⟩

end ProvableZdr.Llama2c.MapWeights
