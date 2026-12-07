import ProvableZdr.Llama2c.Game.Legs
import ProvableZdr.Llama2c.Launch.Regions
import LinuxUserProofs.VM.Launch

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserPrelude LinuxUserProofs.VM ProvableZdr.Spec ProvableZdr.Spec.Llama2c

theorem engineEntry : EntryOf Gate.engineElf Cut.elf.pc = true := by decide +kernel

/-- The engine has no `PT_INTERP` (`engineEntry`), so the loader opens no interpreter for it. -/
theorem engineStatic {p : LinuxUser.Loader.Executable} (read : readExecutable Gate.engineElf = .ok p) :
    p.interpreterHeader = none := by
  have entry := engineEntry
  simp only [EntryOf, read, Bool.and_eq_true] at entry
  exact Option.isNone_iff_eq_none.mp entry.1.2

private theorem mapped (l : Launch) : MappedOnly l.initial l.initial l.tid l.ports.model := by
  obtain ⟨p, ch, _, _, loaded⟩ := l.ok.loaded
  intro t sp task space
  refine ⟨?_, fun a m hm hx => ⟨t, sp, m, task, space, hm, hx⟩⟩
  intro first r page hr file
  obtain ⟨interpreter, built⟩ := load_eq_build p input l.launch ch l.tid loaded
  rw [built] at space
  change ((∅ : Std.TreeMap AddressSpaceId AddressSpace compare).insert ⟨0⟩
    (Loader.image p input l.launch ch interpreter).space).get? t.space = some sp at space
  rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at space
  split at space
  · cases space
    rw [Std.TreeMap.get?_eq_getElem?] at hr
    rcases Launch.Regions.image p input l.launch ch interpreter hr with h | h <;> rw [h] at file <;> cases file
  · simp at space

/-- Initial descriptor targets after close-on-exec, with stdout and stderr sharing the sink. -/
def InitialFds (l : Launch) : Prop :=
  ∀ fd f, descriptorFile? l.initial l.tid fd = some f →
    (fd = 0 ∧ f.target = .pipe l.ports.source) ∨
    ((fd = 1 ∨ fd = 2) ∧ f.target = .pipe l.ports.sink)

theorem initialFds (l : Launch) : InitialFds l := by
  obtain ⟨r, w, desc⟩ := l.ok.fds
  obtain ⟨task, tab, ht, htab, view, _⟩ := l.ok.descriptorView
  obtain ⟨p, ch, _, _, loaded⟩ := l.ok.loaded
  have files : l.initial.external.openFiles = (Loader.closeOnExec l.launch.inherited).2 := by
    obtain ⟨_, built⟩ := load_eq_build p input l.launch ch l.tid loaded
    rw [built]
    rfl
  let table := (Loader.closeOnExec l.launch.inherited).1.descriptors
  have get0 : table.get? 0 = some ⟨r, false⟩ := by
    rw [Std.TreeMap.get?_eq_getElem?, ← Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    simp [table, desc]
  have get1 : table.get? 1 = some ⟨w, false⟩ := by
    rw [Std.TreeMap.get?_eq_getElem?, ← Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    simp [table, desc]
  have inputFile := l.ok.inputFd
  have outputFile := l.ok.outputFd
  change (table.get? 0).bind _ = _ at inputFile
  change (table.get? 1).bind _ = _ at outputFile
  rw [get0] at inputFile
  rw [get1] at outputFile
  intro fd f hf
  simp only [descriptorFile?, ht, htab, Option.bind_some, Bind.bind, files] at hf
  cases hget : tab.descriptors.get? fd with
  | none => rw [hget] at hf; cases hf
  | some e =>
    have mem : (fd, e) ∈ tab.descriptors.toList :=
      Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr ((Std.TreeMap.get?_eq_getElem? ..) ▸ hget)
    rw [view, desc] at mem
    rcases List.mem_cons.mp mem with first | rest
    · cases first
      simp only [hget, Option.bind_some] at hf
      have eq := Option.some.inj (hf.symm.trans inputFile)
      exact .inl ⟨rfl, congrArg OpenFile.target eq⟩
    · rcases List.mem_cons.mp rest with second | third
      · cases second
        simp only [hget, Option.bind_some] at hf
        exact .inr ⟨.inl rfl, congrArg OpenFile.target (Option.some.inj (hf.symm.trans outputFile))⟩
      · have last := List.mem_singleton.mp third
        cases last
        simp only [hget, Option.bind_some] at hf
        exact .inr ⟨.inr rfl, congrArg OpenFile.target (Option.some.inj (hf.symm.trans outputFile))⟩

theorem initialAt (l : Launch) (fds : InitialFds l) : At l .elf l.initial := by
  obtain ⟨current, only, _, t, found, user, _, _, filters, _⟩ := launchFile_task l.ok.loaded
  obtain ⟨_, _, _, _, _, rip⟩ := loadedWith_build l.ok.loaded engineEntry
  refine ⟨⟨⟨[], rfl, rfl⟩, current, ⟨t, found, user⟩, rip⟩, rfl, ?_⟩
  refine ⟨?_, ⟨rfl, fun _ _ _ _ => rfl⟩, ?_, mapped l, ?_, ?_⟩
  · intro id u hu
    obtain rfl := only id u hu
    obtain rfl := Option.some.inj (found.symm.trans hu)
    exact ⟨filters, fun _ _ => by rw [user]; simp, fun _ _ => by rw [user]; simp⟩
  · intro fd f hf
    exact (fds fd f hf).elim Or.inl (fun h => .inr (.inl h))
  · intro tty
    unfold ttyWritten
    cases l.initial.external.tty? tty <;> simp
  · obtain ⟨_, out, _, _, _, _, hout, buffers, _, _⟩ := l.ok.queues
    simp [pipeBytes, hout, buffers]

end ProvableZdr.Llama2c.Composition
