import ProvableZdr.Llama2c.Launch.Basic

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUserPrelude LinuxUserProofs.VM Spec Spec.Llama2c Composition

/-- Physical descriptor lookup, including access flags and the shared open description. -/
theorem launchDescriptors (l : Launch) :
    descriptorFile? l.initial l.tid 0 = some (pipeFile l.ports.source 0) ∧
    descriptorFile? l.initial l.tid 1 = some (pipeFile l.ports.sink 1) ∧
    descriptorFile? l.initial l.tid 2 = some (pipeFile l.ports.sink 1) := by
  obtain ⟨r, w, desc⟩ := l.ok.fds
  obtain ⟨t, tab, ht, htab, view, _⟩ := l.ok.descriptorView
  obtain ⟨p, ch, _, _, loaded⟩ := l.ok.loaded
  have files : l.initial.external.openFiles = (Loader.closeOnExec l.launch.inherited).2 := by
    obtain ⟨_, built⟩ := load_eq_build p input l.launch ch l.tid loaded
    rw [built]
    rfl
  let kept := (Loader.closeOnExec l.launch.inherited).1.descriptors
  have index {fd : DescriptorNumber} {e : DescriptorEntry}
      (mem : (fd,e) ∈ kept.toList) :
      kept.get? fd = some e ∧ tab.descriptors.get? fd = some e := by
    constructor <;> rw [Std.TreeMap.get?_eq_getElem?, ← Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    · exact mem
    · exact view ▸ mem
  have a := index (fd := 0) (e := ⟨r,false⟩) (by simp [kept, desc])
  have b := index (fd := 1) (e := ⟨w,false⟩) (by simp [kept, desc])
  have c := index (fd := 2) (e := ⟨w,false⟩) (by simp [kept, desc])
  have src := l.ok.inputFd
  have dst := l.ok.outputFd
  change (kept.get? 0).bind _ = _ at src
  change (kept.get? 1).bind _ = _ at dst
  rw [a.1] at src
  rw [b.1] at dst
  simp only [descriptorFile?, ht, htab, files, Option.bind_some, Bind.bind, a.2, b.2, c.2]
  exact ⟨src, dst, dst⟩

/-- An accepted reply itself counts as productive on the composition's clock, including EOF
and ordinary errno returns. Its witness is the single reply decision. -/
theorem advance_of_reply {s t : KernelState} {answers events}
    (step : LinuxUser.Engine.step P s (.reply answers) = .next t events) : Advance s := by
  refine ⟨[.reply answers], ?_⟩
  cases hx : (Ladder.exitStatus? events).isSome <;> simp [Ladder.trace, step, hx, Ladder.productive]

end ProvableZdr.Llama2c.Pipe
