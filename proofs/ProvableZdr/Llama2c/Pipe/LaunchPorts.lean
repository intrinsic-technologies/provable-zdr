import ProvableZdr.Llama2c.Pipe.Launch

namespace ProvableZdr.Llama2c.Composition

open LinuxUser ProvableZdr.Spec ProvableZdr.Spec.Llama2c

theorem initialPipeFrame (l : Launch) : PipeFrame l l.initial := by
  obtain ⟨i, o, err⟩ := Llama2c.Pipe.launchDescriptors l
  obtain ⟨src, sink, source, _, _, closed, found, empty, _, reader⟩ := l.ok.queues
  exact ⟨i, o, err, fun _ _ => rfl, ⟨src, source⟩, closed, ⟨sink, found, Llama2c.Pipe.packed_empty empty⟩, reader⟩

theorem initialCutCharge (l : Launch) (stdout : stdoutPending l.initial = 0) (stderr : stderrPending l.initial = 0) :
    CutCharge l l.initial := by
  obtain ⟨_, sink, _, _, _, _, found, empty, _, _⟩ := l.ok.queues
  simp [CutCharge, pipeBytes, found, empty, stdout, stderr]

end ProvableZdr.Llama2c.Composition
