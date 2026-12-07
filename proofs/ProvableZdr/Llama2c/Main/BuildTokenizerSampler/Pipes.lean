import ProvableZdr.Llama2c.Pipe.Site
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Backing

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open LinuxUser LinuxUserPrelude X86Proofs Spec.Llama2c Composition

/-- Straight-line main code keeps the descriptor identities, reader/writer
counts and the actual packed queues in the two launch pipes. -/
theorem pipeFrameBacking {l : Launch} {s z : KernelState} (before : PipeFrame l s)
    (store : z.external = {s.external with backing := z.external.backing}) : PipeFrame l z := by
  have file (fd : DescriptorNumber) : descriptorFile? z l.tid fd = descriptorFile? s l.tid fd := by
    unfold descriptorFile?
    rw [store]
    rfl
  have ident (fd : DescriptorNumber) : descriptionId? z l.tid fd = descriptionId? s l.tid fd := by
    unfold descriptionId?
    rw [store]
    rfl
  refine ⟨(file _).trans before.stdin, (file _).trans before.stdout, (file _).trans before.stderr,
    fun fd member => (ident fd).trans (before.identities fd member), ?_, ?_, ?_, ?_⟩
  all_goals rw [store]
  · exact before.source
  · exact before.closed
  · exact before.sink
  · exact before.reader

/-- Queue length and the four concrete FILE cursor words determine the whole
output charge. These are the only user-memory observations of that charge. -/
theorem cutChargeBacking {l : Launch} {s z : KernelState} (before : CutCharge l s)
    (store : z.external = {s.external with backing := z.external.backing})
    (cursors : ∀ file ∈ ([0x417220,0x417020] : List (BitVec 64)), ∀ off ∈ ([40,56] : List (BitVec 64)),
      memLoad z.external (file+off) 64 = memLoad s.external (file+off) 64) : CutCharge l z := by
  have sink : pipeBytes z l.ports.sink = pipeBytes s l.ports.sink := by unfold pipeBytes; rw [store]; rfl
  simp only [CutCharge, stdoutPending, stderrPending, filePending, sink,
    cursors 0x417220 (by decide) 40 (by decide), cursors 0x417220 (by decide) 56 (by decide),
    cursors 0x417020 (by decide) 40 (by decide), cursors 0x417020 (by decide) 56 (by decide)]
  exact before

/-- An ordinary running instruction has no pending request on either pipe. -/
theorem pipeRowRunning {l : Launch} {s : KernelState} (frame : PipeFrame l s)
    (active : ∃ t, s.external.task? l.tid = some t ∧ t.phase = .user) : PipeRow l s := by
  refine ⟨frame, ?_⟩
  rintro e ⟨_, ⟨t, found, pending⟩, _⟩
  obtain ⟨u, actual, user⟩ := active
  cases Option.some.inj (found.symm.trans actual)
  simp [user] at pending

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
