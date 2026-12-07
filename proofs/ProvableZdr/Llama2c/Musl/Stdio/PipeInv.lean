import ProvableZdr.Llama2c.Musl.Stdio.LaunchImage
import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Pipe.LaunchPorts

namespace ProvableZdr.Llama2c.Musl.Stdio

open X86Proofs LinuxUser LinuxUserProofs LinuxUserPrelude ProvableZdr.Llama2c.Composition LaunchImage

/-- The bytes in musl's half-open stdin read window, including the null empty window. -/
structure BufferedBytes (m : KernelData) (xs : List UInt8) : Prop where
  extent : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length
  readable : xs ≠ [] → Readable m (field m stdin 8 64) xs.length
  bytes : ∀ i (hi : i < xs.length),
    memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 = xs[i].toBitVec

def PipeInputWindow (l : Launch) (s : KernelState) (remaining : List UInt8) : Prop :=
  ∃ buffered, BufferedBytes s.external buffered ∧
    buffered ++ Spec.Llama2c.pipeBytes s l.ports.source = remaining

def StdinWindow (l : Launch) (s : KernelState) : Prop :=
  ∃ n, PipeInputWindow l s ((Spec.Llama2c.stdin l.sys l.user).drop n)

/-- The two output descriptors share the initially empty sink. -/
def pipeWritten (l : Launch) (s : KernelState) : Nat :=
  (Spec.Llama2c.pipeBytes s l.ports.sink).length

structure PipeStdioInv (l : Launch) (owns : KernelData → Ptr → Nat → Prop)
    (files : List OpenFileSlot) (state : KernelState) : Prop where
  staticIn : FileRep state.external stdin .stdin
  staticOut : FileRep state.external stdout .stdout
  staticErr : FileRep state.external stderr .stderr
  references : ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
      (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (Ptr × Ptr)),
    Readable state.external pair.1 8 ∧ memLoad state.external pair.1 64 = pair.2
  pipes : PipeFrame l state
  stderrLbf : field state.external stderr 144 32 = 0xffffffff
  noThreads : Readable state.external 0x417361 1 ∧ memLoad state.external 0x417361 8 = 0
  needLocks : Readable state.external 0x417363 1 ∧ memLoad state.external 0x417363 8 = 0
  listLock : Readable state.external 0x4177b8 4 ∧ memLoad state.external 0x4177b8 32 = 0
  listHead : Readable state.external 0x4177c0 8 ∧ Writable Img.code state.external 0x4177c0 8
  links : Linked state.external 0 (memLoad state.external 0x4177c0 64) files
  distinct : (files.map (·.ptr)).Nodup
  kinds : (files.map (·.kind)).Nodup
  two : files.length ≤ 2
  heapFiles : ∀ f ∈ files, (f.kind = .checkpoint ∨ f.kind = .tokenizer) ∧
    owns state.external f.ptr allocationBytes ∧ FileRep state.external f.ptr f.kind ∧
    DescriptorIs state.external f.kind.fd (OpenTarget.file (if f.kind = .checkpoint then l.ports.model else l.ports.tokenizer))
  slotsApart : ∀ f ∈ files, ∀ g ∈ files, f.ptr ≠ g.ptr →
    Apart state.external f.ptr allocationBytes g.ptr allocationBytes
  staticApart : ∀ f ∈ files, ∀ r ∈ ([(stdin, fileBytes), (stdout, fileBytes), (stderr, fileBytes),
    (0x4177c8, 8), (0x4177e0, 1032), (0x417c00, 1032)] : List (Ptr × Nat)),
    Apart state.external f.ptr allocationBytes r.1 r.2
  input : StdinWindow l state
  budget : CutCharge l state

theorem PipeStdioInv.output_bound {l owns files state} (h : PipeStdioInv l owns files state) :
    pipeWritten l state + pending state.external stdout + pending state.external stderr ≤
      Spec.Llama2c.outMax := h.budget

/-- Admit the request decoded at the pending syscall. Its short-write proof
    belongs to that request, and quietness belongs to the reached kernel. -/
theorem PipeStdioInv.pipeRow {l owns files state} (h : PipeStdioInv l owns files state)
    (device : PipeDevice l) (safe : Spec.Llama2c.Safe l.initial state l.tid l.ports)
    (quiet : PipeQuiet state)
    (site : ∀ e, PendingPipe l state e → Nonempty (PipeRequest l state e)) :
    PipeRow l state := PipeRow.ofDevice device h.pipes safe quiet site

namespace PipeStdioInv

set_option maxHeartbeats 600000 in
private theorem static_file {k : KernelData} (data : DataAtLaunch k) (p : Ptr) (kind : FileKind)
    (slot : (p = stdin ∧ kind = .stdin) ∨ (p = stdout ∧ kind = .stdout) ∨
      (p = stderr ∧ kind = .stderr)) : FileRep k p kind := by
  rcases slot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor
  all_goals try (intro h; cases h <;> exact (data.load 0x4170b0 32 (by decide) (by decide)).trans (by decide +kernel))
  all_goals first
    | exact (data.access _ _ (by decide) (by decide)).1
    | exact (data.access _ _ (by decide) (by decide)).2
    | (simp (disch := decide) only [Callbacks, ReadBounds, WriteBounds, field, data.load] <;> decide +kernel)
    | decide +kernel

private theorem launchReferences {k : KernelData} (data : DataAtLaunch k) :
    ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
      (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (Ptr × Ptr)),
    Readable k pair.1 8 ∧ memLoad k pair.1 64 = pair.2 := by
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(data.access _ _ (by decide) (by decide)).1,
      (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩

theorem atLaunch (l : Launch) (owns : KernelData → Ptr → Nat → Prop) :
    PipeStdioInv l owns [] l.initial := by
  have data := dataAtLaunch l.ok.loaded
  obtain ⟨_, _, _, _, source, _⟩ := l.ok.queues
  refine {
    staticIn := static_file data _ _ (.inl ⟨rfl, rfl⟩)
    staticOut := static_file data _ _ (.inr (.inl ⟨rfl, rfl⟩))
    staticErr := static_file data _ _ (.inr (.inr ⟨rfl, rfl⟩))
    references := launchReferences data, pipes := initialPipeFrame l, stderrLbf := ?_
    noThreads := ?_, needLocks := ?_, listLock := ?_, listHead := data.access _ _ (by decide) (by decide)
    links := ?_, distinct := .nil, kinds := .nil, two := by decide
    heapFiles := by simp, slotsApart := by simp, staticApart := by simp
    input := ?_, budget := initialCutCharge l ?_ ?_ }
  · exact (data.load 0x4170b0 32 (by decide) (by decide)).trans (by decide +kernel)
  · exact ⟨(data.access _ _ (by decide) (by decide)).1,
      (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩
  · exact ⟨(data.access _ _ (by decide) (by decide)).1,
      (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩
  · exact ⟨(data.access _ _ (by decide) (by decide)).1,
      (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩
  · exact (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)
  · refine ⟨0, [], ⟨?_, by simp, by simp⟩, by simpa using source⟩
    simp (disch := decide) only [field, data.load]
    decide +kernel
  all_goals
    simp (disch := decide) only [stdoutPending, stderrPending, filePending, data.load]
    decide +kernel

end PipeStdioInv
end ProvableZdr.Llama2c.Musl.Stdio
