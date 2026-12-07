import ProvableZdr.Llama2c.Musl.Stdio.Launch
import ProvableZdr.Llama2c.Musl.Stdio.LaunchImage

/-! Initialization of the stable musl FILE representation at the entry instruction. -/
namespace ProvableZdr.Llama2c.Musl.Stdio

open X86Proofs LinuxUser LinuxUserProofs LinuxUserPrelude Spec.Llama2c LaunchImage

/-- The linked FILE initializer stores -1 in stderr's lbf word at 0x4170b0. -/
theorem stderrLbfAtLaunch {k : KernelData} (data : DataAtLaunch k) :
    field k stderr 144 32 = 0xffffffff :=
  (data.load 0x4170b0 32 (by decide) (by decide)).trans (by decide +kernel)

set_option maxHeartbeats 600000 in
private theorem static_file {k : KernelData} (data : DataAtLaunch k) (p : Ptr) (kind : FileKind)
    (slot : (p = stdin ∧ kind = .stdin) ∨ (p = stdout ∧ kind = .stdout) ∨
      (p = stderr ∧ kind = .stderr)) : FileRep k p kind := by
  rcases slot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor
  case stderrLbf => exact fun e => nomatch e
  case stderrLbf => exact fun e => nomatch e
  case stderrLbf => exact fun _ => stderrLbfAtLaunch data
  all_goals first
    | exact (data.access _ _ (by decide) (by decide)).1
    | exact (data.access _ _ (by decide) (by decide)).2
    | (simp (disch := decide) only [Callbacks, ReadBounds, WriteBounds, field, data.load] <;> decide +kernel)
    | decide +kernel

private theorem references {k : KernelData} (data : DataAtLaunch k) :
    ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
      (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (Ptr × Ptr)),
    Readable k pair.1 8 ∧ memLoad k pair.1 64 = pair.2 := by
  intro pair member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(data.access _ _ (by decide) (by decide)).1,
      (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩

/-- Initially the heap FILE list is empty, stdin is at the start of the system line,
and no output is buffered or charged. The tail following VEOF comes from the launch record. -/
theorem atLaunch {state : KernelState} {tid : Tid} {launch : Loader.Launch} {input : Loader.Input}
    {body sys user : List UInt8} {pty : TtyId} {ckpt tok : FileId}
    (h : L2LaunchFor Img.elfBytes state tid launch input body sys user pty ckpt tok)
    (owns : KernelData → Ptr → Nat → Prop) :
    ∃ tail, StdioInv ⟨state, pty, ckpt, tok, sys, user, tail⟩ owns [] (.system 0) state.external := by
  have data := dataAtLaunch h.loaded
  obtain ⟨tail, tty, found, canonical, queue⟩ := launch_queue h
  refine ⟨tail, {
    staticIn := static_file data _ _ (.inl ⟨rfl, rfl⟩)
    staticOut := static_file data _ _ (.inr (.inl ⟨rfl, rfl⟩))
    staticErr := static_file data _ _ (.inr (.inr ⟨rfl, rfl⟩))
    references := references data, staticFds := launch_staticFds h
    noThreads := ?_, needLocks := ?_, listLock := ?_, listHead := data.access _ _ (by decide) (by decide)
    links := ?_, distinct := .nil, kinds := .nil, two := by decide
    heapFiles := by simp, slotsApart := by simp, staticApart := by simp
    phaseValid := Nat.zero_le _, queue := ⟨tty, found, canonical, queue⟩
    eofFlag := ?_, eofDrained := by simp, budget := ?_ }⟩
  · exact ⟨(data.access _ _ (by decide) (by decide)).1,
      (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩
  · exact ⟨(data.access _ _ (by decide) (by decide)).1,
      (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩
  · exact ⟨(data.access _ _ (by decide) (by decide)).1,
      (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)⟩
  · exact (data.load _ _ (by decide) (by decide)).trans (by decide +kernel)
  · simp (disch := decide) only [field, data.load]
    decide +kernel
  · have zero : written ⟨state, pty, ckpt, tok, sys, user, tail⟩ state.external = 0 := by
      unfold written
      rw [found]
      simp
    rw [zero]
    simp (disch := decide) only [pending, field, data.load]
    decide +kernel

end ProvableZdr.Llama2c.Musl.Stdio
