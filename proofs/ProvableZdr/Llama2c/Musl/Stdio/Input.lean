import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c.Musl.Stdio

open LinuxUser

private theorem available_lf {tty : Tty} (canon : tty.canonical = true)
    (line : List UInt8) (tail : List Tty.Input)
    (q : tty.remainingInput = line.map Tty.Input.byte ++ .lineEnd 10 :: tail) :
    tty.availableInput? = some (line ++ [10]) := by
  simp only [Tty.availableInput?, canon, ↓reduceIte, q]
  clear q
  induction line with
  | nil => rfl
  | cons b bs ih => exact congrArg (Option.map (b :: ·)) ih

private theorem drop_line (line : List UInt8) (n : Nat) (hn : n ≤ line.length) :
    (Spec.lineEntries (line ++ [10])).drop n = (line.drop n).map Tty.Input.byte ++ [.lineEnd 10] := by
  simp only [Spec.lineEntries, List.dropLast_concat, List.map_drop]
  exact List.drop_append_of_le_length (by simpa using hn)

/-- A canonical line remains ready after any strictly partial read of that line.
At its final offset the marked LF itself is ready. VEOF remains readable as an
empty line, independently of every byte queued after it. -/
theorem InputPhase.available {s owns files phase k} (h : StdioInv s owns files phase k)
    (live : phase ≠ .eof) :
    ∃ tty bytes, k.tty? s.pty = some tty ∧ tty.availableInput? = some bytes ∧
      (bytes = [] ↔ phase = .marker) := by
  obtain ⟨tty, found, canon, q⟩ := h.queue
  have valid := h.phaseValid
  cases phase with
  | system n =>
    simp only [InputPhase.queue, drop_line _ n valid, List.append_assoc,
      List.singleton_append] at q
    exact ⟨tty, _, found, available_lf canon _ _ q, by simp⟩
  | user n =>
    simp only [InputPhase.queue, drop_line _ n valid, List.append_assoc,
      List.singleton_append] at q
    exact ⟨tty, _, found, available_lf canon _ _ q, by simp⟩
  | marker =>
    exact ⟨tty, [], found, by simp only [Tty.availableInput?, canon, ↓reduceIte, q]; rfl, by simp⟩
  | eof => exact (live rfl).elim

/-- A full read of the remaining canonical prompt consumes its terminating LF
and leaves even an immediately following VEOF for the next read. -/
theorem read_line {tty : Tty} {body : List UInt8} {tail : List Tty.Input}
    (canon : tty.canonical = true)
    (queue : tty.remainingInput = body.map Tty.Input.byte ++ .lineEnd 10 :: tail)
    {request count : Nat} (positive : request ≠ 0) (fits : body.length + 1 ≤ count) :
    let bytes := body ++ [10]
    let next := {tty with inputCursor := tty.inputCursor + bytes.length}
    tty.availableInput? = some bytes ∧ tty.readInput request count = some (bytes, next) ∧
      next.remainingInput = tail := by
  let bytes := body ++ [10]
  let entries := body.map Tty.Input.byte ++ [.lineEnd 10]
  have queued : tty.remainingInput = entries ++ tail := by simpa [entries] using queue
  have len : entries.length = bytes.length := by simp [entries,bytes]
  have enough : bytes.take count = bytes := List.take_of_length_le (by simpa [bytes] using fits)
  have mark : (tty.remainingInput.take bytes.length).getLast? = some (.lineEnd 10) := by
    rw [queued,List.take_left' len]; exact List.getLast?_concat
  have avail := available_lf canon body tail queue
  refine ⟨avail,?_,?_⟩
  · change tty.readInput request count = some (bytes,_)
    simp only [Tty.readInput,positive,↓reduceIte,show tty.availableInput? = some bytes from avail,
      Option.bind_eq_bind,Option.bind_some,enough,canon,Bool.not_true,Bool.false_eq_true,mark,Bool.false_and,Nat.add_zero]
    rfl
  · change tty.input.drop (tty.inputCursor + bytes.length) = tail
    rw [←List.drop_drop]
    change tty.remainingInput.drop bytes.length = tail
    rw [queued,List.drop_left' len]

/-- Reading the release's marker with a nonzero request consumes exactly the
marker. The model leaves the entire arbitrary suffix, including its first item. -/
theorem read_marker {tty : Tty} {tail : List Tty.Input} (canon : tty.canonical = true)
    (q : tty.remainingInput = .endOfFile :: tail) {request count : Nat} (nonzero : request ≠ 0) :
    let next := { tty with inputCursor := tty.inputCursor + 1 }
    tty.readInput request count = some ([], next) ∧ next.remainingInput = tail := by
  have available : tty.availableInput? = some [] := by
    simp only [Tty.availableInput?, canon, ↓reduceIte, q]; rfl
  constructor
  · simp [Tty.readInput, nonzero, canon, available, q]
    rfl
  · change tty.input.drop (tty.inputCursor + 1) = tail
    rw [← List.drop_drop]
    change tty.remainingInput.drop 1 = tail
    rw [q]; rfl

namespace ReadLine

/-- The public reader may refill after consuming a prefix of either prompt.
The terminal moves to the next queued line as soon as the refill copies LF. -/
inductive PromptStep (s : Session) : InputPhase → InputPhase → List UInt8 → Prop where
  | system (n : Nat) : PromptStep s (.system n) (.user 0) (s.systemLine.drop n)
  | user (n : Nat) : PromptStep s (.user n) .marker (s.userLine.drop n)

theorem PromptStep.fits {s old new body} (h : PromptStep s old new body)
    (system : Spec.Llama2c.PromptOk s.systemLine) (user : Spec.Llama2c.PromptOk s.userLine) : body.length + 1 ≤ 1024 := by
  have sys := system.1
  have usr := user.1
  change s.systemLine.length ≤ 510 at sys
  change s.userLine.length ≤ 510 at usr
  cases h <;> simp only [List.length_drop] <;> omega

theorem PromptStep.nextQueue {s old new body} (h : PromptStep s old new body)
    (valid : old.valid s.systemLine s.userLine) :
    old.queue s.systemLine s.userLine s.tail =
      body.map Tty.Input.byte ++ .lineEnd 10 :: new.queue s.systemLine s.userLine s.tail := by
  cases h <;> simp only [InputPhase.valid,InputPhase.queue] at valid ⊢ <;>
    simp [drop_line _ _ valid,List.append_assoc]

end ReadLine

end ProvableZdr.Llama2c.Musl.Stdio
