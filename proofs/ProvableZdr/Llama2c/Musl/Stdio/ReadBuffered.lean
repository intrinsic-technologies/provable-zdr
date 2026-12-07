import ProvableZdr.Llama2c.Musl.Stdio.PipeInv
import ProvableZdr.Llama2c.Musl.Stdio.Physical
import ProvableZdr.Llama2c.Pipe.Site

namespace ProvableZdr.Llama2c.Musl.Stdio

open X86Proofs LinuxUser LinuxUserProofs LinuxUserPrelude ProvableZdr.Llama2c.Composition Spec.Llama2c

/-- Advance past bytes copied by fgets. The destination and cursor stores
    leave the suffix in place, even when it already contains the next line. -/
theorem BufferedBytes.advance {m n : KernelData} {used suffix : List UInt8}
    (view : BufferedBytes m (used ++ suffix))
    (pos : field n stdin 8 64 = field m stdin 8 64 + BitVec.ofNat 64 used.length)
    (posNat : (field n stdin 8 64).toNat = (field m stdin 8 64).toNat + used.length)
    (last : field n stdin 16 64 = field m stdin 16 64)
    (read : suffix ≠ [] → Readable n (field n stdin 8 64) suffix.length)
    (keep : ∀ i < suffix.length, memLoad n (field n stdin 8 64 + BitVec.ofNat 64 i) 8 =
      memLoad m (field n stdin 8 64 + BitVec.ofNat 64 i) 8) :
    BufferedBytes n suffix := by
  refine ⟨?_, read, ?_⟩
  · rw [last, posNat, view.extent, List.length_append, Nat.add_assoc]
  · intro i hi
    have load := view.bytes (used.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at load
    rw [keep i hi, pos, BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa using load

/-- Advancing rpos after memcpy preserves the unread bytes outside the native
    write footprint, including when the copied prefix exhausts the window. -/
theorem BufferedBytes.advanceAfterWrites {m n W} {used suffix : List UInt8}
    (view : BufferedBytes m (used ++ suffix)) (frame : KeptBytes m n W)
    (pos : field n stdin 8 64 = field m stdin 8 64 + BitVec.ofNat 64 used.length)
    (last : field n stdin 16 64 = field m stdin 16 64)
    (apart : ∀ i < suffix.length, ∀ w ∈ W,
      Apart m (field n stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    BufferedBytes n suffix := by
  have extent := view.extent
  rw [List.length_append] at extent
  have limit := (field m stdin 16 64).isLt
  have cursor : (field n stdin 8 64).toNat = (field m stdin 8 64).toNat + used.length := by
    rw [pos, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show used.length < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have readSuffix (nonempty : suffix ≠ []) : Readable m (field n stdin 8 64) suffix.length := by
    have read := view.readable (by simp [nonempty])
    have total := read.1
    simp only [List.length_append] at total
    apply read.sub <;> (try simp only [List.length_append]) <;> omega
  apply view.advance pos cursor last (fun h => frame.readable (readSuffix h))
  intro i hi
  have rd := readSuffix (by intro empty; simp [empty] at hi)
  have addr := toNat_add_ofNat rd.1 hi
  exact frame.load (n := 8) (by rw [addr]; have := rd.1; omega) (apart i hi)

/-- The source position and the caller's next prompt can diverge after a
    failed fgets. The failure case retains the actual unconsumed suffix. -/
inductive ChatInputPhase where
  | system
  | user
  | endOfInput
  | readFailed (consumed : Nat)

def ChatInputPhase.remaining (l : Launch) : ChatInputPhase → List UInt8
  | .system => Spec.Llama2c.stdin l.sys l.user
  | .user => l.user ++ [10]
  | .endOfInput => []
  | .readFailed n => (Spec.Llama2c.stdin l.sys l.user).drop n

def ChatInputAt (l : Launch) (s : KernelState) (phase : ChatInputPhase) : Prop :=
  PipeInputWindow l s (phase.remaining l)

theorem ChatInputAt.systemLine {l s buf}
    (view : BufferedBytes s.external buf)
    (read : (l.sys ++ [10]) ++ (buf ++ pipeBytes s l.ports.source) =
      Spec.Llama2c.stdin l.sys l.user) : ChatInputAt l s .user := by
  refine ⟨buf, view, ?_⟩
  change (l.sys ++ [10]) ++ (buf ++ pipeBytes s l.ports.source) =
    l.sys ++ [10] ++ l.user ++ [10] at read
  change buf ++ pipeBytes s l.ports.source = l.user ++ [10]
  simpa only [List.append_assoc, List.append_cancel_left_eq] using read

theorem ChatInputAt.userLine {l s buf}
    (view : BufferedBytes s.external buf)
    (read : (l.user ++ [10]) ++ (buf ++ pipeBytes s l.ports.source) = l.user ++ [10]) :
    ChatInputAt l s .endOfInput := by
  refine ⟨buf, view, ?_⟩
  exact List.append_cancel_left (by simpa using read :
    (l.user ++ [10]) ++ (buf ++ pipeBytes s l.ports.source) = (l.user ++ [10]) ++ [])

theorem PipeInputWindow.drained {l s} (w : PipeInputWindow l s []) :
    field s.external stdin 8 64 = field s.external stdin 16 64 ∧
      pipeBytes s l.ports.source = [] := by
  obtain ⟨buf, view, eq⟩ := w
  have parts := List.append_eq_nil_iff.mp eq
  obtain ⟨rfl, empty⟩ := parts
  exact ⟨BitVec.eq_of_toNat_eq (by simpa using view.extent.symm), empty⟩

/-- After copying a prefix from the FILE, the same source queue follows
    the suffix left between the new cursors. -/
theorem PipeInputWindow.afterCopy {l : Launch} {s t : KernelState} {copied rest remaining : List UInt8}
    (old : copied ++ rest ++ pipeBytes s l.ports.source = copied ++ remaining)
    (window : BufferedBytes t.external rest)
    (queue : pipeBytes t l.ports.source = pipeBytes s l.ports.source) :
    PipeInputWindow l t remaining := by
  refine ⟨rest, window, ?_⟩
  rw [queue]
  simpa only [List.append_assoc, List.append_cancel_left_eq] using old

/-- A refill transfers a prefix of the queue into the read window.
    Appending that prefix after the old unread bytes preserves their order. -/
theorem PipeInputWindow.afterRefill {l : Launch} {s t : KernelState}
    {old remaining : List UInt8} {count : Nat}
    (before : old ++ pipeBytes s l.ports.source = remaining)
    (window : BufferedBytes t.external (old ++ (pipeBytes s l.ports.source).take count))
    (queue : pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop count) :
    PipeInputWindow l t remaining := by
  refine ⟨_, window, ?_⟩
  rw [queue, List.append_assoc, List.take_append_drop]
  exact before

structure ChatOutputAt (l : Launch) (s : KernelState) (limit : Nat) : Prop where
  frame : PipeFrame l s
  bound : (pipeBytes s l.ports.sink).length + stdoutPending s + stderrPending s ≤ limit

end ProvableZdr.Llama2c.Musl.Stdio
