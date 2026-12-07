import ProvableZdr.Llama2c.Main.Exit.Streams
import ProvableZdr.Llama2c.Musl.Stdio.WriteTarget

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Spec Spec.Llama2c Composition Musl.Stdio Musl.Stdio.WriteRequest

theorem requestSize (c : Call) : ((entries c).map (·.length)).sum = byteCount c := by
  by_cases same : pos c = base c
  · simp [entries, same, callerVec, byteCount, buffered]
  · simp [entries, same, callerVec, bufferVec, byteCount]

/-- The two stack slots populated by __stdio_write decode as the kernel's
actual iovec array, also when the first slot is skipped for an empty buffer. -/
theorem writeVector {s : KernelState} {e : SyscallEntry} {sp c bs}
    (h : Buffers c s.external sp bs) (addr : (pipeArgs e).arg2 = iovAddr c)
    (count : (pipeArgs e).arg3 = iovCount c) :
    PipeVector s sp e (entries c) ∧ (pipeArgs e).arg3.toNat ≤ 2 := by
  have size : (entries c).length = (iovCount c).toNat := by
    unfold entries iovCount
    split <;> rfl
  refine ⟨⟨entries c, count ▸ size, ?_, ?_, ?_⟩, ?_⟩
  · intro _
    rw [addr]
    have limit := h.low
    simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · intro i hi
    have low := Nat.le_trans h.low (by decide : AddressSpace.userAddressLimit ≤ 2^47)
    have valid : ((BitVec.ofNat 64 ((iovAddr c).toNat + 16*i)).toNat) =
        (iovAddr c).toNat + 16*i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨_, read, decode⟩ := VectorImport.entry h.selected h.atVec h.allocated i hi
    rw [addr]
    exact ⟨_, valid ▸ read, decode⟩
  · rw [requestSize]
    exact unclamped h.small h.source h.pending
  · rw [count]; unfold iovCount; split <;> decide

private theorem accessAtEntries {c sp bs} {s : KernelState} (h : Buffers c s.external sp bs) :
    PipeAccess s sp .read (entries c) ((entries c).map (·.length)).sum := by
  have inRange {v : UserBuffer} (mem : v ∈ entries c) :
      AddressSpace.isUserRange v.address v.length = true := by
    unfold entries at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem; exact h.source
    · rename_i different
      rcases List.mem_cons.mp mem with rfl | last
      · exact h.pending different
      · obtain rfl := List.mem_singleton.mp last; exact h.source
  have all (vs : List UserBuffer) (sub : ∀ v ∈ vs, v ∈ entries c) :
      PipeAccess s sp .read vs (vs.map (·.length)).sum := by
    induction vs with
    | nil => trivial
    | cons v vs ih =>
      have member := sub v (by simp)
      have low := h.readable v member
      have full := accessiblePrefix_of_accessible s.external (BitVec.ofNat 64 v.address) v.length
        .Memory_Read (.inl rfl) low.2 low.1 h.allocated
      have range := inRange member
      have addr : v.address < 2^64 := by
        have lim : AddressSpace.userAddressLimit < 2^64 := by decide
        simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq] at range
        omega
      have va : (BitVec.ofNat 64 v.address).toNat = v.address := Nat.mod_eq_of_lt addr
      have selected : Memory.space s.external = sp := congrArg (fun o : Option AddressSpace => o.getD {}) h.selected
      change (Memory.space s.external).accessiblePrefix s.external.backing .read _ _ = _ at full
      rw [selected, va] at full
      simp only [List.map_cons, List.sum_cons, PipeAccess, Nat.min_eq_left (Nat.le_add_right ..), Nat.add_sub_cancel_left]
      exact ⟨fun _ => ⟨range, full⟩,
        ih fun b hb => sub b (by simp [hb])⟩
  exact all _ fun _ h => h

/-- A zero-length callback cannot charge more than stdout's 1024-byte buffer.
The subtraction in the native vector coincides with the natural pending count. -/
theorem flushSize {c : Call} {s : KernelState} (file : WriteRequest.file c = stdout)
    (mem : c.mem = s.external) (rep : FileRep s.external stdout .stdout) (zero : count c = 0) :
    byteCount c = stdoutPending s ∧ byteCount c ≤ 1024 := by
  have bounds := rep.writeBounds
  change WriteBounds _ (field s.external stdout 56 64) (field s.external stdout 40 64)
    (field s.external stdout 32 64) 1024 at bounds
  simp only [byteCount, buffered, pos, base, file, mem, zero, show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
  change ((field s.external stdout 40 64 - field s.external stdout 56 64).toNat =
      (field s.external stdout 40 64).toNat - (field s.external stdout 56 64).toNat) ∧ _
  rcases bounds with ⟨lo, hi, _⟩ | ⟨lo, ordered, hi, cap⟩
  · rw [lo, hi]; decide
  · rw [BitVec.toNat_sub_of_le ordered]
    exact ⟨rfl, by omega⟩

/-- Admit musl's stdout writev to the pipe device with its installed vector
and charge. Every accepted answer carries the exact source and sink queues. -/
theorem stdoutTurn {l s e sp c bs} (device : PipeDevice l) (pending : PendingPipe l s e)
    (pipes : PipeFrame l s) (safe : Safe l.initial s l.tid l.ports) (quiet : PipeQuiet s)
    (h : Buffers c s.external sp bs) (nr : pipeNumber e = SYS_writev) (fd : (pipeArgs e).arg1 = 1)
    (addr : (pipeArgs e).arg2 = iovAddr c) (arity : (pipeArgs e).arg3 = iovCount c)
    (short : byteCount c ≤ 4096) (credit : WriteCharge l s e (byteCount c)) :
    ∃ r : PipeRequest l s e, r.writing = true ∧ r.buffers = entries c ∧ PipeTurn r := by
  obtain ⟨vector, count⟩ := writeVector h addr arity
  let r : PipeRequest l s e :=
    ⟨sp, h.selected, true, entries c, .writev nr (.inl fd) count vector,
      accessAtEntries h, fun _ => (requestSize c).symm ▸ short, fun _ => ⟨(requestSize c).symm ▸ credit⟩⟩
  exact ⟨r, rfl, rfl, device.transfer pending pipes safe quiet r⟩

end ProvableZdr.Llama2c.Main.Exit
