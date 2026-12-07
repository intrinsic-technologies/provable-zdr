import ProvableZdr.Llama2c.Main.Exit.Write
import ProvableZdr.Llama2c.Main.Exit.Ready

namespace ProvableZdr.Llama2c.Main.Exit

open LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c Composition Musl.Stdio Musl.Stdio.WriteRequest

/-- At the first stdout write after the exit cut, the charge is the FILE's
buffered bytes. Musl passes zero new bytes to its flush callback. -/
theorem flushTurn {l : Launch} {base s before : KernelState} {e sp c bs}
    (here : Here Concrete.carry l .exit base) (device : PipeDevice l)
    (file : WriteRequest.file c = stdout) (mem : c.mem = before.external)
    (rep : FileRep before.external stdout .stdout) (zero : count c = 0)
    (sameOut : stdoutPending before = stdoutPending base)
    (sameErr : stderrPending s = stderrPending base)
    (sink : pipeBytes s l.ports.sink = pipeBytes base l.ports.sink)
    (pending : PendingPipe l s e) (frame : PipeFrame l s) (safe : Safe l.initial s l.tid l.ports)
    (quiet : PipeQuiet s) (h : Buffers c s.external sp bs) (num : pipeNumber e = SYS_writev)
    (fd : (pipeArgs e).arg1 = 1) (vec : (pipeArgs e).arg2 = iovAddr c) (arity : (pipeArgs e).arg3 = iovCount c) :
    ∃ r : PipeRequest l s e, r.writing = true ∧ r.buffers = entries c ∧ PipeTurn r := by
  obtain ⟨size, short⟩ := flushSize file mem rep zero
  have credit := stdoutCharge (l := l) base 0 (byteCount c) fd (by rw [sink, Nat.add_zero])
    sameErr (by rw [Nat.zero_add, size, sameOut]; exact Nat.le_refl _) here.2.2.2
  exact stdoutTurn device pending frame safe quiet h num fd vec arity (Nat.le_trans short (by decide)) credit

/-- After successful vector import, the one-page sink packet returns its full count,
ENOMEM or EFAULT. This classifies the packet inside the writev handler. -/
theorem flushPacketResult {ctx out : Syscalls.Context} {id q n segments bs value}
    (packet : Pipe.writePacket ctx id q n segments bs = .ok (.returns value, out)) :
    value = BitVec.ofNat 64 n ∨ value = Errno.ENOMEM.result ∨ value = Errno.EFAULT.result := by
  unfold Pipe.writePacket at packet
  split at packet
  · contradiction
  · split at packet
    · cases packet; exact .inr (.inl rfl)
    · contradiction
  · cases packet; exact .inl rfl
  · split at packet
    · cases packet; exact .inr (.inr rfl)
    · contradiction

end ProvableZdr.Llama2c.Main.Exit
