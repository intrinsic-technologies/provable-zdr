import ProvableZdr.Gate.Contracts.Sink.Read
import LinuxUserProofs.Process.ScatterFrame
import ProvableZdr.Gate.Contracts.Sink.Queue

namespace ProvableZdr.Gate.Proof
open LinuxUser LinuxUser.Syscalls

/-- A completed one-byte read from a nonempty pipe identifies the one-byte
payload and the scatter execution that supplied the final memory state. -/
theorem status_read_peek_scatter {ctx final : Context} {pipe : LinuxUser.Pipe}
    {id : PipeId} {file : OpenFileId} {opened : OpenFile} {addr : BitVec 64}
    (found : ctx.kernel.pipe? id = some pipe) (nonempty : pipe.isEmpty = false)
    (ran : (Syscalls.Pipe.read file opened id addr 1).run ctx = .ok (.returns 1,final)) :
    ∃ byte copied sc, pipe.peek 1 = [byte] ∧ 0 < copied ∧
      (Contracts.Sink.scatterRead [⟨addr.toNat,1⟩] [byte]).run ctx = .ok (copied,sc) ∧
      final.kernel.backing = sc.kernel.backing ∧ final.kernel.spaces = sc.kernel.spaces := by
  have size : min (1 : BitVec 64).toNat Files.maxRwCount = 1 := by decide
  obtain ⟨copied,sc,scatter,value,queue,backing,spaces⟩ :=
    Contracts.Sink.read_nonempty found nonempty file opened addr 1 (by decide) ran
  rw [size] at scatter value
  have used : pipe.consumedLength 1 copied ≠ 0 := by
    intro zero
    rw [zero] at value
    exact (by decide : (1 : BitVec 64) ≠ Errno.EFAULT.result) (Outcome.returns.inj value)
  have bound := Contracts.Sink.consumedLength_bounds pipe 1 copied
  have positive : 0 < copied := by omega
  have length : (pipe.peek 1).length ≤ 1 := by simp [Pipe.peek,Nat.min_le_left]
  cases peek : pipe.peek 1 with
  | nil =>
    rw [peek] at scatter
    have zero := Contracts.Sink.scatterRead_nil scatter
    omega
  | cons byte tail =>
    rw [peek] at length
    have nil : tail = [] := List.length_eq_zero_iff.mp (by simpa using length)
    subst tail
    exact ⟨byte,copied,sc,rfl,positive,peek ▸ scatter,backing,spaces⟩

end ProvableZdr.Gate.Proof
