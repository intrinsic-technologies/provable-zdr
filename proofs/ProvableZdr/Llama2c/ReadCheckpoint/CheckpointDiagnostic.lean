import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.VectorImport
import ProvableZdr.Llama2c.Musl.Stdio.VectorLayout

namespace ProvableZdr.Llama2c.ReadCheckpoint
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Composition

/-- The direct fwrite diagnostic has one vector. The formatted fopen diagnostic
    has a second, empty vector after the temporary stderr buffer. -/
def diagnosticBuffers (p : BitVec 64) (n : Nat) (trailing : Bool) : List UserBuffer :=
  ⟨p.toNat,n⟩ :: (if trailing then [⟨0,0⟩] else [])

theorem diagnosticRequest {l : Launch} {s : KernelState} {e : SyscallEntry} {sp : AddressSpace}
    {p : BitVec 64} {n : Nat} {trailing : Bool}
    (nr : pipeNumber e = Spec.Llama2c.SYS_writev) (fd : (pipeArgs e).arg1 = 2)
    (arity : (diagnosticBuffers p n trailing).length = (pipeArgs e).arg3.toNat)
    (store : Concrete.KernelStore s) (selected : s.external.currentSpace? = some sp)
    (iov : Musl.IovecsAt s.external (pipeArgs e).arg2 (diagnosticBuffers p n trailing))
    (arrayLow : AddressSpace.isUserRange (pipeArgs e).arg2.toNat (16*(diagnosticBuffers p n trailing).length) = true)
    (read : Readable s.external p n) (userRange : AddressSpace.isUserRange p.toNat n = true)
    (short : n ≤ 22)
    (reserve : (Spec.Llama2c.pipeBytes s l.ports.sink).length + stdoutPending s + n ≤ Spec.Llama2c.outMax) :
    Nonempty (PipeRequest l s e) := by
  let bufs := diagnosticBuffers p n trailing
  have total : (bufs.map (·.length)).sum = n := by cases trailing <;> simp [bufs,diagnosticBuffers]
  have room : n ≤ maxRwCount := by exact Nat.le_trans short (by decide)
  have imported : importIovecs bufs = .ok ⟨bufs, n⟩ := by
    cases trailing
    · simp [bufs, diagnosticBuffers, importIovecs, Nat.min_eq_left room, userRange]; rfl
    · exact (Musl.Stdio.VectorLayout.importPair ⟨p.toNat,n⟩ ⟨0,0⟩ userRange (by decide) (by simpa using room))
  have vector : PipeVector s sp e bufs := by
    refine ⟨bufs, arity, fun _ => arrayLow, ?_, total.symm ▸ imported⟩
    intro i hi
    have entry := Musl.Stdio.VectorImport.entry selected iov store.allocatedMappings i hi
    have low : (pipeArgs e).arg2.toNat + 16*bufs.length ≤ 2^47 := iov.1.1
    have addr : (BitVec.ofNat 64 ((pipeArgs e).arg2.toNat + 16*i)).toNat =
        (pipeArgs e).arg2.toNat + 16*i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨_, addr ▸ entry.2.1, entry.2.2⟩
  have full := accessiblePrefix_of_accessible s.external p n .Memory_Read (.inl rfl) read.2 read.1 store.allocatedMappings
  have space : Memory.space s.external = sp := by simp [Memory.space, selected]
  change (Memory.space s.external).accessiblePrefix s.external.backing .read p.toNat n = n at full
  rw [space] at full
  refine ⟨⟨sp, selected, true, bufs, .writev nr (.inr fd) ?_ vector, ?_, ?_, ?_⟩⟩
  · rw [← arity]; cases trailing <;> simp [diagnosticBuffers]
  · rw [total]; cases trailing <;> simp [bufs, diagnosticBuffers, PipeAccess, userRange, full]
  · intro _; rw [total]; omega
  · intro _; rw [total]
    refine ⟨⟨0, n, by simp, ?_⟩⟩
    simpa [fd] using reserve

end ProvableZdr.Llama2c.ReadCheckpoint
