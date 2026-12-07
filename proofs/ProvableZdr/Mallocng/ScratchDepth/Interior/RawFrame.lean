import ProvableZdr.Mallocng.Reply
import ProvableZdr.Llama2c.Musl.Mman.Munmap.Kernel

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c

/-- Restore just the address-space table and backing. Equality then checks
    every other kernel field, including the saved syscall entry and sockets. -/
def MemoryOnly (k v : KernelData) : Prop := {v with spaces := k.spaces, backing := k.backing} = k

theorem MemoryOnly.trans {a b c} (ab : MemoryOnly a b) (bc : MemoryOnly b c) : MemoryOnly a c := by
  unfold MemoryOnly at *
  have lift := congrArg (fun x : KernelData => ({x with spaces := a.spaces, backing := a.backing} : KernelData)) bc
  exact lift.trans ab

theorem MemoryOnly.fields {a b} (h : MemoryOnly a b) :
    b.current = a.current ∧ b.tasks = a.tasks ∧ b.processes = a.processes ∧
    b.openFiles = a.openFiles ∧ b.kvm = a.kvm ∧ b.sockets = a.sockets := by
  unfold MemoryOnly at h
  have current := congrArg KernelData.current h
  have tasks := congrArg KernelData.tasks h
  have procs := congrArg KernelData.processes h
  have files := congrArg KernelData.openFiles h
  have kvm := congrArg KernelData.kvm h
  have sockets := congrArg KernelData.sockets h
  exact ⟨current,tasks,procs,files,kvm,sockets⟩

theorem MemoryOnly.noKvm {a b} (h : MemoryOnly a b) (clean : NoKvm a) : NoKvm b :=
  ⟨fun id file found => clean.files id file (h.fields.2.2.2.1 ▸ found),(congrArg (fun s => s.vms.toList) h.fields.2.2.2.2.1).trans clean.vms⟩

theorem anonFrame {k task sp raw answers cpu val dest} (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k) (flags : Basic.Space.AnonFlags raw.arg4)
    (ran : Syscalls.execute k Mmap.number raw answers cpu = .ok ⟨.returns val,dest,[]⟩) : MemoryOnly k dest := by
  rcases Basic.Space.mmapAnon_every k task sp raw answers cpu ht hs hk flags with ⟨_,bad⟩ | ⟨ch,ok⟩
  · rw [ran] at bad; contradiction
  rw [ran] at ok
  cases ok
  unfold Mmap.effect Mmap.Choice.resolve Mmap.install
  split
  · rfl
  · cases ch <;> dsimp only <;> split <;> rfl

theorem unmapFrame {k task sp raw answers cpu val dest} (ht : k.currentTask? = some task)
    (hs : k.currentSpace? = some sp) (hk : NoKvm k)
    (ran : Syscalls.execute k Munmap.number raw answers cpu = .ok ⟨.returns val,dest,[]⟩) : MemoryOnly k dest := by
  rcases Musl.Mman.Unmap.execute_every k task sp raw cpu ht hs hk answers with ⟨_,bad⟩ | ⟨ch,ok⟩
  · rw [ran] at bad; contradiction
  rw [ran] at ok
  cases ok
  cases ch <;> by_cases valid : Munmap.valid (.decode raw) = true <;>
    simp only [Musl.Mman.Unmap.eff,Munmap.effect,valid,ite_true,ite_false,Bool.false_eq_true,Effect.returning] <;> rfl

end ProvableZdr.Mallocng.ScratchDepth.Interior
