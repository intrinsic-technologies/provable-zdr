import ProvableZdr.Llama2c.Musl.Stdio.ReadFileStream
import ProvableZdr.Llama2c.Musl.Stdio.RegularChange

namespace ProvableZdr.Llama2c.Musl.Stdio.ReadFile
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The ready file context targets an inode. In a live stdio session its
descriptor cannot also designate the canonical tty at fd zero. -/
theorem Ready.regularFd {a s H files phase} (r : Ready a)
    (inv : StdioInv s (FileHeap.owns H) files phase a.caller.mem) : a.fd=3 ∨ a.fd=4 := by
  rcases r.input.allowed with zero|good
  · obtain ⟨t,e,o,tab,slot,found,tty⟩ := inv.staticFds 0 (by decide)
    have tableEq := Option.some.inj (a.source.file.selected.symm.trans tab)
    subst t
    have fd : a.source.file.file.descriptor=0 := by rw [a.source.descriptor,zero]; rfl
    have entry := a.source.file.file.descriptorPresent
    rw [fd] at entry
    obtain rfl := Option.some.inj (entry.symm.trans slot)
    obtain rfl := Option.some.inj (a.source.file.file.openFilePresent.symm.trans found)
    have both := a.source.file.file.targetIsFile.symm.trans tty
    contradiction
  · exact good

theorem Post.preserve {a o rs s H files phase} (p : Post a o rs) (r : Ready a)
    (inv : StdioInv s (FileHeap.owns H) files phase a.caller.mem) (extra : ScratchApart a.caller a.buf)
    (g : RegularRetained a.caller.mem (word a.caller.args 7) files (footprint a.caller a.buf)) :
    StdioInv s (FileHeap.owns H) files phase o.store := by
  obtain ⟨view,load⟩ := p.memory r
  apply preserveRegular inv g view (p.kernelFrame r) load
  intro kind f
  have fd := r.input.descriptor.symm.trans f.descriptor
  have actual := r.regularFd inv
  apply p.stream r f _ extra
  rcases actual with h|h <;> rw [h] at fd <;> cases kind <;> simp_all [FileKind.fd]

end ProvableZdr.Llama2c.Musl.Stdio.ReadFile
