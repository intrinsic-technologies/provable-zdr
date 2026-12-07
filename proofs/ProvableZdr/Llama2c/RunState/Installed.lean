import ProvableZdr.Llama2c.RunState.Guard

namespace ProvableZdr.Llama2c.RunState.Guard
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Immediately before block 17, the first fifteen slots have already been
    installed. Its one store completes the object, preserving every older slot. -/
theorem installed {p : Pointers} {v : Regs} {m : KernelData}
    (read : Readable m (word v 3) 128) (write : Writable Img.image.code m (word v 3+120) 8)
    (inj : AllInjective m) (last : word v 0=p .valueCache)
    (old : ∀ f : Field, f≠.valueCache → memLoad m (word v 3+BitVec.ofNat 64 f.offset) 64=p f) :
    Installed (finalStore v m) (word v 3) p := by
  let base := word v 3
  have keep := KeptBytes.store m (base+120) (word v 0)
  have limit : base.toNat+128≤Memory.userLimit := read.1
  have lastAddr : (base+120).toNat=base.toNat+120 := toNat_add_ofNat limit (by decide : 120<128)
  refine ⟨keep.readable read,fun f => ?_⟩
  by_cases eq : f=.valueCache
  · subst f
    change memLoad (memStore m (base+120) (word v 0)) (base+120) 64=_
    exact (memLoad_memStore_kernel Img.image.code _ _ (by decide) (by decide) _ write).trans last
  · have bound : f.offset+8≤120 := by cases f <;> first | decide | contradiction
    have addr : (base+BitVec.ofNat 64 f.offset).toNat=base.toNat+f.offset := toNat_add_ofNat limit (by omega)
    apply Eq.trans _ (old f eq)
    apply KeptBytes.load_disj inj keep (by change (base+BitVec.ofNat 64 f.offset).toNat+8≤_; omega)
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    change (base+120).toNat+8≤Memory.userLimit ∧
      ((base+BitVec.ofNat 64 f.offset).toNat+8≤(base+120).toNat ∨ _)
    exact ⟨by omega,Or.inl (by omega)⟩

end ProvableZdr.Llama2c.RunState.Guard
