import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenDry
import ProvableZdr.Llama2c.Musl.Fmt.Print.Wrappers

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Mallocng Musl.Fmt Musl.Fmt.Print
set_option maxRecDepth 6000

private theorem formatByte : ∀ i : Fin (Formats.PrintTemplate.tokenizer.bytes++[0]).length,
    romLoad (0x413058+i.val) 8=(Formats.PrintTemplate.tokenizer.bytes++[0])[i].toBitVec := by
  decide +kernel

/-- Instantiates the dry print template from the actual ELF literal and
    conversion table, with the printf_core frame above the read-only segment. -/
theorem openDryMemory {d : Call} (ro : RodataAtLaunch d.mem) (fmt : word d.args 6=0x413058)
    (frame : Region d.mem (coreBase d) 336) (stack : 0x415de8≤(coreBase d).toNat) :
    DryMemory .tokenizer d := by
  let bs := Formats.PrintTemplate.tokenizer.bytes
  have len : bs.length=17 := by decide +kernel
  have rd := ro.access 0x413058 (bs.length+1) (by decide +kernel) (by decide +kernel)
  have cs : ProvableZdr.Llama2c.CString d.mem 0x413058 bs := by
    refine ⟨by decide +kernel,rd,?_⟩
    intro i hi
    have small : i<bs.length+1 := by simpa using hi
    have addr := toNat_add_ofNat rd.1 small
    change ((0x413058 : Ptr)+BitVec.ofNat 64 i).toNat=0x413058+i at addr
    rw [ro.load _ _ (by rw [addr]; omega) (by rw [addr]; omega),addr]
    exact formatByte ⟨i,hi⟩
  have apart {p : Ptr} {n : Nat} (lim : p.toNat+n≤0x415de8) : Apart d.mem p n (coreBase d) 328 :=
    ro.inj.apart (Nat.le_trans lim (by decide +kernel)) (by have := frame.low; omega) (.inl (Nat.le_trans lim stack))
  refine ⟨frame,fmt ▸ ⟨cs,apart (by decide +kernel)⟩,?_⟩
  change DryTable d (coreBase d) .pointer
  refine ⟨⟨ro.access _ _ (by decide +kernel) (by decide +kernel),?_,?_⟩⟩
  · rw [ro.load _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel
  · intro w hw; obtain rfl := List.mem_singleton.mp hw; exact apart (by decide +kernel)

end ProvableZdr.Llama2c.BuildTokenizer.Build
