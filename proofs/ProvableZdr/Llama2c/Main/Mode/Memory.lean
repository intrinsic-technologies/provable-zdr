import ProvableZdr.Llama2c.Main.Mode.Blocks
import ProvableZdr.Llama2c.Main.StringMemory

namespace ProvableZdr.Llama2c.Main.Mode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

def stackWrites (sp : BitVec 64) : List Range := [(sp-8,8)]

theorem literalString (test : Test) {m : KernelData} (read : Readable m test.literal (test.bytes.length+1))
    (loaded : ∀ i, i < (test.bytes++[0]).length → memLoad m (test.literal+BitVec.ofNat 64 i) 8 =
      BitVec.ofNat 8 (elfBytes.readLE (test.literal.toNat-0x400000+i) 1)) :
    CString m test.literal test.bytes :=
  ⟨by cases test <;> decide +kernel,read,fun i hi => (loaded i hi).trans (stringsLinked test hi)⟩

structure Inputs (m : KernelData) (sp mode : BitVec 64) : Prop where
  injective : AllInjective m
  low : 8 ≤ sp.toNat
  stack : Readable m sp 16
  retRead : Readable m (sp-8) 8
  retWrite : Writable Img.image.code m (sp-8) 8
  pointer : memLoad m (sp+8) 64 = mode
  argument : CString m mode Test.chat.bytes
  literal : ∀ test : Test, CString m test.literal test.bytes
  argApart : NumDisjoint (mode,5) (sp-8,8)
  litApart : ∀ test : Test, NumDisjoint (test.literal,test.bytes.length+1) (sp-8,8)

namespace Inputs
variable {m n : KernelData} {sp mode : BitVec 64} (h : Inputs m sp mode)
include h

theorem slot : Readable m (sp+8) 8 := by
  have a : (sp+8).toNat = sp.toNat+8 := toNat_add_ofNat h.stack.1 (by decide : 8 < 16)
  apply h.stack.sub <;> rw [a] <;> omega

private theorem text {a} {bs : List UInt8} (c : CString m a bs)
    (sep : NumDisjoint (a,bs.length+1) (sp-8,8)) (fr : KeptBytes m n (stackWrites sp)) : CString n a bs := by
  apply keptString c h.injective fr
  intro w hw
  rcases List.mem_singleton.mp hw with rfl
  exact ⟨h.retRead.1,sep⟩

theorem afterWrites (fr : KeptBytes m n (stackWrites sp)) : Inputs n sp mode := by
  refine ⟨h.injective.of_space fr.space,h.low,fr.readable h.stack,fr.readable h.retRead,fr.writable h.retWrite,
    Eq.trans ?_ h.pointer,h.text h.argument (by rw [show Test.chat.bytes.length+1 = 5 by decide +kernel]; exact h.argApart) fr,fun test => h.text (h.literal test) (h.litApart test) fr,
    h.argApart,h.litApart⟩
  apply fr.load_disj h.injective h.slot.1
  intro w hw
  rcases List.mem_singleton.mp hw with rfl
  refine ⟨h.retRead.1,Or.inr ?_⟩
  change (sp-8).toNat+8 ≤ (sp+8).toNat
  rw [show (sp-8).toNat = sp.toNat-8 from rsp_sub_toNat h.low,
    show (sp+8).toNat = sp.toNat+8 from toNat_add_ofNat h.stack.1 (by decide : 8 < 16)]
  omega

theorem push (fr : KeptBytes m n (stackWrites sp)) (pc : BitVec 64) :
    KeptBytes m (memStore n (sp-8) pc) (stackWrites sp) :=
  fr.extend (KeptBytes.store ..) (List.mem_singleton_self _) (Nat.le_refl _) (Nat.le_refl _) h.retRead.1

end Inputs
end ProvableZdr.Llama2c.Main.Mode
