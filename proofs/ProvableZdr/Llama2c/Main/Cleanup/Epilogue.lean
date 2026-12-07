import ProvableZdr.Llama2c.Main.Cleanup.CRT
import ProvableZdr.Llama2c.Img.Evals5

namespace ProvableZdr.Llama2c.Main.Cleanup.Epilogue

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition

abbrev returnPC : BitVec 64 := 0x405ef3

def frames : List (Frame KernelData) := [.call "libc_start_main_stage2" 2 (some ⟨64,returnPC⟩)]

noncomputable def before (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"main",30,0,⟨v,Img.Fn.main.b30 Img.place_main,m⟩,frames⟩

theorem mainFn : Img.image.func "main" = some (Img.Fn.main.ir Img.place_main) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (i:=2) rfl

theorem crtFn : Img.image.func "libc_start_main_stage2" =
    some (Img.Fn.libc_start_main_stage2.ir Img.place_libc_start_main_stage2) :=
  Image.ofList_func (code := Img.code) Img.namesNodup (i:=32) rfl

/-- Values after the six POPs and the guarded hardware RET to CRT. -/
structure Popped (v : Regs) (m : KernelData) (w : Regs) : Prop where
  zero : word w 0 = 0
  sp : word w 4 = word v 4 + 976
  bx : word w 3 = memLoad m (word v 4+920) 64
  bp : word w 5 = memLoad m (word v 4+928) 64
  r12 : word w 12 = memLoad m (word v 4+936) 64
  r13 : word w 13 = memLoad m (word v 4+944) 64
  r14 : word w 14 = memLoad m (word v 4+952) 64
  r15 : word w 15 = memLoad m (word v 4+960) 64
  fs : w[53] = v[53]
  df : w[22] = v[22]

set_option maxRecDepth 16000 in
theorem walk (v : Regs) (m : KernelData)
    (read : ∀ k ∈ [920,928,936,944,952,960,968], Readable m (word v 4+BitVec.ofNat 64 k) 8)
    (pc : memLoad m (word v 4+968) 64 = returnPC) :
    ∃ w, Popped v m w ∧ StepsN Img.image 9 (before v m) (CRT.before w m []) := by
  have rd (k : Nat) (hk : k ∈ [920,928,936,944,952,960,968]) :
      Readable m (Value.get 64 v[4] + BitVec.ofNat 64 k) 8 := read k hk
  have low : (memLoad m (Value.get 64 v[4]+968) 64).toNat < Memory.userLimit := pc ▸ (by decide)
  obtain ⟨w,post,go⟩ : ∃ w, Popped v m w ∧
      (before v m).blockStep Img.image = .next (CRT.before w m []) := by
    unfold before
    rw [Thread.blockStep_enter mainFn,Img.Fn.main.b30_eval]
    erw [ite_eq_left (rd 920 (by decide)),ite_eq_left (rd 928 (by decide)),ite_eq_left (rd 936 (by decide)),
      ite_eq_left (rd 944 (by decide)),ite_eq_left (rd 952 (by decide)),ite_eq_left (rd 960 (by decide)),
      ite_eq_left ⟨rd 968 (by decide),low⟩]
    unfold word at pc
    rw [Thread.transfer_returned,frames,Thread.ret_call,pc]
    rw [ite_eq_left (by simp [Frame.accepts]),Thread.enter_of_func crtFn]
    refine ⟨_,?_,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have steps := StepsN.of_blockStep (F:=Img.Fn.main.ir Img.place_main) mainFn go
  exact ⟨w,post,steps⟩

end ProvableZdr.Llama2c.Main.Cleanup.Epilogue
