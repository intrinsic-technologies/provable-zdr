import ProvableZdr.Llama2c.Main.LegPlans.Builders
import ProvableZdr.Llama2c.Game.Cuts
import LinuxUserProofs.VM.Context

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM

private theorem capturedRegs (s : KernelState) :
    let v := argsOf (Machine.ThreadContext.capture s)
    word v 3 = Composition.reg s .rbx ∧ word v 5 = Composition.reg s .rbp ∧ word v 6 = Composition.reg s .rsi ∧
    word v 12 = Composition.reg s .r12 ∧ word v 13 = Composition.reg s .r13 ∧ word v 14 = Composition.reg s .r14 := by
  simp only [word,argsOf_get]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem fsOfControls {w v : Regs} (h : savedControls w=savedControls v) :
    word w 53=word v 53 := congrArg Prod.fst h

theorem tokenizerRegisters {s z : KernelState} {c : Call}
    (known : ∀ i (bound : i<Reg.count), i∈([3,5,6,12,13,14,22,39,53] : List Nat) →
      c.args[i] = (argsOf (Machine.ThreadContext.capture z))[i])
    (entryFS : word (argsOf (Machine.ThreadContext.capture s)) 53=0x418078)
    (entryDF : (argsOf (Machine.ThreadContext.capture s))[22].get 1=0)
    (builder : let v := argsOf (Machine.ThreadContext.capture s)
      LegPlans.BuilderArgs v s.external LegPlans.Site.tokenizer.pc (word v 4+368) (memLoad s.external (word v 4+16) 64)
        (word v 3) (word v 4+368) (word v 14) c) :
    (∀ r ∈ ([X86.Syntax.Reg.r12,.r13,.r14,.rbx] : List _), Composition.reg z r = Composition.reg s r) ∧
    word (argsOf (Machine.ThreadContext.capture z)) 53=0x418078 ∧
    (argsOf (Machine.ThreadContext.capture z))[22].get 1=0 ∧
    Prelude.Execution.CallingConvention.mxcsrControlBits ((argsOf (Machine.ThreadContext.capture z))[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s))[39].get 32) ∧
    Composition.reg z .rbp=Composition.reg s .rsp+368 ∧ Composition.reg z .rsi=memLoad s.external (Composition.reg s .rsp+16) 64 := by
  have value (i : Nat) (hi : i<Reg.count)
      (live : i ∈ ([3,5,6,12,13,14,22,39,53] : List Nat)) :
      word (argsOf (Machine.ThreadContext.capture z)) i hi = word c.args i hi :=
    congrArg (Value.get 64) (known i hi live).symm
  obtain ⟨bx,_,_,r12,r13,r14⟩ := capturedRegs s
  obtain ⟨bx',bp',si',r12',r13',r14'⟩ := capturedRegs z
  have saved : ∀ r ∈ ([X86.Syntax.Reg.r12,.r13,.r14,.rbx] : List _), Composition.reg z r = Composition.reg s r := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · rw [←r12',←r12,value 12 (by decide) (by decide)]; exact builder.steps
    · rw [←r13',←r13,value 13 (by decide) (by decide)]; exact builder.seed
    · rw [←r14',←r14,value 14 (by decide) (by decide)]; exact builder.packed
    · rw [←bx',←bx,value 3 (by decide) (by decide)]; exact builder.transformer
  have fs : word (argsOf (Machine.ThreadContext.capture z)) 53=0x418078 := by
    rw [value 53 (by decide) (by decide),fsOfControls (w:=c.args) (v:=argsOf (Machine.ThreadContext.capture s)) builder.controls]
    exact entryFS
  have df : (argsOf (Machine.ThreadContext.capture z))[22].get 1=0 := by
    rw [←known 22 (by decide) (by decide),builder.df]
    exact entryDF
  have mxcsr : Prelude.Execution.CallingConvention.mxcsrControlBits ((argsOf (Machine.ThreadContext.capture z))[39].get 32) =
      Prelude.Execution.CallingConvention.mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s))[39].get 32) := by
    rw [←known 39 (by decide) (by decide)]
    exact congrArg Prod.snd builder.controls
  have phys : word (argsOf (Machine.ThreadContext.capture s)) 4 = Composition.reg s .rsp := by
    simp only [word,argsOf_get]; rfl
  refine ⟨saved,fs,df,mxcsr,?_,?_⟩
  · rw [←bp',value 5 (by decide) (by decide)]
    exact builder.tokenizer.trans (congrArg (fun x : BitVec 64 => x+368) phys)
  · rw [←si',value 6 (by decide) (by decide)]
    exact builder.path.trans (congrArg (fun x : BitVec 64 => memLoad s.external (x+16) 64) phys)

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
