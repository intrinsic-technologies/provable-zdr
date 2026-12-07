import ProvableZdr.Llama2c.ChatLoop.ForwardSite
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.ChatLoop.Output.Direction
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

theorem toChild {f g a m st v k stack t u n}
    (start : Thread.enterFn Img.image f a m st=some t) (child : Thread.enterFn Img.image g v k stack=some u)
    (path : StepsLe Img.image n t u) : v[22]=a[22] := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some start
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some child
  exact ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen found block path

/-- Lift a pure bounded callee to an empty-history FILE contract. The
    frozen-image certificate recovers DF from the actual return. -/
def pureCalls (S : FnSpec KernelData) (args : S.Ctx → Regs) : CallsSpec true where
  Ctx := S.Ctx
  pre c v m := S.pre c v m ∧ NoArmedTimer m
  post c o rs := S.post c o ∧ o.values[22]=(args c)[22] ∧ rs=[]

theorem pureBudget {f S args n} (run : SatisfiesWithin Img.image f S (fun _ => n))
    (entryArgs : ∀ c v m, S.pre c v m → v=args c) (limit : Nat) :
    CallsBudgetAt Img.image f (pureCalls S args) limit n := by
  rintro c v m _ ⟨pre,quiet⟩ st
  obtain ⟨t,o,start,path,result⟩ := run c v m pre
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some start
  have df := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen found block path
  have flag := df.trans (congrArg (fun a : Regs => a[22]) (entryArgs c v m pre))
  have entered : Thread.enterFn Img.image f v m st=some ((⟨f,F.entry,0,⟨v,body,m⟩,[]⟩ : Thread KernelData).withStack st) := by
    rw [Thread.enterFn_stack (stack:=[]) _,start]; rfl
  refine ⟨_,entered,?_⟩
  intro K L tid cur only α obs acc
  apply Musl.Stdio.CallReturn.segment path rfl st quiet (fun loc => loc.enterFn start)
  exact fun u ret => CallsEnd.of_returnThread (rs:=[]) ret ⟨result,flag,rfl⟩ (by simp [callsObserved])

end ProvableZdr.Llama2c.ChatLoop.Output.Direction
