import ProvableZdr.Llama2c.ChatLoop.Output.Direction
import ProvableZdr.Llama2c.Musl.Stdio.PutcharBuffered
import ProvableZdr.Llama2c.Musl.Stdio.PutcharOverflow
import ProvableZdr.Llama2c.Musl.Stdio.FflushEmpty
import ProvableZdr.Llama2c.Musl.Stdio.FwritexFitting

namespace ProvableZdr.Llama2c.ChatLoop.Output.Direction
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- A FILE path that buffers its bytes locally. The native output identifies all
    memory writes and register results before expiries at the physical return. -/
def pureFileWithTimers (S : FnSpec KernelData) (args : S.Ctx → Regs) (size : S.Ctx → Nat) : CallsSpec true where
  Ctx := S.Ctx
  pre := S.pre
  size := size
  post c o rs := rs=[] ∧ o.values[22]=(args c)[22] ∧
    ∃ native, S.post c native ∧ o={native with store:=o.store} ∧ TimersExpired native.store o.store

theorem pureFileBudget {f S args size steps limit bound}
    (run : SatisfiesWithin Img.image f S steps) (cost : ∀ c, size c≤limit → steps c≤bound)
    (entryArgs : ∀ c v m, S.pre c v m → v=args c) :
    CallsBudgetAt Img.image f (pureFileWithTimers S args size) limit bound := by
  rintro c v m admitted pre stack
  obtain ⟨t,o,start,path,result⟩ := run c v m pre
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some start
  have df := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen found block path
  have flag := df.trans (congrArg (fun a : Regs => a[22]) (entryArgs c v m pre))
  have entered : Thread.enterFn Img.image f v m stack =
      some ((⟨f,F.entry,0,⟨v,body,m⟩,[]⟩ : Thread KernelData).withStack stack) := by
    rw [Thread.enterFn_stack (stack:=[]) _,start]; rfl
  refine ⟨_,entered,?_⟩
  intro K L tid cur only α obs acc
  apply Musl.Stdio.CallReturn.segmentReturning (path.mono (cost c admitted)) rfl stack (fun loc => loc.enterFn start)
  intro u k elapsed ret
  exact CallsEnd.of_returnThread (rs:=[]) ret ⟨rfl,flag,o,result,rfl,elapsed⟩ (by simp [callsObserved])

theorem bufferedPutcharWithTimers (limit : Nat) :
    CallsBudgetAt Img.image "putchar" (pureFileWithTimers Putchar.spec Call.args (fun _ => 0)) limit 13 :=
  pureFileBudget Putchar.within (fun _ _ => Nat.le_refl _) (fun _ _ _ h => h.1.1)

theorem slowBufferedPutcharWithTimers (limit : Nat) :
    CallsBudgetAt Img.image "putchar" (pureFileWithTimers Putchar.slowBufferSpec Call.args (fun _ => 0)) limit 57 :=
  pureFileBudget Putchar.slowBufferWithin (fun _ _ => Nat.le_refl _) (fun _ _ _ h => h.1.1)

theorem emptyFlushWithTimers (limit : Nat) :
    CallsBudgetAt Img.image "fflush" (pureFileWithTimers Fflush.emptySpec Call.args (fun _ => 0)) limit 29 :=
  pureFileBudget Fflush.emptyWithin (fun _ _ => Nat.le_refl _) (fun _ _ _ h => h.1.1)

theorem fittingWriteWithTimers (limit : Nat) :
    CallsBudgetAt Img.image "__fwritex" (pureFileWithTimers Fwritex.fittingSpec Call.args
      (fun c => (Fwritex.count c).toNat)) limit (10*limit+73) :=
  pureFileBudget Fwritex.fittingWithin (fun _ h => Nat.add_le_add_right (Nat.mul_le_mul_left 10 h) 73)
    (fun _ _ _ h => h.1.1)

end ProvableZdr.Llama2c.ChatLoop.Output.Direction
