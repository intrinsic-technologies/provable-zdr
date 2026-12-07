import ProvableZdr.Llama2c.Musl.Stdio.ExitFilePending

namespace ProvableZdr.Llama2c.Musl.Stdio.ExitFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

inductive Mode where | drained | pending (first : Bool)

def Ready (c : Call) : Mode → Prop
  | .drained => EmptyRoom c ∧ NoArmedTimer c.mem
  | .pending first => PendingRoom c first

def Result (c : Call) (o : Out) (rs : History) : Mode → Prop
  | .drained => rs=[] ∧ o.store=pushed c
  | .pending first => PendingPost c first o rs

def spec : CallsSpec true where
  Ctx := Call × Mode
  pre p v m := p.1.Holds v m ∧ Ready p.1 p.2
  post p o rs := p.1.Returns o ∧ NoArmedTimer o.store ∧ Result p.1 o rs p.2

/-- Every completed call on a consumed FILE returns. Drained FILEs contribute
no trace event, and a dirty FILE contributes its actual writer's history. -/
theorem budget (limit : Nat) : CallsBudgetAt image "close_file" spec limit 116 := by
  rintro ⟨c,mode⟩ _ _ _ ⟨⟨rfl,rfl⟩,ready⟩ s
  cases mode with
  | drained =>
    obtain ⟨h,nt⟩ := ready
    have pre : emptySpec.pre c c.args c.mem := ⟨⟨rfl,rfl⟩,h⟩
    obtain ⟨t,o,ent,path,ret,store⟩ := emptyWithin _ _ _ pre
    have base : t=block 0 Fn.close_file.b0 c.args c.mem := by rw [Thread.enterFn_of_func lookup] at ent; cases ent; rfl
    subst t
    have enter : Thread.enterFn image "close_file" c.args c.mem s=some (block 0 Fn.close_file.b0 c.args c.mem s) := by
      rw [Thread.enterFn_of_func lookup]; rfl
    refine ⟨_,enter,?_⟩
    intro K L tid _ _ α obs acc
    apply CallsSegment.mono (n:=16) _ (by decide)
    apply CallReturn.segment path rfl s nt (fun loc => loc.enterFn ent)
    intro u ending
    have noTimers : NoArmedTimer o.store := by obtain ⟨_,eq⟩ := (pushFrame c).eq; rw [store]; unfold pushed; rw [eq]; exact nt
    exact CallsEnd.of_returnThread (rs:=[]) ending ⟨ret,noTimers,rfl,store⟩ (by simp [callsObserved])
  | pending first =>
    obtain ⟨t,start,game⟩ := pendingBudget limit (c,first) _ _ (Nat.zero_le _) ⟨⟨rfl,rfl⟩,ready⟩ s
    refine ⟨_,start,?_⟩
    intro K L tid cur alone α obs acc
    apply Calls.mapEnd (game K L tid cur alone α obs acc)
    rintro events u ((⟨F,o,rs,fun_,last,stk,done_,out,log⟩ | ⟨_,_,stop,_⟩) | ⟨_,_,fault,_⟩)
    · have noTimers : NoArmedTimer o.store := by
        obtain ⟨_,_,_,_,_,_,r,post,store⟩ := out
        rw [store]; exact (WriterCase.postReturn r post).2.2
      exact CallsEnd.of_returnThread ⟨F,fun_,last,stk,done_⟩ ⟨out.1,noTimers,out⟩ log
    · exact stop.elim
    · exact fault.elim

end ProvableZdr.Llama2c.Musl.Stdio.ExitFile
