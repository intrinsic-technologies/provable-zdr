import ProvableZdr.Llama2c.Musl.Stdio.PrintCall
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- One concrete vfprintf register vector, obtained by running the variadic
wrapper. Its stack-independent entry trace identifies the formatter context. -/
structure Arrived (c : Call) (x : Bool) (inner : Call) : Prop where
  child : Child c x inner
  path : ∃ t u, Thread.enterFn image (name x) c.args c.mem []=some t ∧
    Thread.enterFn image "vfprintf" inner.args inner.mem (frames x [])=some u ∧ StepsLe image 18 t u

theorem arrival {c} (entry : Entry c) (x : Bool) : ∃ inner, Arrived c x inner := by
  obtain ⟨t,inner,start,child,reach⟩ := route entry x []
  have found : ∃ u, Thread.enterFn image "vfprintf" inner.args inner.mem (frames x [])=some u := by
    rw [Thread.enterFn_of_func Vfprintf.lookup]; exact ⟨_,rfl⟩
  obtain ⟨u,entered⟩ := found
  exact ⟨inner,child,t,u,start,entered,reach _ entered⟩

theorem Arrived.under {c x inner} (past : Arrived c x inner) (s : List (Frame KernelData)) :
    ∃ t u, Thread.enterFn image (name x) c.args c.mem s=some t ∧
      Thread.enterFn image "vfprintf" inner.args inner.mem (frames x s)=some u ∧ StepsLe image 18 t u := by
  obtain ⟨t,u,outer,body,n,bound,path⟩ := past.path
  have run := path.append s
  rw [Thread.enterFn_stack_eq outer,Thread.enterFn_stack_eq body,List.nil_append] at run
  refine ⟨t.withStack s,u.withStack (frames x s),?_,?_,n,bound,run⟩
  · rw [Thread.enterFn_stack (stack:=[]) s,outer]; rfl
  · rw [Thread.enterFn_stack (stack:=frames x []) (frames x s),body]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Print
