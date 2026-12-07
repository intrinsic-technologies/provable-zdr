import ProvableZdr.Llama2c.Musl.Fmt.Print.PadPath
import ProvableZdr.Llama2c.Musl.Fmt.Print.Label

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

structure PadBoundary (c : Call) (mid : CFG.Output Value KernelData Reg.count) : Prop where
  footer : PadFooter c (padBase c) mid.store
  timer : NoArmedTimer mid.store

def padSpec (s : FileSink) (writer : CallsSpec true) : CallsSpec true where
  Ctx := LabelContext writer
  size a := a.limit
  pre a v m := a.caller.Holds v m ∧ a.caller.Returnable ∧ PadEntry a.caller ∧
    ∀ d, PadWriterChild a.caller (padBase a.caller) d →
      writer.size (a.write d)≤a.limit ∧ writer.pre (a.write d) d.args d.mem ∧
      s.Emits (word a.caller.args 7) [] a.caller.mem d.mem ∧
      ∀ mid log, writer.post (a.write d) mid log →
        d.Returns mid ∧ PadBoundary a.caller mid ∧
          ((memLoad mid.store (word a.caller.args 7) 32 &&& 32)=0 →
            s.Emits (word a.caller.args 7) [48] d.mem mid.store)
  post a o log := a.caller.Returns o ∧ ∃ d mid, PadWriterChild a.caller (padBase a.caller) d ∧
    writer.post (a.write d) mid log ∧ o.store=mid.store ∧ o.values[22]=mid.values[22] ∧
    NoArmedTimer o.store ∧ ((memLoad o.store (word a.caller.args 7) 32 &&& 32)=0 →
      s.Emits (word a.caller.args 7) [48] a.caller.mem o.store)
  exit a tid t log := ∃ d, PadWriterChild a.caller (padBase a.caller) d ∧ writer.exit (a.write d) tid t log
  faultMap := writer.faultMap
  fault K a tid t log := ∃ d, PadWriterChild a.caller (padBase a.caller) d ∧ writer.fault K (a.write d) tid t log

/-- Explicit-budget version of `padContract`, avoiding existential `Classical.choose`
    overhead when callers supply a concrete `__fwritex` budget. -/
theorem padBudget (s : FileSink) {writer : CallsSpec true} {limit b : Nat}
    (budget : CallsBudgetAt image "__fwritex" writer limit b) :
    CallsBudgetAt image "pad.part.0" (padSpec s writer) limit (49+(b+(7+1))) := by
  intro a v m sz hp stack
  obtain ⟨⟨rfl,rfl⟩,ret,entry,ready⟩ := hp
  change LabelContext writer at a
  obtain ⟨d,child,path⟩ := padWritePath a.caller entry
  obtain ⟨bound,pre,quiet,footer⟩ := ready d child
  obtain ⟨u,entered,body⟩ := budget (a.write d) d.args d.mem (Nat.le_trans bound sz) pre (padWriterFrame::stack)
  have small : Thread.enterFn image "__fwritex" d.args d.mem [padWriterFrame]=
      some (Fwritex.block 0 Fn.__fwritex.b0 d.args d.mem [padWriterFrame]) := by
    rw [Thread.enterFn_of_func Fwritex.lookup]; rfl
  have full : Thread.enterFn image "__fwritex" d.args d.mem (padWriterFrame::stack)=
      some (Fwritex.block 0 Fn.__fwritex.b0 d.args d.mem (padWriterFrame::stack)) := by
    rw [Thread.enterFn_of_func Fwritex.lookup]; rfl
  obtain rfl := Option.some.inj (entered.symm.trans full)
  have route := Direction.prefixUnder (path _ small) stack
  have start : Thread.enterFn image "pad.part.0" a.caller.args a.caller.mem stack=
      some (padAt 0 Fn.pad_part_0.b0 a.caller.args a.caller.mem stack) := by
    rw [Thread.enterFn_of_func lookupPad]; rfl
  refine ⟨_,start,?_⟩
  intro K L tid current only α obs acc
  obtain ⟨back,eq⟩ := (child.footprint entry.room).eq
  have nested := (show CallsTaskEntry a.caller.mem tid from ⟨current,only⟩).of_tasks
    (m':=d.mem) (by rw [eq]) (by rw [eq])
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (padSpec s writer) a stack tid obs acc)
      (b+(7+1)) acc (Fwritex.block 0 Fn.__fwritex.b0 d.args d.mem (padWriterFrame::stack)) := by
    apply Calls.resumeOrStop (b:=7) (body K L tid nested.current nested.alone α obs acc) nested
    · intro mid log written _
      obtain ⟨abi,f,bytes⟩ := footer mid log written
      obtain ⟨o,done_,outer,store,df⟩ := padFinish child ret abi f.footer
      refine ⟨_,padResume abi child.ret stack,?_⟩
      apply CallReturn.segment done_ rfl stack f.timer (fun loc => loc "pad.part.0" _ 10 _ lookupPad rfl)
      intro w end_
      apply CallsEnd.of_returnThread end_ _ rfl
      refine ⟨outer,d,mid,child,written,store,df,store ▸ f.timer,?_⟩
      rw [store]
      exact fun clear => s.append quiet (bytes clear)
    · intro w log stopped past; exact .inl (.inr ⟨stopped,log,⟨d,child,past⟩,rfl⟩)
    · intro w log fault past; exact .inr ⟨fault,log,⟨d,child,past⟩,rfl⟩
  obtain ⟨j,hj,steps⟩ := route
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) steps tail_).mono (by omega)

/-- In the integer-zero case the nested pad helper makes exactly one
writer call with one byte. The writer's exit and fault outcomes propagate. -/
theorem padContract (s : FileSink) {writer : CallsSpec true} (run : SatisfiesCalls image "__fwritex" writer) :
    SatisfiesCalls image "pad.part.0" (padSpec s writer) := by
  intro limit
  obtain ⟨b,budget⟩ := run limit
  exact ⟨49+(b+(7+1)), padBudget s budget⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
