import ProvableZdr.Llama2c.Musl.Fmt.Print.LabelExit
import ProvableZdr.Llama2c.Musl.Fmt.Print.Writes
import ProvableZdr.Llama2c.Musl.Stdio.FwritexEntry
import ProvableZdr.Llama2c.Musl.Stdio.Direction
import ProvableZdr.Llama2c.Calls.Segments
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio

structure LabelContext (writer : CallsSpec true) where
  caller : Call
  write : Call → writer.Ctx
  limit : Nat

structure LabelBoundary (s : FileSink) (c d : Call) (mid : CFG.Output Value KernelData Reg.count) : Prop where
  abi : d.Returns mid
  footer : LabelFooter c mid.store
  unarmed : NoArmedTimer mid.store
  bytes : (memLoad mid.store (word c.args 7) 32 &&& 32)=0 → s.Emits (word c.args 7) label d.mem mid.store

def labelSpec (s : FileSink) (writer : CallsSpec true) : CallsSpec true where
  Ctx := LabelContext writer
  size a := a.limit
  pre a v m := a.caller.Holds v m ∧ a.caller.Returnable ∧ LabelEntry a.caller ∧
    ∀ d, LabelChild a.caller d →
      writer.size (a.write d) ≤ a.limit ∧ writer.pre (a.write d) d.args d.mem ∧
      s.Emits (word a.caller.args 7) [] a.caller.mem d.mem ∧
      ∀ mid log, writer.post (a.write d) mid log → LabelBoundary s a.caller d mid
  post a o log := a.caller.Returns o ∧ ∃ d mid, LabelChild a.caller d ∧ writer.post (a.write d) mid log ∧
    o.store=mid.store ∧ word o.values 0=11 ∧ NoArmedTimer o.store ∧
    ((memLoad o.store (word a.caller.args 7) 32 &&& 32)=0 →
      FileFormatResult s .assistant [] (word a.caller.args 7) a.caller o)
  exit a tid t log := ∃ d, LabelChild a.caller d ∧ writer.exit (a.write d) tid t log
  faultMap := writer.faultMap
  fault K a tid t log := ∃ d, LabelChild a.caller d ∧ writer.fault K (a.write d) tid t log

private theorem labelBudget {s writer limit b} (run : CallsBudgetAt image "__fwritex" writer limit b) :
    CallsBudgetAt image "printf_core" (labelSpec s writer) limit (380+(b+(124+1))) := by
  intro a v m sz hp stack
  obtain ⟨⟨rfl,rfl⟩,ret,entry,ready⟩ := hp
  change LabelContext writer at a
  obtain ⟨d,child,pc,path⟩ := labelWrite a.caller entry
  obtain ⟨bound,pre,quiet,footer⟩ := ready d child
  obtain ⟨u,entered,body⟩ := run (a.write d) d.args d.mem (Nat.le_trans bound sz) pre (literalFrame::stack)
  have small : Thread.enterFn image "__fwritex" d.args d.mem [literalFrame] =
      some (Fwritex.block 0 Fn.__fwritex.b0 d.args d.mem [literalFrame]) := by
    rw [Thread.enterFn_of_func Fwritex.lookup]; rfl
  have full : Thread.enterFn image "__fwritex" d.args d.mem (literalFrame::stack) =
      some (Fwritex.block 0 Fn.__fwritex.b0 d.args d.mem (literalFrame::stack)) := by
    rw [Thread.enterFn_of_func Fwritex.lookup]; rfl
  obtain rfl := Option.some.inj (entered.symm.trans full)
  have route := Direction.prefixUnder (path _ small) stack
  have start : Thread.enterFn image "printf_core" a.caller.args a.caller.mem stack =
      some (coreAt 0 Fn.printf_core.b0 a.caller.args a.caller.mem stack) := by
    rw [Thread.enterFn_of_func lookupCore]; rfl
  refine ⟨_,start,?_⟩
  intro K L tid current only α obs acc
  obtain ⟨back,eq⟩ := child.writes.eq
  have nested := (show CallsTaskEntry a.caller.mem tid from ⟨current,only⟩).of_tasks
    (m':=d.mem) (by rw [eq]) (by rw [eq])
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (labelSpec s writer) a stack tid obs acc)
      (b+(124+1)) acc (Fwritex.block 0 Fn.__fwritex.b0 d.args d.mem (literalFrame::stack)) := by
    apply Calls.resumeOrStop (b:=124) (body K L tid nested.current nested.alone α obs acc) nested
    · intro mid log written _
      have facts := footer mid log written
      obtain ⟨o,done_,abi,store,count⟩ := labelFinish child ret facts.abi facts.footer
      refine ⟨_,literalResume facts.abi pc stack,?_⟩
      apply CallReturn.segment done_ rfl stack facts.unarmed (fun loc => loc "printf_core" _ 19 _ lookupCore rfl)
      intro w end_
      apply CallsEnd.of_returnThread end_ _ rfl
      refine ⟨abi,d,mid,child,written,store,count,store ▸ facts.unarmed,?_⟩
      intro clear
      have bytes := facts.bytes (store ▸ clear)
      refine ⟨abi,?_,?_⟩
      · rw [store]; exact (by simpa [label,renderTemplate] using s.append quiet bytes)
      · change word o.values 0 = u64 label.length
        rw [labelLength,count]; decide
    · intro w log stopped past; exact .inl (.inr ⟨stopped,log,⟨d,child,past⟩,rfl⟩)
    · intro w log fault past; exact .inr ⟨fault,log,⟨d,child,past⟩,rfl⟩
  obtain ⟨j,hj,steps⟩ := route
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) steps tail_).mono (by omega)

/-- The assistant label performs exactly one write. A successful FILE result
has its eleven bytes and return count. The writer supplies its normal, exit
and fault behavior at the actual nested call. -/
theorem labelContract (s : FileSink) {writer : CallsSpec true} (run : SatisfiesCalls image "__fwritex" writer) :
    SatisfiesCalls image "printf_core" (labelSpec s writer) := by
  intro limit
  obtain ⟨b,ok⟩ := run limit
  exact ⟨_,labelBudget ok⟩

end ProvableZdr.Llama2c.Musl.Fmt.Print
