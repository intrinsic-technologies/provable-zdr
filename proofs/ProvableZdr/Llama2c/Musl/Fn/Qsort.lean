import ProvableZdr.Llama2c.Musl.Fn.QsortCall
import ProvableZdr.Llama2c.Musl.Fn.SortDispatch
import ProvableZdr.Llama2c.Musl.Fn.Tail

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem vocabAt {a b m keys L} (base : (header b).base=(header a).base)
    (stack : bottom b=bottom a) (d : Vocab a m keys L) : Vocab b m keys L := by
  obtain ⟨rd,wr,sep,element,strings,immutable,short⟩ := d
  refine ⟨?_,?_,?_,?_,?_,?_,short⟩ <;> simp only [base,stack] <;> assumption

def publicSpec : FnSpec KernelData where
  Ctx := Release
  pre c v m := c.Holds v m ∧ word v 6=32000 ∧ word v 2=16 ∧ word v 1=0x401560 ∧
    Stack c.toCall ∧ Vocab c.toCall c.mem c.keys c.maxLength ∧ c.ret.toNat<Memory.userLimit ∧ c.args[22].get 1=0
  post c o := sortSpec.post c o

/-- The public release qsort installs the actual comparator thunk, executes
both smoothsort loops and returns through the original caller's return slot. -/
theorem publicWithin : SatisfiesWithin image "qsort" publicSpec (fun c => 3+sortBound c) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,count,width,cmp,stack,vocab,low,direction⟩
  obtain ⟨t,u,w,entry,child,dispatch,keep,df,base,n,width',thunk,ctx⟩ :=
    SortDispatch.qsort_dispatch_df c.args c.mem []
  let inner : Release := ⟨⟨w,c.mem⟩,c.keys,c.maxLength⟩
  have sp : inner.rsp=c.rsp := congrArg (Value.get 64) keep.2.1
  have bottomEq : bottom inner.toCall=bottom c.toCall := congrArg (·-2288) sp
  have baseEq : (header inner.toCall).base=(header c.toCall).base := base
  have ready : Stack inner.toCall := by
    refine ⟨sp ▸ stack.low,bottomEq ▸ stack.read,bottomEq ▸ stack.write,stack.injective,sp ▸ stack.aligned⟩
  have ret : inner.ret=c.ret := congrArg (fun p => memLoad c.mem p 64) sp
  have args : Args inner.toCall := ⟨n.trans count,width'.trans width,thunk,ctx.trans cmp⟩
  obtain ⟨start,o,go,run,returns,lastDF,f,data⟩ := within inner w c.mem
    ⟨⟨rfl,rfl⟩,args,ready,vocabAt baseEq bottomEq vocab,ret ▸ low,df ▸ direction⟩
  have eq : start=u := Option.some.inj (go.symm.trans child)
  subst start
  refine ⟨t,o,entry,dispatch.exec run,keep.tail_returns returns,lastDF.trans df,f,?_⟩
  obtain ⟨frame,d,copy,inside,inverse,sorted⟩ := data
  have same : sortWrites inner.toCall=sortWrites c.toCall := by simp only [sortWrites,bottomEq,baseEq]
  refine ⟨same ▸ frame,vocabAt baseEq.symm bottomEq.symm d,?_,inside,inverse,sorted⟩
  unfold Copies at copy ⊢
  simpa only [baseEq] using copy

end ProvableZdr.Llama2c.Qsort
