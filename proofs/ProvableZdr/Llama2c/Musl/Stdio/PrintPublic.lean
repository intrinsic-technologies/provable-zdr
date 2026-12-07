import ProvableZdr.Llama2c.Musl.Stdio.PrintArrival
import ProvableZdr.Llama2c.Musl.Stdio.CallReturn
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev Out := CFG.Output Value KernelData Reg.count

/-- The formatting result and ordered writer observations are carried through
the public variadic wrapper. Its own return needs one protected stack word. -/
structure Boundary (c inner : Call) (o : Out) : Prop where
  abi : inner.Returns o
  readable : Readable o.store c.rsp 8
  tag : memLoad o.store c.rsp 64=c.ret
  unarmed : NoArmedTimer o.store

structure Context (body : CallsSpec true) where
  caller : Call
  inner : Call
  formatter : body.Ctx

def wrap (x : Bool) (body : CallsSpec true) : CallsSpec true where
  Ctx := Context body
  size a := body.size a.formatter
  pre a v m := a.caller.Holds v m ∧ Entry a.caller ∧ Arrived a.caller x a.inner ∧
    body.pre a.formatter a.inner.args a.inner.mem ∧ ∀ o rs, body.post a.formatter o rs → Boundary a.caller a.inner o
  post a o rs := a.caller.Returns o ∧ ∃ mid, Arrived a.caller x a.inner ∧ body.post a.formatter mid rs ∧
    word o.values 0=word mid.values 0 ∧ o.store=mid.store
  exit a := body.exit a.formatter
  faultMap := body.faultMap
  fault K a := body.fault K a.formatter

theorem wrapBudget {body : CallsSpec true} {limit n} (x : Bool) (run : CallsBudgetAt image "vfprintf" body limit n) :
    CallsBudgetAt image (name x) (wrap x body) limit (n+21) := by
  intro a v m bound pre s
  change Context body at a
  obtain ⟨⟨rfl,rfl⟩,entry,past,ready,after_⟩ := pre
  let inner := a.inner
  have child := past.child
  obtain ⟨t,u,ent,entered,j,cost,path⟩ := past.under s
  obtain ⟨w,enterBody,body_⟩ := run a.formatter inner.args inner.mem bound ready (frames x s)
  obtain rfl := Option.some.inj (entered.symm.trans enterBody)
  obtain ⟨back,eq⟩ := (frame a.caller x).eq
  have mem : inner.mem={a.caller.mem with backing:=back} := child.memory.trans eq
  refine ⟨t,ent,?_⟩
  intro K L tid cur only α obs base
  have task : CallsTaskEntry inner.mem tid := (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks (by rw [mem]) (by rw [mem])
  have atBody := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (wrap x body) a s tid obs base) (n+(2+1)) base u := by
    apply Calls.resumeOrStop (b:=2) (body_ K L tid task.current task.alone α obs base) (atBody ▸ task)
    · intro mid rs post _
      have b := after_ mid rs post
      obtain ⟨o,steps,abi,value,store⟩ := finish child b.abi b.readable b.tag entry.ret.2
      refine ⟨_,child.retStep entry b.abi s,?_⟩
      apply CallReturn.segment steps rfl s b.unarmed (fun loc => loc (name x) _ 3 _ (lookup x) (by cases x <;> rfl))
      intro w last; exact CallsEnd.of_returnThread last ⟨abi,mid,past,post,value,store⟩ rfl
    · intro w rs stopped end_; exact .inl (.inr ⟨stopped,rs,end_,rfl⟩)
    · intro w rs fault end_; exact .inr ⟨fault,rs,end_,rfl⟩
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) path tail_).mono (by omega)

theorem contract {body : CallsSpec true} (x : Bool) (run : SatisfiesCalls image "vfprintf" body) :
    SatisfiesCalls image (name x) (wrap x body) := by
  intro limit; obtain ⟨n,h⟩ := run limit; exact ⟨n+21,wrapBudget x h⟩

end ProvableZdr.Llama2c.Musl.Stdio.Print
