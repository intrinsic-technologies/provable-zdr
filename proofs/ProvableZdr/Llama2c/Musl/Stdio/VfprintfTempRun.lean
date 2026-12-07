import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempGame
import ProvableZdr.Llama2c.Musl.Stdio.PrintBuffered

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem tempBudget {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin image "printf_core" dry B)
    {body : CallsSpec true} {limit n} (render : CallsBudgetAt image "printf_core" body limit n) :
    CallsBudgetAt image "vfprintf" (tempSpec B body) limit (limit+n+194) := by
  intro a v m size pre s
  obtain ⟨⟨rfl,rfl⟩,g⟩ := pre
  obtain ⟨t,checked,d,w,ent,found,dmem,arrivedDry,parsed,r,path⟩ := dryPhase inspect g.inspect s
  have h := g.checked d found dmem arrivedDry checked parsed
  rw [h.accepted,ite_eq_right (by decide)] at path
  obtain ⟨core,u,child,bp,mem,entered,route⟩ := freshRoute .temporary r h.room s
  have arrived : TempAt a d checked core := ⟨found,dmem,arrivedDry,parsed,child,bp,mem,s,t,u,_,ent,entered,path.trans route⟩
  obtain ⟨bounded,ok,flush⟩ := g.output d checked core arrived
  change a.drySize+a.outputSize≤limit at size
  obtain ⟨z,en,game⟩ := render (a.render core) core.args core.mem (by omega) ok (frame 8 OutputSite.temporary.pc::s)
  obtain rfl := Option.some.inj (entered.symm.trans en)
  obtain ⟨_,written⟩ := freshFrame .temporary a.caller checked.store
  obtain ⟨_,eq⟩ := written.eq
  have actualMem := mem.trans eq
  have enteredMem := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have db := g.dryBound d found dmem arrivedDry
  refine ⟨t,ent,?_⟩
  intro K L tid cur only α obs acc
  have atCore : CallsTaskEntry core.mem tid := (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks
    (by rw [actualMem]; exact h.current) (by rw [actualMem]; exact h.tasks)
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (tempSpec B body) a s tid obs acc) (n+(107+1)) acc u := by
    apply Calls.resumeOrStop (b:=107) (game K L tid atCore.current atCore.alone α obs acc) (enteredMem ▸ atCore)
    · intro mid rs post tasks
      have f := flush mid rs post
      exact ⟨_,outputResume .temporary child mem h.room.link f.abi s,tempFinish arrived h post f obs acc s tasks⟩
    · intro end_ rs stop failed; exact .inl (.inr ⟨stop,rs,⟨d,checked,core,arrived,failed⟩,rfl⟩)
    · intro end_ rs fault failed; exact .inr ⟨fault,rs,⟨d,checked,core,arrived,failed⟩,rfl⟩
  obtain ⟨j,bound,steps⟩ := path.trans route
  exact (CallsInvariant.steps (fun loc => loc.enterFn ent) steps tail_).mono (by omega)

theorem tempContract {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin image "printf_core" dry B)
    {body : CallsSpec true} (render : SatisfiesCalls image "printf_core" body) : SatisfiesCalls image "vfprintf" (tempSpec B body) :=
  fun limit => let ⟨n,h⟩ := render limit; ⟨limit+n+194,tempBudget inspect h⟩

/-- The diagnostic fprintf wrapper uses the permanent stderr FILE. Only its
80-byte buffer is temporary. All writer replies stay in the public history. -/
theorem diagnostic {dry : FnSpec KernelData} {B : dry.Ctx → Nat} (inspect : SatisfiesWithin image "printf_core" dry B)
    {body : CallsSpec true} (render : SatisfiesCalls image "printf_core" body) :
    SatisfiesCalls image "fprintf" (Print.wrap true (tempSpec B body)) :=
  Print.contract true (tempContract inspect render)

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
