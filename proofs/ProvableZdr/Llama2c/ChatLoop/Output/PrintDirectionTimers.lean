import ProvableZdr.Llama2c.ChatLoop.Output.PrintDirection
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfBufferedTimers
import ProvableZdr.Llama2c.Musl.Stdio.PrintPublicTimers
import ProvableZdr.Llama2c.Musl.Fmt.Print.StdoutTimers

namespace ProvableZdr.Llama2c.ChatLoop.Output.Formatter
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Musl.Stdio

open Vfprintf in
theorem directedVfprintfWithTimers (state : KernelState) (owner : Tid) (first : Bool) {dry : FnSpec KernelData} {B : dry.Ctx → Nat}
    (inspect : SatisfiesWithin image "printf_core" dry B) {body : CallsSpec true} (flag : CoreDirection body)
    {limit n} (render : CallsBudgetAt image "printf_core" body limit n) :
    CallsBudgetAt image "vfprintf" (Musl.Stdio.withDirection (bufferedSpecWithTimers state owner B body first) FormatContext.caller)
      limit (limit+n+(if first then 107 else 71)) := by
  rintro a _ _ size ⟨⟨rfl,rfl⟩,g⟩ st
  obtain ⟨t,checked,d,w,start,found,dmem,dryCall,parsed,regs,path⟩ := dryPhase inspect g.inspect st
  obtain ⟨accepted,room,curEq,taskEq⟩ := g.checked d found dmem dryCall checked parsed
  rw [accepted,ite_eq_right (by decide)] at path
  obtain ⟨actual,u,child,bp,mem,entered,front⟩ := renderRoute regs room st
  have route := path.trans front
  have reached : Arrived a.caller actual 19 OutputSite.buffered.pc := ⟨st,t,u,_,start,entered,route⟩
  have active : AtRender a actual first := ⟨d,checked,found,dmem,parsed,child,bp,mem,reached⟩
  obtain ⟨bounded,pre,after_⟩ := g.output d found dmem dryCall checked parsed actual child bp mem reached
  change a.drySize+a.outputSize≤limit at size
  obtain ⟨z,enterCore,run⟩ := render (a.render actual) _ _ (by omega) pre (frame 19 OutputSite.buffered.pc::st)
  obtain rfl := Option.some.inj (entered.symm.trans enterCore)
  obtain ⟨_,fr⟩ := renderFrame first a.caller checked.store
  obtain ⟨_,eq⟩ := fr.eq
  have entryDF := Output.Direction.toChild start entered route
  have drySize := g.dryBound d found dmem dryCall
  obtain ⟨j,cost,hops⟩ := route
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have current : CallsTaskEntry actual.mem tid := (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks
    (by rw [mem,eq]; exact curEq) (by rw [mem,eq]; exact taskEq)
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (Musl.Stdio.withDirection (bufferedSpecWithTimers state owner B body first) FormatContext.caller)
      a st tid obs acc) (n+(20+1)) acc u := by
    apply Calls.resumeOrStop (b:=20) (run K L tid current.current current.alone α obs acc)
      (enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered) ▸ current)
    · intro mid rs post _
      obtain ⟨abi,footer,slot,quiet⟩ := after_ mid rs post
      obtain ⟨o,ep,ret,result,store⟩ := bufferedReturn child bp abi footer
      have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Vfprintf.lookup
        (b:=19) (body:=Fn.vfprintf.b19 place_vfprintf) rfl ep
      obtain ⟨_,saved⟩ := (KeptBytes.store mid.store (stream a.caller)
        (memLoad mid.store (stream a.caller) 32 ||| memLoad mid.store (errSlot a.caller) 32)).eq
      have atRet : ReachableTimersQuiet {state with external:=o.store} owner := by
        rw [store]; unfold restored; rw [saved]; exact quiet
      refine ⟨_,outputResume .buffered child mem room.link abi st,?_⟩
      apply CallReturn.segmentReturning ep rfl st (fun loc => loc "vfprintf" _ 19 _ Vfprintf.lookup rfl)
      intro u k elapsed last
      exact CallsEnd.of_returnThread last ⟨⟨ret,d,checked,actual,mid,found,dmem,parsed,child,mem,post,bp,reached,store ▸ elapsed,slot,
        expiredReachableTimers (s:={state with external:=o.store}) elapsed atRet,result,dryCall⟩,outDF.trans ((flag _ _ _ _ _ pre post).trans entryDF)⟩ rfl
    · exact fun u rs stop h => .inl (.inr ⟨stop,rs,⟨actual,active,h⟩,rfl⟩)
    · exact fun u rs fault h => .inr ⟨fault,rs,⟨actual,active,h⟩,rfl⟩
  apply (CallsInvariant.steps (fun loc => loc.enterFn start) hops tail_).mono
  cases first <;> simp_all only [Bool.false_eq_true,↓reduceIte] <;> omega

/-- Supply a directed public printf for both stdout orientations using the
    same two core contracts and decision counts as the public wrappers. -/
theorem directedPrintfWithTimers (state : KernelState) (owner : Tid) (first : Bool) {dry : FnSpec KernelData} {B : dry.Ctx → Nat}
    (inspect : SatisfiesWithin image "printf_core" dry B) {body : CallsSpec true} (flag : CoreDirection body)
    {limit n} (render : CallsBudgetAt image "printf_core" body limit n) :
    CallsBudgetAt image "printf" (Musl.Stdio.withDirection (Print.wrapWithTimers false (Vfprintf.bufferedSpecWithTimers state owner B body first)) Print.Context.caller)
      limit (limit+n+(if first then 107 else 71)+21) := by
  rintro a _ _ size ⟨⟨rfl,rfl⟩,entry,arrived,ready,after_⟩ st
  obtain ⟨t,u,start,entered,j,cost,hops⟩ := arrived.under st
  have entryDF := Output.Direction.toChild start entered (show StepsLe image 18 t u from ⟨j,cost,hops⟩)
  obtain ⟨z,enterBody,run⟩ := directedVfprintfWithTimers state owner first inspect flag render a.formatter _ _ size ready (Print.frames false st)
  obtain rfl := Option.some.inj (entered.symm.trans enterBody)
  obtain ⟨_,eq⟩ := (Print.frame a.caller false).eq
  have mem := arrived.child.memory.trans eq
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have current : CallsTaskEntry a.inner.mem tid := (show CallsTaskEntry a.caller.mem tid from ⟨cur,only⟩).of_tasks
    (by rw [mem]) (by rw [mem])
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image
      (Musl.Stdio.withDirection (Print.wrapWithTimers false (Vfprintf.bufferedSpecWithTimers state owner B body first)) Print.Context.caller) a st tid obs acc)
      ((limit+n+(if first then 107 else 71))+(2+1)) acc u := by
    apply Calls.resumeOrStop (b:=2) (run K L tid current.current current.alone α obs acc)
      (enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered) ▸ current)
    · rintro mid rs ⟨post,df⟩ _
      have back := after_ mid rs post
      obtain ⟨o,ep,abi,value,store⟩ := Print.finish arrived.child back.abi back.readable back.tag entry.ret.2
      have outDF := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen (Print.lookup false)
        (b:=3) (body:=Fn.printf.b3 place_printf) rfl ep
      refine ⟨_,arrived.child.retStep entry back.abi st,?_⟩
      apply CallReturn.segmentReturning ep rfl st (fun loc => loc "printf" _ 3 _ (Print.lookup false) rfl)
      exact fun u k elapsed last => CallsEnd.of_returnThread last ⟨⟨abi,mid,arrived,post,value,store ▸ elapsed⟩,
        outDF.trans (df.trans ((congrArg (fun v : Regs => v[22]) ready.1.1.symm).trans entryDF))⟩ rfl
    · exact fun u rs stop h => .inl (.inr ⟨stop,rs,h,rfl⟩)
    · exact fun u rs fault h => .inr ⟨fault,rs,h,rfl⟩
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) hops tail_).mono (by omega)

/-- The direction-preserving contract requested by the earlier prompt
    guide games, for the concrete buffered formatter in either orientation. -/
theorem publicContractWithTimers (state : KernelState) (owner : Tid) (first : Bool) {dry : FnSpec KernelData} {B : dry.Ctx → Nat}
    (inspect : SatisfiesWithin image "printf_core" dry B) {body : CallsSpec true} (flag : CoreDirection body)
    (render : SatisfiesCalls image "printf_core" body) : SatisfiesCalls image "printf"
      (Calls.FileDirection.spec true (Print.wrapWithTimers false (Vfprintf.bufferedSpecWithTimers state owner B body first)) Print.Context.caller) := by
  intro limit
  obtain ⟨n,h⟩ := render limit
  exact ⟨_,directedPrintfWithTimers state owner first inspect flag h⟩

/-- The concrete stdout core preserves DF on both the emitting path and the sticky-error path. -/
theorem stdoutCoreDirection (state : KernelState) (owner : Tid) (sink : Musl.Fmt.FileSink)
    (writer : CallsSpec true) (t : Musl.Fmt.Print.StdoutFormat) :
    CoreDirection (Musl.Fmt.Print.stdoutSpecWithTimers state owner sink writer t) := by
  intro a v m o rs pre post
  obtain ⟨⟨rfl,rfl⟩,_,_,_⟩ := pre
  rcases post with ⟨k,elapsed,end_,rest⟩ | ⟨_,sticky⟩
  · exact end_.2.2
  · exact sticky.direction

end ProvableZdr.Llama2c.ChatLoop.Output.Formatter
