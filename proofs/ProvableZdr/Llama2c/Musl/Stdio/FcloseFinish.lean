import ProvableZdr.Llama2c.Musl.Stdio.FcloseSpec

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- After __stdio_close, every accepted allocator reply returns to fclose's
epilogue. Its observations follow the descriptor-close event in order. -/
theorem releaseBudget {K : Knows} {L : Lifting image K} {tid limit n} {α : Type} (obs : KernelState → Decision → List α)
    (base : List α) (s : List (Frame KernelData)) {a : Context} {mid rs}
    (free : CallsBudgetAt image "free" (Mallocng.freeSpec (FileHeap.rule tid)) limit n)
    (ok : 0≤limit) (h : Ready a) (closed : ClosedAt a tid mid rs) (live : Live a.caller mid.values)
    (status : word mid.values 5=0) (ax : word mid.values 0=0) (dfMid : mid.values[22]=a.caller.args[22]) (tasks : CallsTaskEntry mid.store tid) (nt : NoArmedTimer mid.store) :
    CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (n+64)
      (base++callsObserved obs rs) (block 3 Fn.fclose.b3 mid.values mid.store s) := by
  obtain ⟨rep,room⟩ := h.release tid mid rs closed
  obtain ⟨inner,w,t,enter,path,args,r,bp,flag⟩ := releasePathDF live rep h.regular ax room s
  rw [status] at bp
  obtain ⟨pre,footer,keep⟩ := h.heap tid mid rs closed inner w args r bp (flag.trans dfMid)
  have arg : word inner.args 7=fp a.caller := args.arg _ rfl
  have owned : FileHeap.owns a.H inner.mem (word inner.args 7) allocationBytes := by rw [arg]; exact h.owned
  have task := freeTask tasks args
  obtain ⟨g,ent,run⟩ := free (a.heap inner) inner.args inner.mem ok (FileHeap.free_pre pre task.current (.inr owned)) (frame 22 Hook.file.pc::s)
  obtain rfl := Option.some.inj (enter.symm.trans ent)
  have tail_ : CallsSegment L tid obs (CallsEnd (K:=K) image (spec tid) a s tid obs base) (n+7)
      (base++callsObserved obs rs) t := by
    apply (run K L tid task.current task.alone α obs (base++callsObserved obs rs)).thenNext (b:=7)
    intro events state boundary
    rcases boundary.returnOrStop with ⟨out,heapEvents,returned,post,rfl⟩|⟨_,_,stop,_⟩
    · obtain ⟨o,H',finish_,abi,result,store,width,heap,kept,removed_,allowed⟩ := afterFree footer pre.inv args r post
      have fixed := repairedAfterFree keep room.links args heap (store ▸ kept) (store ▸ removed_)
      have pc := args.guard room.free
      have resume : Thread.ret image (frame 22 Hook.file.pc::s) out=.next (block 22 Fn.fclose.b22 out.values out.store s) := by
        have tag : out.tag=some ⟨64,Hook.file.pc⟩ := heap.returns.1.trans (congrArg (fun p => some (⟨64,p⟩ : Value)) pc)
        rw [Thread.ret_call_of_accepts (guard:=some ⟨64,Hook.file.pc⟩) (by rw [tag]; decide),Thread.enter_of_func lookup]; rfl
      apply CallsStep.step (returned.step.trans resume)
      have quiet := Fdopen.quietAfterHeap heap (afterUnlinkTimer nt args)
      apply CallReturn.segment finish_ rfl s quiet (fun loc => loc "fclose" _ 22 _ lookup rfl)
      intro z ending
      apply CallsEnd.of_returnThread (rs:=rs++heapEvents) ending
      · have start : Thread.enter image "fclose" 22 out.values out.store [] =
            some (block 22 Fn.fclose.b22 out.values out.store) := by
          rw [Thread.enter_of_func lookup]; rfl
        refine ⟨abi,by rw [result,bp]; rfl,⟨?_,width,by rw [store]; exact quiet⟩,mid,rs,heapEvents,w,inner,out,H',rfl,closed,args,heap,
          store,store ▸ fixed,kept,removed_,allowed⟩
        rw [Direction.within (by decide) start finish_]
        exact heap.df
      · simp [callsObserved,List.flatMap_append,List.append_assoc]
    · exact False.elim stop
  obtain ⟨j,cap,steps⟩ := path
  exact (CallsInvariant.steps (fun loc => loc "fclose" _ 3 _ lookup rfl) steps tail_).mono (by omega)

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
