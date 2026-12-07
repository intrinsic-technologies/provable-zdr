import ProvableZdr.Llama2c.ChatLoop.Output.PipeFree
import ProvableZdr.Llama2c.ChatLoop.Public.State

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Mallocng Loop Output

/-- Facts at the selected putchar's return needed by the final free. The
    register and heap arguments refer to this invocation's returned values. -/
structure LastPrinted (a : Activation) (tokens : BitVec 64) (H : HeapState)
    (p : Call) (m : KernelData) (o : Out) (io : Replies) : Prop where
  abi : p.Returns o
  history : history.holds io
  fee : pipeSpent a.launch o.store ≤ pipeSpent a.launch m + 1
  memory : ∃ phase epoch user, PipeMemoryAt a.launch (a.loop tokens) o.store H phase epoch user
  alive : a.persistent o.store
  free : ∀ c, Epilogue.Tail a.caller c o.values o.store tokens →
    HeapPre ⟨c,a.env,H,a.tp,a.finalKeep⟩ c.args c.mem freeScratch none
  main : ∀ c ret J, Epilogue.Tail a.caller c o.values o.store tokens →
    HeapPost ⟨c,a.env,H,a.tp,a.finalKeep⟩ ret J freeScratch none →
    J.allocs=H.allocs.filter (·.1 != tokens) → BytesKept c.mem ret.store J.allocs →
    ∃ t sorted, MainData a.env a.session.ckpt J ret t sorted

/-- Select a bounded native putchar for the actual newline CALL. The three
    ordinary stdout paths differ in their FILE entry layout and transcript. -/
def LastPutchar (a : Activation) (tokens : BitVec 64) (H : HeapState) (v : Regs) (m : KernelData) :=
  ∀ p, Newline.Args .trailing v m p → ∃ S : CallsSpec true, ∃ key : S.Ctx, ∃ limit n : Nat,
    CallsBudgetAt Img.image "putchar" S limit n ∧ S.size key ≤ limit ∧ n ≤ 157 ∧ S.pre key p.args p.mem ∧
    (∀ o rs, S.post key o rs → LastPrinted a tokens H p m o rs) ∧
    (∀ tid u rs, ¬ S.exit key tid u rs) ∧ (∀ K tid u rs, ¬ S.fault K key tid u rs)

/-- Terminal finish against an explicit heap witness `H` for the reached
    `PipeMemoryAt`, exposing both `a.persistent` and `PipeStdioInv` at the tail
    `free` call site in `Public.Normal.mainFrame`. -/
theorem pipeFinishAt {K : Knows} {L : Lifting Img.image K} {α : Type} {obs : KernelState → Decision → List α}
    {base acc : List α} {a tokens v m H phase epoch user} (A : HeapContracts Img.image replyRule) (st : Frames)
    (state : PipeState a.launch (a.loop tokens) 512 v m)
    (mem : PipeMemoryAt a.launch (a.loop tokens) m H phase epoch user)
    (log : Logged obs base acc)
    (buf : (0x4177e0,1032) ∈ a.finalKeep) (files : ∀ p ∈ [stdin,stdout,stderr], (p,Musl.Stdio.fileBytes) ∈ a.finalKeep)
    (layout : LastPutchar a tokens H v m) :
    CallsSegment L a.tid obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) finishCost acc (Limit.finalLine v m st) := by
  have slot : Musl.Fmt.Region m (word v 4-8) 8 := by rw [state.stack]; simpa using mem.room.sub 0 8 (by decide) (by decide)
  obtain ⟨p,⟨j,cost,path⟩,args⟩ := Newline.toCall .trailing v m st slot
  obtain ⟨S,key,limit,n,budget,size,bound,pre,post,stop,fault⟩ := layout p args
  obtain ⟨t,entered,run⟩ := budget key p.args p.mem size pre (Newline.frames .trailing st)
  obtain rfl := Option.some.inj (entered.symm.trans (Newline.entry .trailing p st))
  obtain ⟨back,stored⟩ := (KeptBytes.store m (word v 4-8) (Newline.pc .trailing)).eq
  have atCall := mem.task.of_tasks (m':=p.mem) (by rw [args.mem,stored]) (by rw [args.mem,stored])
  let Q := (CallsEnd Img.image outcomes a st a.tid obs base · · K)
  have resumed : CallsSegment L a.tid obs Q (n+(Epilogue.freeBudget replyRule+9+1)) acc (Newline.called .trailing p st) := by
    apply Calls.resumeOrStop (b:=Epilogue.freeBudget replyRule+9) (run K L a.tid atCall.current atCall.alone α obs acc) atCall
    · intro printed io result _
      have saved := post printed io result
      obtain ⟨phase',epoch',user',mem'⟩ := saved.memory
      have rsp : word printed.values 4=Alloc.sp a.caller := by
        rw [saved.abi.2.1,args.rsp,BitVec.sub_add_cancel]; exact state.stack
      have ctrl := saved.abi.2.2.2.2.2.2.2.2.trans (args.controls.trans state.controls)
      refine ⟨_,Newline.resume args saved.abi st,?_⟩
      apply Epilogue.pipeFree A (Llama2c.heapReplyRule _) st mem' rsp ctrl buf files saved.free
      intro c out rs u J tail atRet abi trace hp allocs kept errno rem spent
      obtain ⟨table,sorted,main⟩ := saved.main c out J tail hp (by rw [← (show word c.args 7=tokens from tail.arg)]; exact allocs) kept
      obtain ⟨xs,hist,eq⟩ := log
      have allowed := history.append (history.append hist saved.history) trace.allowed
      have finalCap := ChatLoop.total (pos:=512) (by decide) state.spent (show 1≤1 from Nat.le_refl _)
      have tls : word out.values 53 = a.tp :=
        (congrArg Prod.fst hp.returns.2.2.2.2.2.2.2.2).trans (saved.free c tail).fs
      apply CallsEnd.of_returnThread (rs:=(xs++io)++rs) atRet
      · exact ⟨abi,allowed,(by rw [spent]; exact Nat.le_trans saved.fee finalCap),rem,c,H,tokens,xs++io,rs,J,table,sorted,rfl,
          mem'.allocated,tail.arg,trace,hp,allocs,kept,⟨main,errno,tls⟩,
          ⟨tail.mem ▸ saved.alive, tail.mem ▸ mem'.stdio, tail.mem ▸ mem'.heap, tail.stack⟩⟩
      · simp only [eq,callsObserved,List.flatMap_append,List.append_assoc]
    · intro u rs _ impossible; exact (stop a.tid u rs impossible).elim
    · intro u rs _ impossible; exact (fault K a.tid u rs impossible).elim
  apply (CallsInvariant.steps (fun loc => loc "chat" _ 46 _ ForwardSite.lookup rfl) path resumed).mono
  unfold finishCost; omega

/-- The terminal companion to PipePaths.position. Charge the single LF, pop
    the actual putchar frame and tail-call free with the saved token pointer. -/
theorem pipeFinish {K : Knows} {L : Lifting Img.image K} {α : Type} {obs : KernelState → Decision → List α}
    {base acc : List α} {a tokens v m} (A : HeapContracts Img.image replyRule) (st : Frames)
    (state : PipeState a.launch (a.loop tokens) 512 v m) (log : Logged obs base acc)
    (buf : (0x4177e0,1032) ∈ a.finalKeep) (files : ∀ p ∈ [stdin,stdout,stderr], (p,Musl.Stdio.fileBytes) ∈ a.finalKeep)
    (layout : ∀ H phase epoch user, PipeMemoryAt a.launch (a.loop tokens) m H phase epoch user →
      LastPutchar a tokens H v m) :
    CallsSegment L a.tid obs (CallsEnd Img.image outcomes a st a.tid obs base · · K) finishCost acc (Limit.finalLine v m st) := by
  obtain ⟨H,phase,epoch,user,mem⟩ := state.memory
  exact pipeFinishAt A st state mem log buf files (layout H phase epoch user mem)

end ProvableZdr.Llama2c.ChatLoop.Public
