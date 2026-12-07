import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Stages

namespace ProvableZdr.Llama2c.Parts.Encode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativeEncode
open Llama2c.BuildTokenizer.Encode Musl.Stdio

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace FinishScratchFree

/-- Translate the non-null tokenizer field from the free caller frame into the
    row's main-frame coordinates. -/
private theorem sorted {l ds H t m J phase epoch user}
    (ctx : Context l ds H t)
    (frame : BuildTokenizer.Encode.CallerFrame (t.ec l ds H) m J phase epoch user) :
    memLoad m (mainBase (atPrefix l ds) + 384) 64 ≠ 0 := by
  have nz := frame.sortedNonNull
  change memLoad m (word (chatCaller (atPrefix l ds)).args 6 + 16) 64 ≠ 0 at nz
  rw [ctx.tokenizer,BitVec.add_assoc] at nz
  exact nz

/-- The next position consumes only the remaining scratch reserve since
    the installed index survives the release. -/
private theorem reserve {l ds H t m J phase epoch user}
    (ctx : Context l ds H t)
    (frame : BuildTokenizer.Encode.CallerFrame (t.ec l ds H) m J phase epoch user) :
    encodeReserveAt (t.ec l ds H).loop.sortedSlot (t.pos + 1) m J := by
  have slot : (t.ec l ds H).loop.sortedSlot = mainBase (atPrefix l ds) + 384 := by
    change (chatCaller (atPrefix l ds)).rsp + 8 + 384 = _
    rw [chatCaller_rsp]
    rfl
  rw [slot]
  exact encodeReserve.ofRemainder frame.dataRoom (Nat.lt_succ_self t.pos) (sorted ctx frame)

/-- Restore the loop memory using the allocation carried by the actual free
    post. The kept stack count and the surviving array supply all token cells. -/
private theorem loopMemory {l ds H t m J phase epoch user ids}
    (ctx : Context l ds H t)
    (frame : BuildTokenizer.Encode.CallerFrame (t.ec l ds H) m J phase epoch user)
    (owned : (t.tokens,4608) ∈ J.allocs)
    (heap : HeapInv (heapEnv l) m J) (sys : HeapSys m) (inj : AllInjective m)
    (stored : Stored m t.tokens (Alloc.sp (chatCaller (atPrefix l ds)) + 92) ids)
    (valid : Sequence ids) (cap : ids.length ≤ 1152) :
    Loop.ReservedPipeMemoryAt l (t.ec l ds H).loop m J phase epoch user (t.pos+1) := by
  have cells := stored.chat valid cap
  have state : Loop.Storage (t.ec l ds H).loop m J (Output.VisitTimers epoch) user := {
    room := frame.room
    steps := frame.steps
    saves := frame.saves
    array := frame.pointers 8 _ (by simp)
    transformer := frame.pointers 24 _ (by simp)
    tokenizer := frame.pointers 32 _ (by simp)
    previousUser := frame.pointers 16 _ (by simp)
    rendered := frame.pointers 48 _ (by simp)
    format := frame.pointers 56 _ (by simp)
    allocated := owned
    heap := heap
    sys := sys
    injective := inj
    quiet := frame.timers
    userText := frame.userText
    arrayRead := stored.read
    capacity := cells.2.1
    tokensValid := cells.2.2 }
  exact ⟨⟨state,frame.stdio,frame.input,frame.userFit,frame.task⟩,frame.heapFacts,
    reserve ctx frame⟩

/-- A scratch free preserves the already incremented count. Its selected
    heap pays for all three fixed charges on the return prefix. -/
private theorem paid {l ds q r o rs K t}
    (closed : ChatClosed l ds q r o rs K)
    (site : r.site = .release) (visits : r.visits = t+1) :
    ChatPaid l ds q K (loopFixed (t+1)) (t+1) := by
  simpa [site, visits, ChatCallSite.afterVisits, ChatCallSite.afterFixed,
    ChatCallSite.fixed,loopFixed] using closed.paid

private theorem checkpoint {l ds H t p x J r o rs phase epoch user}
    (ctx : Context l ds H t)
    (closed : ChatClosed l ds (ds ++ p) r o rs J)
    (site : r.site = .release) (visits : r.visits = t.visits+1)
    (acct : Prefix l ds p x)
    (frame : BuildTokenizer.Encode.CallerFrame (t.ec l ds H) o.store J phase epoch user) :
    LoopCut l ds p x J (t.pos+1) := by
  have mem : o.store = x.machine.external :=
    closed.store.trans (congrArg (fun s : KernelState => s.external) acct.machine)
  have installed := sorted ctx frame
  rw [mem] at installed
  refine ⟨⟨acct.exhausted,acct.machine,acct.agrees,acct.phys,mem ▸ frame.live,acct.history⟩,
    t.visits+1,Nat.succ_le_succ ctx.visits,paid closed site visits,?_⟩
  exact ⟨fun h => (Nat.succ_ne_zero _ h).elim,fun h => (installed h).elim⟩

/-- The token allocation survives exactly because the tail jump passes
    the scratch buffer in RDI. -/
private theorem tokenSurvives {J K : HeapState} {c : Call} {v w m tokens}
    (args : ReleaseArgs c v w m)
    (before : (tokens,4608) ∈ J.allocs)
    (other : tokens ≠ word v 12)
    (allocs : K.allocs = J.allocs.filter (·.1 != word w 7)) :
    (tokens,4608) ∈ K.allocs := by
  rw [allocs,List.mem_filter]
  exact ⟨before,bne_iff_ne.mpr (args.pointer ▸ other)⟩

/-- The unrolled first prompt returns at position zero. The repeated
    prompt obtains its position from the saved caller register. -/
private theorem firstPosition {l ds H t} (ctx : Context l ds H t)
    (no : Prompt.Encode.repeated t.site = false) : t.pos = 0 := by
  have pos := ctx.ready.entry.position
  change (if Prompt.Encode.repeated t.site then _ else 0) = t.pos at pos
  simpa only [no,Bool.false_eq_true,↓reduceIte] using pos.symm

/-- At the physical successor of the RET, identify the release result with
    the selected caller's post and resume the matching prompt site. -/
private theorem assistant {l ds H t J ptr v m w r}
    (ctx : Context l ds H t)
    (data_ : ReleaseData (t.ec l ds H) (atPrefix l ds) J ptr v m)
    (args : ReleaseArgs t.outer v w m)
    (site : r.site = .release)
    (call : r.call = ⟨⟨w,m⟩,heapEnv l,J,0x418078,encodeFreeKeep (atPrefix l ds)⟩)
    (visits : r.visits = t.visits+1) (stack : r.invocation.stack = t.stack)
    {q y} (back : Back l ds r q y) : StageAt l ds H .assistant q y := by
  obtain ⟨o,rs,K,closed,acct,resume⟩ := back
  obtain ⟨g,ids,release,stored,seq,cap⟩ := data_
  let hc : HeapCall := ⟨⟨w,m⟩,heapEnv l,J,0x418078,encodeFreeKeep (atPrefix l ds)⟩
  have callEq : r.call = hc := call
  have post : HeapPost hc o K freeScratch none := by
    rw [←callEq]
    simpa only [site,ChatCallSite.request,Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte] using closed.post
  have memory :
      K.allocs = J.allocs.filter (·.1 != word w 7) ∧ BytesKept m o.store K.allocs := by
    have kept := closed.memory
    rw [site,callEq] at kept
    exact kept

  obtain ⟨pointer,_,owned,count,after⟩ := release.heap w args
  obtain ⟨phase,epoch,user,frame⟩ := after o K post memory.1 memory.2
  have surviving := tokenSurvives args owned release.other memory.1
  have array : g.array = t.tokens := release.array
  have num : g.num = Alloc.sp (chatCaller (atPrefix l ds)) + 92 := release.count
  rw [array,num] at stored
  rw [num] at count
  have kept := Stored.afterFree (hc := hc) stored cap post memory.2 surviving count
  have pipe : Loop.ReservedPipeMemoryAt l (t.ec l ds H).loop o.store K
      phase epoch user (t.pos+1) :=
    loopMemory ctx frame surviving post.inv post.sys post.inj kept seq cap

  have entry := ctx.ready.entry
  have abi : t.outer.Returns o := args.returns post.returns
  have countEntry := Loop.countFromHandoff (c := (t.ec l ds H).loop)
    entry.passed entry.position entry.stack entry.sampler entry.controls entry.array abi post.df
    (kept.chat seq cap).1
  have tag : t.outer.ret = Prompt.Encode.retPC (Prompt.Encode.repeated t.site) :=
    entry.passed.returnWord
  have returned := Assistant.afterEncode abi tag mainCaller
  rw [stack] at resume
  have running : Running y l.tid
      (Assistant.guide (Prompt.Encode.repeated t.site) o.values o.store mainCaller) :=
    resume _ returned
  have budget : Loop.pipeSpent l o.store + 11 ≤
      prefixLimit t.pos + Output.guideBytes t.pos true :=
    Nat.le_trans (Nat.add_le_add_right frame.output 11) ctx.budget
  exact ⟨t.tokens,t.pos,Prompt.Encode.repeated t.site,o.values,o.store,K,phase,epoch,user,
    ctx.pos,firstPosition ctx,countEntry,pipe,budget,running,
    checkpoint ctx closed site visits acct.toPrefix frame⟩

end FinishScratchFree

/-- Rebuild the assistant checkpoint and paid visit at the actual free RET heap. -/
theorem finishScratchFree {l ds H} (cut : CutState l .chat ds H) (invoke : Invoke l ds H) : FinishFree l ds H := by
  intro p x gate
  obtain ⟨t,J,ptr,v,m,w,r,ctx,data_,args,site,call,_,visits,stack,root⟩ := gate
  obtain ⟨live,here,advance⟩ := invoke root
  refine ⟨live,here,fun active => ⟨(advance active).1,fun before go eff => ?_⟩⟩
  apply Or.imp_right _ ((advance active).2 before go eff)
  exact FinishScratchFree.assistant ctx data_ args site call visits stack

end ProvableZdr.Llama2c.Parts.Encode
