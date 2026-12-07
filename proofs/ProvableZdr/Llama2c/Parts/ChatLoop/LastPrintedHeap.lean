import ProvableZdr.Llama2c.Parts.ChatLoop.AssistantCount.Call

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Musl.Stdio Llama2c.Main.BuildTokenizerSampler Mallocng.ScratchDepth.Interior
open Output

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LastPrintedHeap

/-- The prefix before putchar has no accepted reply. It can therefore be
    prepended to putchar's exact list without changing any observed state. -/
private theorem repliesFromCaller {l source entered dest rs}
    (initial : NativeReplies l source entered [])
    (later : NativeReplies l entered dest rs) : NativeReplies l source dest rs := by
  induction later with
  | start => exact initial
  | step _ d ih => exact ih.step d

private theorem pureRun {l x} (inspection : Inspection .pure l x) : ∃ u, Running x l.tid u := by
  rcases inspection.phase with run | pending
  · exact run
  · obtain ⟨fn,site,cont,stack,regs,call⟩ := pending
    obtain ⟨task,e,found,phase,_⟩ := call.entry
    by_cases pipe : PendingPipe l x.machine e
    · exact False.elim (inspection.pipe e pipe)
    · exact False.elim (inspection.other e ⟨fn,site,cont,stack,regs,call⟩ pipe ⟨task,found,phase⟩)

/-- Strengthen the transport segment at every decision, so the transcript
    starts at block 46 even when the caller is interrupted before its CALL. -/
private theorem withCallerLog {l ds J visits dest p x}
    (seg : Chunk .pure l ds J visits dest p x) :
    Chunk .pure l ds J visits (fun q y => NativeReplies l (ds++p) (ds++q) [] ∧ dest q y) p x := by
  obtain ⟨live,start,advance⟩ := seg
  refine ⟨fun q y => NativeReplies l (ds++p) (ds++q) [] ∧ live q y, ⟨.start,start⟩, ?_⟩
  rintro q z ⟨log,liveZ⟩
  obtain ⟨point, step⟩ := advance liveZ
  refine ⟨point, ?_⟩
  intro d y stop go effects
  have nextLog : NativeReplies l (ds++p) (ds++(q++[d])) [] := by
    have extend := log.step d
    cases d with
    | reply a =>
      obtain ⟨u,run⟩ := pureRun point.2
      obtain ⟨_,found,user⟩ := run.user
      rw [vm_reject (engine_reply_user a run.current found user)] at go
      cases go
    | _ => simpa only [replyAfter,List.append_assoc] using extend
  exact (step stop go effects).imp (fun more => ⟨nextLog,more⟩) (fun done_ => ⟨nextLog,done_⟩)

private theorem body46 : BodyKeeps (Img.Fn.chat.b46 Img.place_chat) := by
  check_file_body Img.Fn.chat.b46

private theorem finalPath {l v m} (apart : Basic.Space.FilesApart m) :
    PurePath l (Limit.finalLine v m mainCaller) 2 := by
  refine AssistantCount.blockPath (t := Limit.finalLine v m mainCaller) (n := 2) (l := l)
    rfl rfl (by change 2 ≤ 2; decide) ?_ body46 apart
  exact fun i hi => (show ∀ j : Fin 2, MallocReach.ordinaryPC
      (Img.place_chat.pc Img.Fn.chat.code (181+j.val)) = true from by decide +kernel) ⟨i,hi⟩

/-- Block 46 has precisely two instructions. Keep the concrete CALL and
    its return word as witnesses for the later block-47 postcondition. -/
private theorem finalCall (v : Regs) (m : KernelData) (slot : Musl.Fmt.Region m (word v 4-8) 8) :
    ∃ c, StepsN Img.image 2 (Limit.finalLine v m mainCaller) (Newline.called .trailing c mainCaller) ∧
      Newline.Args .trailing v m c := by
  let pc := Newline.pc .trailing
  let k := memStore m (word v 4-8) pc
  have writable : Writable Img.image.code m (v[4].get 64-8) 8 := slot.write
  have move : ∃ a, (Limit.finalLine v m mainCaller).blockStep Img.image =
      .next (Newline.called .trailing ⟨a,k⟩ mainCaller) ∧ word a 7 = 10 ∧ word a 4 = word v 4-8 ∧
      a[3] = v[3] ∧ a[5] = v[5] ∧ a[12] = v[12] ∧ a[13] = v[13] ∧ a[14] = v[14] ∧
      word a 15 = word v 15 ∧ savedControls a = savedControls v ∧ a[22] = v[22] := by
    simp only [Limit.finalLine,Thread.blockStep_enter ForwardSite.lookup,Img.Fn.chat.b46_eval]
    try dsimp only
    rw [ite_eq_left writable,Thread.transfer_call_fn,Thread.enterFn_of_func Putchar.lookup,
      Thread.enter_of_func Putchar.lookup]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,step,byte,sp,bx,bp,count,sampler,eot,token,ctrl,df⟩ := move
  let c : Call := ⟨a,k⟩
  have tag : c.ret = pc := by
    change memLoad k (word a 4) 64 = _
    rw [sp]
    exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) pc slot.write
  have canReturn : c.Returnable := by
    refine ⟨?_, tag ▸ (by decide)⟩
    change Readable k (word a 4) 8
    rw [sp]
    exact (slot.store _ pc).read
  exact ⟨c,StepsN.of_blockStep (F := Img.Fn.chat.ir Img.place_chat) ForwardSite.lookup step,
    byte,sp,tag,canReturn,rfl,bx,bp,count,sampler,eot,token,ctrl,df⟩

private theorem canReturn {c : Call} {k} (ret : c.Returnable) (elapsed : TimersExpired c.mem k) :
    (Call.mk c.args k).Returnable := by
  obtain ⟨args,m⟩ := c
  change TimersExpired m k at elapsed
  induction elapsed with
  | refl => exact ret
  | expire _ _ _ _ _ ih => exact ih ret

/-- Assemble the teardown obligations on the same selected heap and the
    same returned register bank that the native RET will install. -/
private theorem lastPost {l ds H} {t : Visit} {v m phase epoch user c} {d : Call} {o rs}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (state : Loop.PipeState l ((chatActivationAt l ds H).loop t.tokens) 512 v m)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens) m t.J phase epoch user 512)
    (alive : ChatPersistent l (atPrefix l ds) m)
    (args : Newline.Args .trailing v m c)
    (same : d.args = c.args) (wordEq : d.ret = c.ret)
    (push : AssistantCount.Pushed l (atPrefix l ds) t.J phase m d.mem)
    (post : FileReturn .newline l (atPrefix l ds) t.J d phase o rs) :
    Public.LastPrinted (chatActivationAt l ds H) t.tokens t.J c m o rs ∧
      word o.values 4 = Alloc.sp (chatCaller (atPrefix l ds)) ∧
      savedControls o.values = savedControls (chatCaller (atPrefix l ds)).args ∧
      o.values[22].get 1 = 0 ∧ ChatVisitHeap l (atPrefix l ds) o.store t.J ∧
      memLoad o.store (mainBase (atPrefix l ds)+384) 64 = memLoad m (mainBase (atPrefix l ds)+384) 64 := by
  have rsp : d.rsp = c.rsp := congrArg (fun a => word a 4) same
  have abi : c.Returns o :=
    ⟨post.abi.1.trans (congrArg (fun w : Ptr => some (⟨64,w⟩ : Value)) wordEq),
     post.abi.2.1.trans (congrArg (· + 8) rsp), same ▸ post.abi.2.2⟩
  have sp : word o.values 4 = Alloc.sp (chatCaller (atPrefix l ds)) := by
    rw [abi.2.1,args.rsp,BitVec.sub_add_cancel]
    exact state.stack
  have ctrl := abi.2.2.2.2.2.2.2.2.trans (args.controls.trans state.controls)
  have df : o.values[22].get 1 = 0 := by rw [post.df,same,args.df]; exact state.df
  have fee : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m + 1 := by
    have spent := post.spent
    rw [push.spent] at spent
    exact spent
  have frame := AssistantCount.keptAtCaller alive push post.frame
  have space := post.space.trans push.space
  have fs := post.fs.trans push.fs
  obtain ⟨visit,sorted⟩ := ChatVisitHeap.afterStdout alive mem.facts space fs frame
  obtain ⟨ep,timer⟩ := post.alive.timers
  have memory := pipeMemory_afterStdout (lc := (chatActivationAt l ds H).loop t.tokens)
    rfl rfl rfl rfl alive post.alive mem.toPipeMemoryAt post.stdio post.input timer post.task space fs frame
  refine ⟨⟨abi,post.history,fee,⟨phase,ep,user,memory⟩,post.alive,?_,?_⟩,sp,ctrl,df,visit,sorted⟩
  · intro free tail
    exact freeHeapPre_of_mainHeap cut here post.alive visit.mainHeap post.stdio tail (tail.df.symm ▸ df)
  · intro free ret J tail hp allocs kept
    exact mainData_afterTokenFree cut post.alive visit.mainHeap tail memory.allocated memory.array hp allocs kept

end LastPrintedHeap
open LastPrintedHeap
set_option maxHeartbeats 320000
attribute [local irreducible] argsOf X86Proofs.memStore

/-- Retain the matching LastPrinted and selected heap at block 47. -/
theorem lastPrinted {l ds H}
    (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (pure : PureTransport l ds)
    (newline : FileCall .newline l ds) :
    FinalPrint l ds H := by
  intro t p x v m phase epoch user a pos visits state mem run mark
  let entry := atPrefix l ds
  have store : m = x.machine.external := (running_relation mark.agrees run).store
  have alive : ChatPersistent l entry m := store ▸ mark.persistent
  have sp : word v 4 = Alloc.sp (chatCaller entry) := state.stack
  have slot : Musl.Fmt.Region m (word v 4-8) 8 := by
    rw [sp]
    have room : Musl.Fmt.Region m (Alloc.sp (chatCaller entry)-8) 2392 := mem.room
    simpa using room.sub 0 8 (by decide) (by decide)
  obtain ⟨c,path,args⟩ := finalCall v m slot
  have walk := pure mark.cursor run path (finalPath (l := l) (v := v) (store ▸ mark.phys.kernel.filesApart))
  apply NativePrompt.bind (withCallerLog walk).ofPure
  rintro q y ⟨prefixLog,cur,callRun,elapsed⟩
  let d : Call := ⟨c.args,y.machine.external⟩
  change TimersExpired c.mem y.machine.external at elapsed
  have wordEq : d.ret = c.ret := AssistantCount.returnWord elapsed
  have pushedTime := elapsed
  rw [args.mem,sp] at pushedTime
  have push := AssistantCount.pushed alive mem.stdio mem.input mem.task pushedTime
  have controls := args.controls.trans state.controls
  have fs0 : word (chatCaller entry).args 53 = 0x418078 := cut.extra.locals.fs
  have fs := AssistantCount.fsFrom (v := c.args) (w := (chatCaller entry).args) controls fs0
  have pre : FileEntry .newline l entry t.J d phase := {
    arg := args.byte
    ret := canReturn args.canReturn elapsed
    rsp := args.rsp.trans (by rw [sp,AssistantCount.slotEq])
    fs := fs
    df := args.df ▸ state.df
    alive := push.alive
    stdio := push.stdio
    input := push.input
    current := push.task
    credit := by change Loop.pipeSpent l y.machine.external + 1 ≤ _
                 rw [push.spent]
                 exact Llama2c.ChatLoop.total (pos := 512) (by decide) state.spent (Nat.le_refl 1) }
  have seg := newline pre cur (AssistantCount.callStack 47 (Newline.pc .trailing))
    (ReturnGuard.call (wordEq.trans args.ret) rfl)
    (Newline.entry .trailing d mainCaller) callRun
  apply NativePrompt.mapEnd seg.chunk
  rintro r z ⟨o,rs,u,log,post,ret,runO,curO⟩
  obtain ⟨last,stack,ctrl,df,visit,sorted⟩ :=
    lastPost (t := t) cut here state mem alive args (d := d) rfl wordEq push post
  have resumed := Newline.resume args last.abi mainCaller
  have dest : u = Newline.finish o.values o.store mainCaller := Thread.Outcome.next.inj (ret.symm.trans resumed)
  subst u
  have storeO : o.store = z.machine.external := (running_relation curO.agrees runO).store
  have slotO : t.visits = 0 ↔ memLoad z.machine.external (mainBase entry+384) 64 = 0 := by
    rw [←storeO,sorted,store]
    exact mark.sorted
  exact ⟨v,m,c,o,rs,p,x,pos,visits,mark,run,state,args,last,repliesFromCaller prefixLog log,
    stack,ctrl,df,visit,curO.mark (storeO ▸ post.alive) (storeO ▸ visit.mainHeap.inv) slotO,runO⟩

end ProvableZdr.Llama2c.Parts.ChatLoop
