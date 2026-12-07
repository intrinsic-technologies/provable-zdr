import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Decode

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat Musl.Stdio
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

private theorem printTimes {l entry J c kind phase k}
    (h : PrintEntry l entry J c kind phase) (t : TimersExpired c.mem k)
    (stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := k})
    (input : ChatInputAt l {l.initial with external := k} phase) (task : CallsTaskEntry k l.tid) :
    PrintEntry l entry J ⟨c.args,k⟩ kind phase := by
  have abi {v m n} (t : TimersExpired m n) (a : Print.Entry ⟨v,m⟩) : Print.Entry ⟨v,n⟩ := by
    induction t with
    | refl => exact a
    | expire _ _ _ _ _ ih => exact ih ⟨⟨a.room.read,a.room.write,a.room.apart⟩,a.integerArgs,⟨a.ret.1,a.ret.2⟩,a.halves⟩
  refine ⟨abi t h.abi,h.format,?_,h.fs,h.df,h.rsp,h.persistent.afterTimers t,stdio,input,task,?_⟩
  · intro ptr bytes eq
    obtain ⟨arg,nz,str,away,size⟩ := h.text ptr bytes eq
    have carry {m n} (tm : TimersExpired m n) (text : CString m ptr bytes) : CString n ptr bytes := by
      induction tm with
      | refl => exact text
      | expire _ _ _ _ _ ih => exact ih text
    exact ⟨arg,nz,carry t str,away,size⟩
  · change Loop.pipeSpent l k + _ ≤ _
    rw [spentTimes t]
    exact h.budget

/-- Common return facts needed to resume chat after its real FILE call. -/
private structure Returned (l : Launch) (entry : KernelState) (J : HeapState)
    (c : Call) (phase : ChatInputPhase) (n : Nat) (o : Public.Out) : Prop where
  abi : c.Returns o
  df : o.values[22] = c.args[22]
  alive : ChatPersistent l entry o.store
  stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := o.store}
  input : ChatInputAt l {l.initial with external := o.store} phase
  task : CallsTaskEntry o.store l.tid
  budget : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l c.mem + n
  kept : StdoutBytesKept entry (Alloc.sp (chatCaller entry)-8) c.mem o.store
  space : o.store.currentSpace? = c.mem.currentSpace?
  fs : o.store.fileSystem = c.mem.fileSystem

private theorem callOutput {l ds J s op c phase bs ptr visits p x}
    (printf : Printf l ds) (flush : FileCall .flush l ds)
    (cur : Cursor l ds J visits p x) (active : Running x l.tid (Output.called s op c mainCaller))
    (guard : ReturnGuard c (Output.frames s op mainCaller))
    (print : op = .print → PrintEntry l (atPrefix l ds) J c (.piece ptr bs) phase)
    (file : op = .flush → FileEntry .flush l (atPrefix l ds) J c phase) :
    Chunk .output l ds J visits (fun q y => ∃ o u,
      Returned l (atPrefix l ds) J c phase (if op = .print then bs.length else 0) o ∧
      Thread.ret Img.image (Output.frames s op mainCaller) o = .next u ∧
      Running y l.tid u ∧ Cursor l ds J visits q y) p x := by
  cases op with
  | print =>
    apply mapChunk (printf (print rfl) cur (chatFrame _ _) guard (Output.entered s .print c mainCaller) active).chunk
    rintro q y ⟨o,_,u,_,h,back,run,root⟩
    exact ⟨o,u,⟨h.abi,h.df,h.persistent,h.stdio,h.input,h.task,h.budget,h.kept,h.space,h.fs⟩,back,run,root⟩
  | flush =>
    apply mapChunk (flush (file rfl) cur (chatFrame _ _) guard (Output.entered s .flush c mainCaller) active).chunk
    rintro q y ⟨o,_,u,_,h,back,run,root⟩
    exact ⟨o,u,⟨h.abi,h.df,h.alive,h.stdio,h.input,h.task,h.spent,h.frame,h.space,h.fs⟩,back,run,root⟩

/-- The native RET resumes at its actual continuation, where either copy
    reloads the saved token. The cursor can resume even after a timer expiry
    between the caller's stack push and the callee entry. -/
def FileBack (l : Launch) (ds : List Decision) (H : HeapState) (t : Selection)
    (out : Regs) (op : Output.Operation) : ChatPred := fun p x =>
  ∃ (o : Public.Out), ∃ w phase ep user,
    Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens) o.store t.J phase ep user (t.pos+1) ∧
    memLoad o.store (Alloc.sp (chatCaller (atPrefix l ds)) + 92) 32 = Assistant.length t.v ∧
    Loop.pipeSpent l o.store ≤ prefixLimit (t.pos+1) ∧
    (match op with | .print => Output.BeforeFlush t.site out w | .flush => Output.AfterFlush t.site out w) ∧
    WalkLe 2 (Output.returned t.site op o.values o.store []) (Output.continuation t.site op w o.store []) ∧
    Running x l.tid (Output.returned t.site op o.values o.store mainCaller) ∧ Mark l ds t.J t.visits p x

theorem AtFile.run {l ds H t out op v m c bs initial p x}
    (f : CounterFacts l ds H t out) (a : AtFile l ds H t out op v m c bs initial)
    (printf : Printf l ds) (flush : FileCall .flush l ds)
    (cur : Cursor l ds t.J t.visits p x)
    (elapsed : TimersExpired c.mem x.machine.external)
    (run : Running x l.tid (Output.called t.site op ⟨c.args,x.machine.external⟩ mainCaller))
    (sorted : t.visits = 0 ↔ memLoad initial (mainBase (atPrefix l ds) + 384) 64 = 0) :
    Chunk .output l ds t.J t.visits (FileBack l ds H t out op) p x := by
  obtain ⟨ph,ep,user,held,print,file⟩ := a.memory
  have held' := heldTimes a.persistent held elapsed
  have alive := a.persistent.afterTimers elapsed
  have file' (eq : op = .flush) : FileEntry .flush l (atPrefix l ds) t.J ⟨c.args,x.machine.external⟩ ph := by
    have e := file eq
    exact ⟨e.arg,returnableTimes elapsed e.ret,e.rsp,e.fs,e.df,alive,held'.stdio,held'.input,held'.task,
      (spentTimes elapsed l) ▸ e.credit⟩
  apply mapChunk (callOutput printf flush cur run (guardTimes elapsed (ReturnGuard.output a.args _)) (fun h => printTimes (print h) elapsed held'.stdio held'.input held'.task) file')
  rintro q y ⟨o,u,h,ret,active,last⟩
  have abi : c.Returns o :=
    ⟨h.abi.1.trans (congrArg (fun ptr : BitVec 64 => some (⟨64,ptr⟩ : Value)) (retTimes elapsed)), h.abi.2⟩
  cases Thread.Outcome.next.inj (ret.symm.trans (Output.resume a.args abi mainCaller))
  obtain ⟨⟨ep',finalMem⟩,countEq,sortedEq,spillEq⟩ :=
    afterOutput alive h.alive held' h.stdio h.input h.task h.space h.fs (widenFrame alive h.kept)
  have sp : word o.values 4 = word v 4 := by rw [abi.2.1,a.args.rsp,BitVec.sub_add_cancel]
  have srcSp : word v 4 = Alloc.sp (chatCaller (atPrefix l ds)) :=
    a.bank.stack.trans (f.sampled.stack.trans f.selected.stack)
  have saved (later : t.site = .subsequent) : Readable o.store (word o.values 4 + 64) 4 ∧
      memLoad o.store (word o.values 4 + 64) 32 = (word v 1).setWidth 32 := by
    rw [sp,srcSp]
    have off : Alloc.sp (chatCaller (atPrefix l ds)) + 64 = (mainBase (atPrefix l ds) + 968) - 3288 := by
      rw [chatCaller_sp_eq]; bv_omega
    exact ⟨off ▸ h.alive.window.readAt (k := 3288) (n := 4) (by decide) (by decide),
      spillEq.trans ((loadTimes elapsed _ _).trans (srcSp ▸ a.args.token later))⟩
  obtain ⟨w,path,r⟩ := resumePieceCall t.site op o.values o.store _ saved
  have resultSp := (congrArg (Value.get 64) r.loop.stack).trans sp
  have dir := r.loop.df.trans (h.df.trans a.args.df)
  have storeEq : o.store = y.machine.external := (running_relation last.agrees active).store
  refine ⟨o,w,ph,ep',user,finalMem,countEq.trans ((loadTimes elapsed _ _).trans a.count),?_,?_,path,active,?_⟩
  · exact Nat.le_trans h.budget ((spentTimes elapsed l) ▸ a.budget)
  · cases op with
    | print => exact a.bank.trans (Output.beforeFlush a.args abi r resultSp dir)
    | flush => exact Output.afterFlush a.bank a.args abi r resultSp dir
  · apply last.mark (storeEq ▸ h.alive) (storeEq ▸ finalMem.heap)
    rwa [←storeEq,sortedEq,loadTimes elapsed,a.sorted]

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
