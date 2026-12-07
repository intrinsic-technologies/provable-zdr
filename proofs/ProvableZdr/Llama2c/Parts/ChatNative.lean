import ProvableZdr.Llama2c.ChatLoop.EncodeReady
import ProvableZdr.Llama2c.BuildTokenizer.EncodePipeContract
import ProvableZdr.Llama2c.Parts.ChatWalk
import ProvableZdr.Llama2c.ChatLoop.NativeTailLedger
import ProvableZdr.Llama2c.ChatLoop.EncodeInterior
import ProvableZdr.Llama2c.ChatLoop.FreeInterior

namespace ProvableZdr.Llama2c.Parts.Chat

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio ScratchDepth.Interior

/-- Fixed requests are newest first, as in Budget.Ordinary. -/
def loopFixed (visits : Nat) : List Nat :=
  ([256000,4608] ++ if visits = 0 then [] else [512000]).reverse

def paidPageCap (fixed : List Nat) (visits : Nat) : Nat :=
  ProvableZdr.Llama2c.Main.BuildTokenizerSampler.beforeSamplerPages + (fixed.map Budget.need).sum + visits * Budget.need 57

/-- The selected heap at a native handoff and the census for all receipts
    at that same prefix. The exact allowance permits the next charge. -/
structure ChatPaid (l : Launch) (row q : List Decision) (J : HeapState)
    (fixed : List Nat) (visits : Nat) : Prop where
  selected : ChatLedgerAt l q J fixed visits
  pages : ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPagesAt l q (paidPageCap fixed visits)
  closed : RowReceiptLog l row q []

theorem ChatPaid.atCut {l ds H} (cut : CutState l .chat ds H) :
    ChatPaid l ds ds H [256000] 0 :=
  ⟨.atCut cut, by simpa [paidPageCap, ProvableZdr.Llama2c.Main.BuildTokenizerSampler.afterSamplerPages] using cut.extra.receiptPages, .nil⟩

/-- Owner data captured by the epilogue, before the tail jump to free. -/
structure TailOwner (l : Launch) (row : List Decision) (J : HeapState) (c : Call) : Prop where
  persistent : ChatPersistent l (atPrefix l row) c.mem
  owner : MainHeapState l (atPrefix l row) c.mem J
  stdio : PipeStdioInv l (Musl.Stdio.FileHeap.owns J) [] { l.initial with external := c.mem }
  frame : ∃ v tokens, Output.Epilogue.Tail (chatCaller (atPrefix l row)) c v c.mem tokens ∧
    (tokens,4608) ∈ J.allocs ∧ memLoad c.mem (Alloc.sp (chatCaller (atPrefix l row)) + 8) 64 = tokens
  df : c.args[22].get 1 = 0

/-- The actual chat calls. A scratch visit is charged at most once at the
    current position. The sorted-table return can precede the first scratch. -/
inductive ChatCallSite where
  | tokens | index | scratch | release | tail
  deriving DecidableEq

namespace ChatCallSite
def request : ChatCallSite → Option Nat
  | .tokens => some 4608 | .index => some 512000 | .scratch => some 57
  | .release | .tail => none

def fixed : ChatCallSite → Nat → List Nat
  | .tokens, _ => [256000]
  | .index, _ => [4608,256000]
  | .scratch, _ | .release, _ => [512000,4608,256000]
  | .tail, visits => loopFixed visits

def allowed : ChatCallSite → Nat → Nat → Prop
  | .tokens, pos, visits | .index, pos, visits => pos < 512 ∧ visits = 0
  | .scratch, pos, visits => visits ≤ pos ∧ pos < 512
  | .release, pos, visits => 0 < visits ∧ visits ≤ pos + 1 ∧ pos < 512
  | .tail, pos, visits => pos = 512 ∧ visits ≤ pos

def afterFixed (site : ChatCallSite) (visits : Nat) : List Nat :=
  match site with
  | .tokens => [4608,256000]
  | .index => [512000,4608,256000]
  | _ => site.fixed visits

def afterVisits (site : ChatCallSite) (visits : Nat) :=
  if site = .scratch then visits + 1 else visits

def fn (site : ChatCallSite) := if site.request.isSome then "malloc" else "free"
noncomputable def spec (site : ChatCallSite) : CallsSpec false :=
  if site.request.isSome then mallocSpec replyRule else freeSpec replyRule

/-- Both alternatives have HeapCall as native context. -/
noncomputable def ctx (site : ChatCallSite) (c : HeapCall) : site.spec.Ctx := by
  cases site <;> exact c
end ChatCallSite

/-- Native continuation labels in the represented chat/allocator closure. -/
def ChatFrames (frames : List (Frame KernelData)) : Prop :=
  ∀ fr ∈ frames, ∃ f k pc, fr = .call f k pc ∧
    Certificates.ChatCode.RegisteredExt.chatAllocMember f ∧ Certificates.ChatCode.ReachExt.chatReach f k

/-- The represented chat caller suffix above main, including native return labels. -/
def ChatStack (stack : List (Frame KernelData)) : Prop :=
  ∃ frames, stack = frames ++ mainCaller ∧ ChatFrames frames

/-- Pure execution may cross allocator and loop handoffs. Only the outer
    main frame is removed, so every remaining return resumes at a labelled caller. -/
def ChatPureLocal : Prop :=
  ∀ {base u s frames}, ThreadAt Img.instrs base u s →
    Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn → Certificates.ChatCode.ReachExt.chatReach u.fn u.label →
    u.stack = frames ++ mainCaller → ChatFrames frames →
    ∀ {n v}, StepsLe Img.image n (u.withStack frames) v → ExpiryLocal Img.code v.cursor.body

/-- Keep locality through the pure prefix on the actual chat stack. Removing
    the outer main frame stops pure replay at the chat RET. A syscall ends
    the pure prefix and resumes through its expiry-stable CallAt continuation. -/
def ChatReplay (l : Launch) (ds : List Decision) (x : State Img.image) : Prop :=
  ¬ RowStop l .chat (atPrefix l ds) x.machine → ∀ {u}, Running x l.tid u →
    ∃ frames, u.stack = frames ++ mainCaller ∧ ChatStack u.stack ∧
      ∀ {n v}, StepsLe Img.image n (u.withStack frames) v →
        ExpiryLocal Img.code v.cursor.body

theorem ChatReplay.ofLabels {l ds x} (pureLocal : ChatPureLocal)
    (agrees : Agrees Img.instrs.lifting x)
    (labels : ¬ RowStop l .chat (atPrefix l ds) x.machine → ∀ {u}, Running x l.tid u →
      Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn ∧ Certificates.ChatCode.ReachExt.chatReach u.fn u.label ∧
        ChatStack u.stack) : ChatReplay l ds x := by
  intro before u run
  obtain ⟨member, reach, frames, stack, callers⟩ := labels before run
  exact ⟨frames, stack, ⟨frames, stack, callers⟩,
    fun path => pureLocal (running_relation agrees run).boundary member reach stack callers path⟩

/-- A real entry with its own selected heap. Timer and scheduler aliases use
    this original native continuation and keep their own receipt keys. -/
structure ChatRoot where
  invocation : HeapInvocation
  site : ChatCallSite
  call : HeapCall
  pos : Nat
  visits : Nat

structure ChatRoot.Admitted (l : Launch) (row : List Decision) (r : ChatRoot) : Prop where
  paid : ChatPaid l row r.invocation.key.entry r.call.H (r.site.fixed r.visits) r.visits
  legal : r.site.allowed r.pos r.visits
  env : r.call.E = heapEnv l
  request : r.invocation.key.request = r.site.request
  bytes : r.site.request.isSome = true → r.site.request = some (word r.call.call.args 7).toNat
  caller : r.invocation.key.caller = r.call.call.ret
  atEntry : atPrefix l r.invocation.key.entry = r.invocation.start.machine
  phys : ChatPhysInv l r.invocation.start.machine
  agrees : Agrees Img.instrs.lifting r.invocation.start
  floor : 0x401100 ≤ (reg r.invocation.start.machine .rsp).toNat
  live : r.invocation.Live l r.invocation.key.entry r.invocation.start
  entered : ∃ t, Thread.enterFn Img.image r.site.fn r.call.call.args
    r.invocation.start.machine.external r.invocation.stack = some t ∧ Running r.invocation.start l.tid t
  pre : r.site.spec.pre (r.site.ctx r.call) r.call.call.args r.invocation.start.machine.external
  callers : ChatStack r.invocation.stack
  finalStack : r.invocation.stack = mainCaller ↔ r.site = .tail
  tail : r.site = .tail → TailOwner l row r.call.H r.call.call ∧ r.invocation.key.caller = 0x401293 ∧
    r.call.keep = chatFinalKeep (atPrefix l row) ∧ r.call.tp = 0x418078

/-- A different decision at the same wrapper is a new log entry. The
    original admission remains the source of the typed return post. -/
structure ChatAlias (l : Launch) (root a : HeapInvocation) : Prop where
  fromRoot : AllocatorInterior l Img.instrs root.key.entry root.start root.stack a.key.entry a.start
  stack : a.stack = root.stack
  request : a.key.request = root.key.request
  caller : a.key.caller = root.key.caller
  rsp : reg (atPrefix l a.key.entry) .rsp = reg (atPrefix l root.key.entry) .rsp
  returned : ∀ t : InvocationReturn, t.call = a → t.First l → t.Physical l
  scratch : a.key.request = some 57 → ChatPages l a.key.entry 511

structure ChatBody (l : Launch) (row q : List Decision) (x : State Img.image)
    (r : ChatRoot) (active : List HeapInvocation) : Prop where
  admitted : r.Admitted l row
  native : NativeReturn l r.invocation.key.entry r.invocation.start r.invocation.stack
    r.site.spec (r.site.ctx r.call)
  walked : Walked l r.invocation.key.entry r.invocation.start r.invocation.stack
  observe : Observe.Facts l r.invocation.key.entry r.invocation.start r.invocation.stack
  physical : AllocatorPhysical l r.invocation.key.entry r.invocation.start r.invocation.stack
  inside : AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start r.invocation.stack q x
  log : InvocationLedger l row q x active []
  aliases : ∀ a ∈ active, ChatAlias l r.invocation a
  gap : ∃ turns, q = r.invocation.key.entry ++ turns ∧ NoReturn l r.invocation.key.entry turns

/-- A reached physical syscall, with its shape and memory facts at this store. -/
structure ChatRequests (l : Launch) (x : State Img.image) : Prop where
  pipe : ∀ e, PendingPipe l x.machine e → Nonempty (PipeRequest l x.machine e)
  other : ∀ e, ChatPending l x → ¬ PendingPipe l x.machine e →
    (∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall e) →
    ChatNonPipeSyscall l x.machine e

def ChatDecode (l : Launch) (x : State Img.image) : Prop :=
  ∀ {y i u}, Running x l.tid u →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] → Observed l x.machine (.run i)

def ChatWrites (l : Launch) (x : State Img.image) : Prop :=
  ∀ {y i u v}, Running x l.tid u → u.step Img.image = .next v →
    (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [] →
    Ladder.FileSystemUnchanged x.machine y.machine

/-- A native segment exposes its annotation at each intermediate prefix.
    Handoffs consume a decision. This rules out an empty self-handoff. -/
abbrev ChatPred := List Decision → State Img.image → Prop

def ChatSlice (l : Launch) (ds : List Decision) (point next : ChatPred)
    (p : List Decision) (x : State Img.image) : Prop :=
  ∃ live : ChatPred, live p x ∧ ∀ {q z}, live q z → point q z ∧
    ∀ {d y}, ¬ RowStop l .chat (atPrefix l ds) z.machine →
      (linuxUserVM Img.image Img.instrs.knows).step z d = .next y [] →
      PipeEffects l z.machine d y.machine → live (q ++ [d]) y ∨ next (q ++ [d]) y

/-- The extra cursor is carried independently of the ranked walk. -/
structure ChatPoint (l : Launch) (ds : List Decision) (H : HeapState)
    (p : List Decision) (x : State Img.image) : Prop where
  ledger : ChatWalkLedger l ds H p x
  requests : ChatRequests l x
  decode : ChatDecode l x
  writes : ChatWrites l x
  replay : ChatReplay l ds x
  phase : (¬ Llama2c.Main.BuildTokenizerSampler.publicAt l (ds ++ p) ∧ RowReceiptLog l ds (ds ++ p) []) ∨
    ∃ r active, ChatBody l ds (ds ++ p) x r active

/-- A main-block cursor erases the output tag. Keep a matching output from the
    native tail RET, which still has the tag and the final free's keep evidence. -/
structure ChatReachedPoint (l : Launch) (ds : List Decision) (H : HeapState)
    (p : List Decision) (x : State Img.image) : Prop extends ChatPoint l ds H p x where
  normal : (∃ seen, Running x l.tid (Llama2c.Main.LegPlans.Site.chat.back seen [])) →
    ∃ out rs, Running x l.tid (Llama2c.Main.LegPlans.Site.chat.back out []) ∧
      Public.Normal (chatActivationAt l ds H) out rs

structure ChatCheckpoint (l : Launch) (ds p : List Decision) (x : State Img.image) : Prop where
  exhausted : (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted
  machine : atPrefix l (ds ++ p) = x.machine
  agrees : Agrees Img.instrs.lifting x
  phys : ChatPhysInv l x.machine
  persistent : ChatPersistent l (atPrefix l ds) x.machine.external
  history : ∃ acc, NativeReplies l ds (ds ++ p) acc ∧ Public.history.holds acc

/-- A paid native checkpoint just outside the allocator. Its visit count
    and selected heap are shared by the loop memory and by the receipts. -/
structure LoopCut (l : Launch) (ds p : List Decision) (x : State Img.image)
    (J : HeapState) (pos : Nat) : Prop extends ChatCheckpoint l ds p x where
  paid : ∃ visits ≤ pos, ChatPaid l ds (ds ++ p) J (loopFixed visits) visits ∧
    (visits = 0 ↔ memLoad x.machine.external (mainBase (atPrefix l ds) + 384) 64 = 0)

/-- Un-erased prompt inputs needed to build the encode allocator preconditions
    for the particular selected heap. -/
structure EncodeCaller (l : Launch) (entry : KernelState) (tokens : BitVec 64) (v : Regs)
    (m : KernelData) (c : Call) (bytes : List UInt8) : Prop where
  df : v[22].get 1 = 0
  tokenizer : memLoad m (word v 4 + 32) 64 = word (chatCaller entry).args 6
  saves : Output.Epilogue.Saved (chatCaller entry) c.mem
  array : memLoad c.mem (Alloc.sp (chatCaller entry) + 8) 64 = tokens
  previous : memLoad c.mem (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656
  transformer : memLoad c.mem (Alloc.sp (chatCaller entry) + 24) 64 = word (chatCaller entry).args 7
  object : memLoad c.mem (Alloc.sp (chatCaller entry) + 32) 64 = word (chatCaller entry).args 6
  steps : memLoad c.mem (Alloc.sp (chatCaller entry) + 44) 32 = 512
  bytesFit : ∃ bs, bytes = 91 :: bs ∧ bytes.length + 2 ≤ 1152
  userText : ∃ user : List UInt8, user.length < 512 ∧ CString c.mem (Alloc.sp (chatCaller entry) + 656) user
  task : CallsTaskEntry c.mem l.tid

/-- Inputs to the native index/scratch proofs at the encode call blocks.
    The fixed schedule differs just after installing the sorted table,
    before the first scratch visit increments the visit count. -/
def EncodeBlockAt (l : Launch) (ds : List Decision) (H : HeapState)
    (kind : Llama2c.BuildTokenizer.Encode.Allocation) (p : List Decision) (x : State Img.image) : Prop :=
  let a := chatActivationAt l ds H
  let entry := atPrefix l ds
  ∃ tokens pos site v before, ∃ outer c : Call, ∃ bytes user J phase visits,
    let rem := (512 - (pos+1)) * Budget.need 57
    let ec : Llama2c.BuildTokenizer.Encode.ChatCall :=
      ⟨l,a.loop tokens,outer,site,v,before,bytes,pos,Public.history,a.persistent,rem⟩
    let t := Prompt.Encode.called (Prompt.Encode.repeated site) outer.args outer.mem
    let index := match kind with | .index => true | .scratch => false
    let fixed := if index then ChatCallSite.index.fixed visits else ChatCallSite.scratch.fixed visits
    pos < 512 ∧ visits ≤ pos ∧ (index = true → visits = 0) ∧
    ChatCheckpoint l ds p x ∧ ChatPaid l ds (ds ++ p) J fixed visits ∧
    Llama2c.BuildTokenizer.Encode.Ready ec ∧ EncodeCaller l entry tokens v before outer bytes ∧
    user.length < 512 ∧ EncodeFrameSaved entry outer tokens bytes user c.mem ∧
    c.rsp = (mainBase entry + 968) - 3448 ∧
    word c.args 3 = Alloc.sp (chatCaller entry) + 1168 ∧ word c.args 5 = tokens ∧
    word c.args 13 = mainBase entry + 368 ∧ word c.args 14 = Alloc.sp (chatCaller entry) + 92 ∧
    (word c.args 15).setWidth 8 = 1 ∧ savedControls c.args = savedControls (chatCaller entry).args ∧
    c.args[22].get 1 = 0 ∧ (index = true → word c.args 7 = mainBase entry + 368) ∧
    (memLoad c.mem (mainBase entry + 384) 64 = 0 ↔ index = true) ∧
    ChatEncodeExtras l entry c.mem J ((if index then Budget.need 512000 else 0) + Budget.need 57 + rem) ∧
    PipeStdioInv l (FileHeap.owns J) [] { l.initial with external := c.mem } ∧
    ChatInputAt l { l.initial with external := c.mem } phase ∧ CallsTaskEntry c.mem l.tid ∧
    Loop.pipeSpent l c.mem ≤ Loop.pipeSpent l outer.mem ∧
    Loop.pipeSpent l outer.mem + 11 ≤ prefixLimit pos + Output.guideBytes pos true ∧
    Running x l.tid (Llama2c.BuildTokenizer.Encode.block kind.label kind.body c.args c.mem (t.stack ++ mainCaller))

inductive ChatStage where | first | again | encode | index | scratch | assistant | position | limit | finish

/-- Entry conditions at native handoffs in the chat loop.
    Reserved memory names the very heap whose decision-prefix ledger is paid. -/
def StageAt (l : Launch) (ds : List Decision) (H : HeapState) (stage : ChatStage)
    (p : List Decision) (x : State Img.image) : Prop :=
  let a := chatActivationAt l ds H
  match stage with
  | .first => ∃ o J rs v,
    Alloc.AtGuide a.caller a.env H a.tp a.checkpoint a.allocationKeep l.tid o J rs v replyRule ∧
    Running x l.tid (Alloc.guide v (Alloc.bufferSaved a.caller o) mainCaller) ∧ LoopCut l ds p x J 0
  | .again => ∃ tokens pos v m J phase epoch user, 0 < pos ∧ pos < 512 ∧
    Loop.ReservedPipeState l (a.loop tokens) pos v m ∧ (word v 5).setWidth 32 = BitVec.ofNat 32 pos ∧
    Loop.ReservedPipeMemoryAt l (a.loop tokens) m J phase epoch user pos ∧
    Running x l.tid (Guide.start .again v m mainCaller) ∧ LoopCut l ds p x J pos
  | .encode => ∃ tokens pos site v m c bytes J phase,
    let rem := (512 - (pos+1)) * Budget.need 57
    let entry := atPrefix l ds
    let ec : Llama2c.BuildTokenizer.Encode.ChatCall :=
      ⟨l, a.loop tokens, c, site, v, m, bytes, pos, Public.history, a.persistent, rem⟩
    let t := Prompt.Encode.called (Prompt.Encode.repeated site) c.args c.mem
    pos < 512 ∧ Llama2c.BuildTokenizer.Encode.Ready ec ∧ EncodeCaller l entry tokens v m c bytes ∧
    ChatEncodeExtras l entry c.mem J
      ((if memLoad c.mem (mainBase entry + 384) 64 = 0 then Budget.need 512000 else 0) + Budget.need 57 + rem) ∧
    PipeStdioInv l (FileHeap.owns J) [] { l.initial with external := c.mem } ∧
    ChatInputAt l { l.initial with external := c.mem } phase ∧
    Loop.pipeSpent l c.mem + 11 ≤ prefixLimit pos + Output.guideBytes pos true ∧
    Running x l.tid (t.withStack (t.stack ++ mainCaller)) ∧ LoopCut l ds p x J pos
  | .index => EncodeBlockAt l ds H .index p x
  | .scratch => EncodeBlockAt l ds H .scratch p x
  | .assistant => ∃ tokens pos again v m J phase epoch user, pos < 512 ∧
    (again = false → pos = 0) ∧ Loop.CountEntry (a.loop tokens) again pos v m ∧
    Loop.ReservedPipeMemoryAt l (a.loop tokens) m J phase epoch user (pos+1) ∧
    Loop.pipeSpent l m + 11 ≤ prefixLimit pos + Output.guideBytes pos true ∧
    Running x l.tid (Assistant.guide again v m mainCaller) ∧ LoopCut l ds p x J (pos+1)
  | .position => ∃ tokens site pos fresh v m J phase epoch user, pos < 512 ∧
    Loop.Selected (a.loop tokens) site pos fresh v m ∧
    Loop.ReservedPipeMemoryAt l (a.loop tokens) m J phase epoch user (pos+1) ∧
    Loop.pipeSpent l m ≤ prefixLimit pos + Output.guideBytes pos fresh ∧
    Running x l.tid ((ForwardSite.block site v m).withStack mainCaller) ∧ LoopCut l ds p x J (pos+1)
  | .limit => ∃ tokens site pos v w m J phase epoch user, pos < 512 ∧
    (Output.Limit.position site w).toNat = pos + 1 ∧ Loop.AtLimit site v w ∧
    Loop.ReservedPipeState l (a.loop tokens) (pos+1) w m ∧
    Loop.ReservedPipeMemoryAt l (a.loop tokens) m J phase epoch user (pos+1) ∧
    Running x l.tid (Output.atAction site .next w m mainCaller) ∧ LoopCut l ds p x J (pos+1)
  | .finish => ∃ tokens v m J phase epoch user,
    Loop.PipeState l (a.loop tokens) 512 v m ∧
    Loop.ReservedPipeMemoryAt l (a.loop tokens) m J phase epoch user 512 ∧
    Running x l.tid (Output.Limit.finalLine v m mainCaller) ∧ LoopCut l ds p x J 512

abbrev NativeSlice (l : Launch) (ds : List Decision) (H : HeapState) :=
  ChatSlice l ds (ChatReachedPoint l ds H) (fun p x => ∃ s, StageAt l ds H s p x)

/-- A stage proof is used at the caller's native handoff, before conversion
    to the non-indexed CallsSegment. -/
theorem nativePointOfSlices {l ds H}
    (start : ∀ {t}, Thread.enterFn Img.image "chat" (argsOf (Machine.ThreadContext.capture (atPrefix l ds)))
      (atPrefix l ds).external mainCaller = some t →
      NativeSlice l ds H [] (launchThread Img.image (atPrefix l ds) l.tid (some t)))
    (stages : ∀ s {p x}, StageAt l ds H s p x → NativeSlice l ds H p x)
    {p x} (reached : ChatWalkReach l ds p x) : ChatReachedPoint l ds H p x := by
  suffices current : NativeSlice l ds H p x by
    obtain ⟨_, live, next⟩ := current
    exact (next live).1
  induction reached with
  | start ent => exact start ent
  | step _ stop go eff ih =>
    obtain ⟨R, live, next⟩ := ih
    rcases (next live).2 stop go eff with same | ⟨stage, entry⟩
    · exact ⟨R, same, @next⟩
    · exact stages stage entry

end ProvableZdr.Llama2c.Parts.Chat
