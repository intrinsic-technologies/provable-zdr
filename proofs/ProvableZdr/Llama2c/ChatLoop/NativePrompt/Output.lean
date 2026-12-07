import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Guides

namespace ProvableZdr.Llama2c.Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio

structure Visit where
  tokens : Ptr
  pos : Nat
  J : HeapState
  visits : Nat

def CountAt (l : Launch) (ds : List Decision) (H : HeapState) (t : Visit) (again : Bool) : ChatPred := fun p x =>
  let a := chatActivationAt l ds H
  ∃ v m phase epoch user, t.pos < 512 ∧ t.visits ≤ t.pos+1 ∧ (again = false → t.pos = 0) ∧
    Loop.CountEntry (a.loop t.tokens) again t.pos v m ∧
    Loop.ReservedPipeMemoryAt l (a.loop t.tokens) m t.J phase epoch user (t.pos+1) ∧
    Loop.pipeSpent l m ≤ prefixLimit t.pos + Output.guideBytes t.pos true ∧
    Running x l.tid (Assistant.count again v m mainCaller) ∧ Mark l ds t.J t.visits p x

def AssistantPrint (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t : Visit} {again p x v m phase epoch user},
    let a := chatActivationAt l ds H
    t.pos < 512 → t.visits ≤ t.pos+1 → (again = false → t.pos = 0) →
    Loop.CountEntry (a.loop t.tokens) again t.pos v m →
    Loop.ReservedPipeMemoryAt l (a.loop t.tokens) m t.J phase epoch user (t.pos+1) →
    Loop.pipeSpent l m + 11 ≤ prefixLimit t.pos + Output.guideBytes t.pos true →
    Running x l.tid (Assistant.guide again v m mainCaller) → Mark l ds t.J t.visits p x →
    Chunk .output l ds t.J t.visits (CountAt l ds H t again) p x

def SelectCount (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t again p x}, CountAt l ds H t again p x → Chunk .pure l ds t.J t.visits (StageAt l ds H .position) p x

inductive FileOp where | newline | flush
def FileOp.fn : FileOp → String | .newline => "putchar" | .flush => "fflush"
def FileOp.fresh : FileOp → Nat | .newline => 1 | .flush => 0
def FileOp.arg : FileOp → Ptr | .newline => 10 | .flush => Musl.Stdio.stdout

/-- Both stdout callers push their return address at chat SP minus eight.
    The physical FILE selects the buffered, first-probe or installed-writer path. -/
structure FileEntry (op : FileOp) (l : Launch) (entry : KernelState) (J : HeapState)
    (c : Call) (phase : ChatInputPhase) : Prop where
  arg : word c.args 7 = op.arg
  ret : c.Returnable
  rsp : c.rsp = (mainBase entry + 968) - 3360
  fs : word c.args 53 = 0x418078
  df : c.args[22].get 1 = 0
  alive : ChatPersistent l entry c.mem
  stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := c.mem}
  input : ChatInputAt l {l.initial with external := c.mem} phase
  current : CallsTaskEntry c.mem l.tid
  credit : Loop.pipeSpent l c.mem + op.fresh ≤ Spec.Llama2c.outMax

structure FileReturn (op : FileOp) (l : Launch) (entry : KernelState) (J : HeapState)
    (c : Call) (phase : ChatInputPhase) (o : Public.Out) (rs : Public.Replies) : Prop where
  abi : c.Returns o
  df : o.values[22] = c.args[22]
  history : Public.history.holds rs
  alive : ChatPersistent l entry o.store
  stdio : PipeStdioInv l (FileHeap.owns J) [] {l.initial with external := o.store}
  input : ChatInputAt l {l.initial with external := o.store} phase
  task : CallsTaskEntry o.store l.tid
  spent : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l c.mem + op.fresh
  frame : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) c.mem o.store
  space : o.store.currentSpace? = c.mem.currentSpace?
  fs : o.store.fileSystem = c.mem.fileSystem

def FileCall (op : FileOp) (l : Launch) (ds : List Decision) : Prop :=
  ∀ {J c phase}, FileEntry op l (atPrefix l ds) J c phase →
    Callee .output l ds J op.fn c (FileReturn op l (atPrefix l ds) J c phase)

/-- Save the model selection at its own call, through the sampled-output branch. -/
structure Selection extends Visit where
  site : Compute.Greedy.Site
  fresh : Bool
  v : Regs
  m : KernelData

def SelectedAt (l : Launch) (ds : List Decision) (H : HeapState) (t : Selection) : ChatPred := fun p x =>
  let a := chatActivationAt l ds H
  ∃ phase epoch user, t.pos < 512 ∧ t.visits ≤ t.pos+1 ∧
    Loop.Selected (a.loop t.tokens) t.site t.pos t.fresh t.v t.m ∧
    Loop.ReservedPipeMemoryAt l (a.loop t.tokens) t.m t.J phase epoch user (t.pos+1) ∧
    Loop.pipeSpent l t.m ≤ prefixLimit t.pos + Output.guideBytes t.pos t.fresh ∧
    Running x l.tid ((ForwardSite.block t.site t.v t.m).withStack mainCaller) ∧ Mark l ds t.J t.visits p x

def SampledAt (l : Launch) (ds : List Decision) (H : HeapState) (t : Selection) : ChatPred := fun p x =>
  let a := chatActivationAt l ds H
  ∃ out store phase epoch user, t.pos < 512 ∧ t.visits ≤ t.pos+1 ∧
    Loop.Selected (a.loop t.tokens) t.site t.pos t.fresh t.v t.m ∧
    ForwardSite.Sampled t.site t.v out t.m ∧
    Loop.ReservedPipeMemoryAt l (a.loop t.tokens) store t.J phase epoch user (t.pos+1) ∧
    memLoad store (Alloc.sp a.caller + 92) 32 = Assistant.length t.v ∧
    BytePiecesOk store (word a.caller.args 6) ∧
    Loop.pipeSpent l store ≤ prefixLimit t.pos + Output.guideBytes t.pos t.fresh ∧
    Running x l.tid ((t.site.atPhase .finish Img.place_chat out store).withStack mainCaller) ∧
    Mark l ds t.J t.visits p x

def Model (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t p x}, SelectedAt l ds H t p x → Chunk .pure l ds t.J t.visits (SampledAt l ds H t) p x

def PositionOutput (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t p x}, SampledAt l ds H t p x → Chunk .output l ds t.J t.visits (StageAt l ds H .limit) p x

/-- The trailing putchar's typed return is kept at chat block 47, before the
    epilogue moves the token pointer and tail-jumps to the public free. -/
def LastAt (l : Launch) (ds : List Decision) (H : HeapState) (t : Visit) : ChatPred := fun p x =>
  let a := chatActivationAt l ds H
  ∃ v m c o rs q source, t.pos = 512 ∧ t.visits ≤ 512 ∧
    Mark l ds t.J t.visits q source ∧ Running source l.tid (Output.Limit.finalLine v m mainCaller) ∧
    Loop.PipeState l (a.loop t.tokens) 512 v m ∧ Output.Newline.Args .trailing v m c ∧
    Public.LastPrinted a t.tokens t.J c m o rs ∧ NativeReplies l (ds ++ q) (ds ++ p) rs ∧
    word o.values 4 = Alloc.sp a.caller ∧ savedControls o.values = savedControls a.caller.args ∧
    o.values[22].get 1 = 0 ∧ ChatVisitHeap l (atPrefix l ds) o.store t.J ∧ Mark l ds t.J t.visits p x ∧ Running x l.tid (Output.Newline.finish o.values o.store mainCaller)

def FinalPrint (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t : Visit} {p x v m phase epoch user},
    let a := chatActivationAt l ds H
    t.pos = 512 → t.visits ≤ 512 → Loop.PipeState l (a.loop t.tokens) 512 v m →
    Loop.ReservedPipeMemoryAt l (a.loop t.tokens) m t.J phase epoch user 512 →
    Running x l.tid (Output.Limit.finalLine v m mainCaller) → Mark l ds t.J t.visits p x →
    Chunk .output l ds t.J t.visits (LastAt l ds H t) p x

def TailDispatch (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t p x}, LastAt l ds H t p x → NativeSlice l ds H p x

end ProvableZdr.Llama2c.Parts.Chat.NativePrompt
