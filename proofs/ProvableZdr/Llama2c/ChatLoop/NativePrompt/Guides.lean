import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls

namespace ProvableZdr.Llama2c.Parts.Chat.NativePrompt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio

/-- Values common to both callbacks of this particular prompt read. -/
structure Turn where
  site : Guide.Site
  tokens : Ptr
  pos : Nat
  J : HeapState
  visits : Nat
  sys : List UInt8
  v : Regs
  m : KernelData
  phase : ChatInputPhase

structure Slots (entry : KernelState) (t : Turn) (m : KernelData) : Prop where
  saves : Output.Epilogue.Saved (chatCaller entry) m
  tokens : memLoad m (Alloc.sp (chatCaller entry) + 8) 64 = t.tokens
  transformer : memLoad m (Alloc.sp (chatCaller entry) + 24) 64 = word (chatCaller entry).args 7
  tokenizer : memLoad m (Alloc.sp (chatCaller entry) + 32) 64 = word (chatCaller entry).args 6
  steps : memLoad m (Alloc.sp (chatCaller entry) + 44) 32 = 512
  previous : t.site = .again → memLoad m (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656
  repeatDst : t.site = .again → memLoad m (Alloc.sp (chatCaller entry) + 48) 64 = Alloc.sp (chatCaller entry) + 1168
  repeatFmt : t.site = .again → memLoad m (Alloc.sp (chatCaller entry) + 56) 64 = Alloc.sp (chatCaller entry) + 96
  system : t.site = .first → CString m (Alloc.sp (chatCaller entry) + 144) t.sys

structure MemoryAt (l : Launch) (entry : KernelState) (t : Turn) (m : KernelData) (phase : ChatInputPhase)
    : Prop extends Slots entry t m where
  stdio : PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := m}
  input : ChatInputAt l {l.initial with external := m} phase
  task : CallsTaskEntry m l.tid
  visit : ChatVisitHeap l entry m t.J
  reserve : encodeReserve entry t.pos m t.J

def turnBudget (t : Turn) := prefixLimit t.pos + Output.guideBytes t.pos true
def stillDue (t : Turn) := (if t.site = .system then Guide.Site.first.bytes.length else 0) + 11

structure Prepared (l : Launch) (entry : KernelState) (t : Turn) : Prop where
  pos : t.pos < 512
  visits : t.visits ≤ t.pos
  first : t.site ≠ .again → t.pos = 0
  later : t.site = .again → 0 < t.pos ∧ (word t.v 5).setWidth 32 = BitVec.ofNat 32 t.pos
  sysFit : t.sys.length < 512
  memory : MemoryAt l entry t t.m t.phase
  sp : word t.v 4 = Alloc.sp (chatCaller entry)
  fs : word t.v 53 = 0x418078
  df : t.v[22].get 1 = 0
  sampler : word t.v 13 = word (chatCaller entry).args 2
  controls : savedControls t.v = savedControls (chatCaller entry).args
  cli : t.site = .system → word t.v 12 = 0
  system : t.site = .first → word t.v 3 = Alloc.sp (chatCaller entry) + 144
  sentinel : Prompt.Sentinel t.m (guideDestPtr entry t.site)
  spent : Loop.pipeSpent l t.m + t.site.bytes.length + stillDue t ≤ turnBudget t

def Start (l : Launch) (ds : List Decision) (t : Turn) : ChatPred := fun p x =>
  Prepared l (atPrefix l ds) t ∧ Running x l.tid (Guide.start t.site t.v t.m mainCaller) ∧ Mark l ds t.J t.visits p x

structure Gate where
  printed : Public.Out
  c : Call
  regs : Regs

structure GatewayFacts (l : Launch) (entry : KernelState) (t : Turn) (g : Gate) : Prop where
  origin : Prepared l entry t
  gateway : Guide.PipeGateway l (FileHeap.owns t.J) (t.phase.remaining l) t.site
    {l.initial with external := g.printed.store} g.printed.values mainCaller g.c g.regs
  geom : FgetsGeom entry g.c (guideDestOff t.site)
  dest : Fgets.dest g.c = guideDestPtr entry t.site
  regs : CalleeSavedKept t.v g.printed.values
  sp : word g.printed.values 4 = Alloc.sp (chatCaller entry)
  flag : g.regs[22] = t.v[22]
  sentinel : Prompt.Sentinel (Fgets.pushed g.c) (Fgets.dest g.c)
  memory : MemoryAt l entry t (Fgets.pushed g.c) t.phase
  userSlot : t.site = .first → memLoad (Fgets.pushed g.c) (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656
  spent : Loop.pipeSpent l (Fgets.pushed g.c) ≤ Loop.pipeSpent l t.m + t.site.bytes.length

def GatewayOf (l : Launch) (ds : List Decision) (t : Turn) (g : Gate) : ChatPred := fun p x =>
  GatewayFacts l (atPrefix l ds) t g ∧ Mark l ds t.J t.visits p x ∧
    Running x l.tid (Fgets.block 17 Img.Fn.fgets.b17 g.regs (Fgets.pushed g.c) (Guide.readFrames t.site mainCaller))

def Gateway (l : Launch) (ds : List Decision) (t : Turn) : ChatPred := fun p x =>
  ∃ g, GatewayOf l ds t g p x

def ReadBackOf (l : Launch) (ds : List Decision) (t : Turn) (g : Gate) : ChatPred := fun p x =>
  let entry := atPrefix l ds
  ∃ o phase, GatewayFacts l entry t g ∧ g.c.Returns o ∧ o.values[22] = g.regs[22] ∧
    Guide.PipeReadResult l {l.initial with external := g.c.mem} {l.initial with external := o.store}
      (Fgets.dest g.c) (word o.values 0) (t.phase.remaining l) phase ∧
    Prompt.Sentinel o.store (Fgets.dest g.c) ∧
    FgetsBytesKept entry (g.c.rsp - 48) (Fgets.dest g.c) (Fgets.pushed g.c) o.store ∧
    o.store.currentSpace? = (Fgets.pushed g.c).currentSpace? ∧
    o.store.fileSystem = (Fgets.pushed g.c).fileSystem ∧
    PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := o.store} ∧ CallsTaskEntry o.store l.tid ∧
    Loop.pipeSpent l o.store = Loop.pipeSpent l (Fgets.pushed g.c) ∧
    Mark l ds t.J t.visits p x ∧ Running x l.tid (Guide.LineCall.result t.site o.values o.store mainCaller)

def Trimmed (l : Launch) (ds : List Decision) (t : Turn) : ChatPred := fun p x =>
  let entry := atPrefix l ds
  ∃ w m phase bytes, Prepared l entry t ∧ MemoryAt l entry t m phase ∧
    bytes.length < 512 ∧ CString m (guideDestPtr entry t.site) bytes ∧
    word w 4 = Alloc.sp (chatCaller entry) ∧ w[22] = t.v[22] ∧
    word w 5 = word t.v 5 ∧ word w 12 = word t.v 12 ∧ word w 13 = word t.v 13 ∧ word w 15 = word t.v 15 ∧
    (t.site ≠ .first → word w 14 = word t.v 14) ∧
    savedControls w = savedControls t.v ∧
    (t.site = .system → word w 3 = Alloc.sp (chatCaller entry) + 144) ∧
    (t.site = .first → word w 3 = word t.v 3) ∧
    (t.site = .first → memLoad m (Alloc.sp (chatCaller entry) + 16) 64 = Alloc.sp (chatCaller entry) + 656) ∧
    Loop.pipeSpent l m + stillDue t ≤ turnBudget t ∧
    Mark l ds t.J t.visits p x ∧ Running x l.tid (Guide.Strip.block t.site .next w m mainCaller)

def GuidePrint (l : Launch) (ds : List Decision) : Prop :=
  ∀ {t p x}, Start l ds t p x → Chunk .output l ds t.J t.visits (Gateway l ds t) p x

/-- A single drained block-28 visit, including EOF. The prefix already copied
    by earlier loop iterations stays in the same destination on the byte branch. -/
def Refill (l : Launch) (ds : List Decision) : Prop :=
  ∀ {t : Turn} {g : Gate} {p x v m filled} {lost rem : List UInt8},
    let entry := atPrefix l ds
    let st := Guide.readFrames t.site mainCaller
    let k := Fgets.pushed g.c
    GatewayFacts l entry t g → Mark l ds t.J t.visits p x →
    Running x l.tid (Fgets.block 28 Img.Fn.fgets.b28 v m st) →
    filled ≤ 510 → t.phase.remaining l = lost ++ rem → (rem = [] → filled = 0 ∧ lost = []) →
    PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := m} → CallsTaskEntry m l.tid →
    Fgets.ExitFrame g.c m → Fgets.Registers g.c v → v[22] = g.regs[22] →
    word v 12 = Fgets.dest g.c + BitVec.ofNat 64 filled → word v 15 = BitVec.ofNat 64 (511 - filled) →
    field m Musl.Stdio.stdin 8 64 = field m Musl.Stdio.stdin 16 64 →
    PipeInputWindow l {l.initial with external := m} rem → Prompt.Sentinel m (Fgets.dest g.c) →
    FgetsBytesKept entry (g.c.rsp - 48) (Fgets.dest g.c) k m →
    m.currentSpace? = k.currentSpace? → m.fileSystem = k.fileSystem → Loop.pipeSpent l m = Loop.pipeSpent l k →
    Chunk .input l ds t.J t.visits (fun q y => ReadBackOf l ds t g q y ∨
      ∃ (o : Uflow.Out) (byte : UInt8), rem[0]? = some byte ∧ word o.values 0 = byte.toBitVec.setWidth 64 ∧
        o.values[22] = v[22] ∧ Fgets.ExitFrame g.c o.store ∧ Fgets.Registers g.c o.values ∧
        word o.values 12 = word v 12 ∧ word o.values 15 = word v 15 ∧
        PipeInputWindow l {l.initial with external := o.store} (rem.drop 1) ∧
        PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := o.store} ∧ CallsTaskEntry o.store l.tid ∧
        Prompt.Sentinel o.store (Fgets.dest g.c) ∧ FgetsBytesKept entry (g.c.rsp - 48) (Fgets.dest g.c) m o.store ∧
        (∀ i < filled, memLoad o.store (Fgets.dest g.c + BitVec.ofNat 64 i) 8 =
          memLoad m (Fgets.dest g.c + BitVec.ofNat 64 i) 8) ∧
        o.store.currentSpace? = m.currentSpace? ∧ o.store.fileSystem = m.fileSystem ∧
        Loop.pipeSpent l o.store = Loop.pipeSpent l m ∧ Mark l ds t.J t.visits q y ∧
        Running y l.tid (Fgets.block 29 Img.Fn.fgets.b29 o.values o.store st)) p x

def Fgets (l : Launch) (ds : List Decision) : Prop :=
  ∀ {t g p x}, GatewayOf l ds t g p x → Chunk .input l ds t.J t.visits (ReadBackOf l ds t g) p x

def Trim (l : Launch) (ds : List Decision) : Prop :=
  ∀ {t g p x}, ReadBackOf l ds t g p x → Chunk .pure l ds t.J t.visits (Trimmed l ds t) p x

/-- Select all witnesses from the stage once, including the heap in its paid log. -/
def Origin (l : Launch) (ds : List Decision) (H : HeapState) (t : Turn) : ChatPred := fun p x =>
  let a := chatActivationAt l ds H
  Mark l ds t.J t.visits p x ∧ t.visits ≤ t.pos ∧ t.sys = [] ∧
    match t.site with
    | .system => ∃ o rs, t.pos = 0 ∧ t.tokens = word o.values 0 ∧ t.m = Alloc.bufferSaved a.caller o ∧
      t.phase = .system ∧ Alloc.AtGuide a.caller a.env H a.tp a.checkpoint a.allocationKeep l.tid o t.J rs t.v replyRule ∧
      Running x l.tid (Alloc.guide t.v t.m mainCaller)
    | .again => ∃ epoch user, 0 < t.pos ∧ t.pos < 512 ∧ Loop.ReservedPipeState l (a.loop t.tokens) t.pos t.v t.m ∧
      (word t.v 5).setWidth 32 = BitVec.ofNat 32 t.pos ∧
      Loop.ReservedPipeMemoryAt l (a.loop t.tokens) t.m t.J t.phase epoch user t.pos ∧
      Running x l.tid (Guide.start .again t.v t.m mainCaller)
    | .first => False

theorem originOfStage {l ds H} {again : Bool} {p x}
    (src : StageAt l ds H (if again then .again else .first) p x) :
    ∃ t, t.site = (if again then Guide.Site.again else .system) ∧ Origin l ds H t p x := by
  cases again with
  | false =>
    obtain ⟨o, J, rs, v, atGuide, run, cut⟩ := src
    obtain ⟨visits, le, paid, slot⟩ := cut.paid
    exact ⟨⟨.system, word o.values 0, 0, J, visits, [], v, Alloc.bufferSaved (chatActivationAt l ds H).caller o, .system⟩,
      rfl, ⟨cut.toChatCheckpoint, paid, slot⟩, le, rfl, o, rs, rfl, rfl, rfl, rfl, atGuide, run⟩
  | true =>
    obtain ⟨tokens, pos, v, m, J, phase, epoch, user, positive, short, state, posReg, mem, run, cut⟩ := src
    obtain ⟨visits, le, paid, slot⟩ := cut.paid
    exact ⟨⟨.again, tokens, pos, J, visits, [], v, m, phase⟩, rfl, ⟨cut.toChatCheckpoint, paid, slot⟩,
      le, rfl, epoch, user, positive, short, state, posReg, mem, run⟩

def Admission (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t p x}, Origin l ds H t p x → Start l ds t p x

def NextUser (l : Launch) (ds : List Decision) : Prop :=
  ∀ {t p x}, t.site = .system → Trimmed l ds t p x →
    Chunk .pure l ds t.J t.visits (fun q y => ∃ u, u.site = Guide.Site.first ∧ u.J = t.J ∧
      u.visits = t.visits ∧ u.tokens = t.tokens ∧ u.pos = t.pos ∧ Start l ds u q y) p x

/-- Render returns the encode entry for the same token allocation and paid heap. -/
def Encoded (l : Launch) (ds : List Decision) (H : HeapState) (t : Turn) : ChatPred := fun p x =>
  let entry := atPrefix l ds
  ∃ site v m c bytes phase,
    let rem := (512 - (t.pos+1)) * Budget.need 57
    let ec : Llama2c.BuildTokenizer.Encode.ChatCall :=
      ⟨l, (chatActivationAt l ds H).loop t.tokens, c, site, v, m, bytes, t.pos,
        Public.history, (chatActivationAt l ds H).persistent, rem⟩
    let u := Prompt.Encode.called (Prompt.Encode.repeated site) c.args c.mem
    t.pos < 512 ∧ t.visits ≤ t.pos ∧ Llama2c.BuildTokenizer.Encode.Ready ec ∧
    EncodeCaller l entry t.tokens v m c bytes ∧ ChatEncodeExtras l entry c.mem t.J
      ((if memLoad c.mem (mainBase entry + 384) 64 = 0 then Budget.need 512000 else 0) + Budget.need 57 + rem) ∧
    PipeStdioInv l (FileHeap.owns t.J) [] {l.initial with external := c.mem} ∧
    ChatInputAt l {l.initial with external := c.mem} phase ∧ Loop.pipeSpent l c.mem + 11 ≤ turnBudget t ∧
    Running x l.tid (u.withStack (u.stack ++ mainCaller)) ∧ Mark l ds t.J t.visits p x

theorem Encoded.stage {l ds H t p x} (h : Encoded l ds H t p x) : StageAt l ds H .encode p x := by
  obtain ⟨site, v, m, c, bytes, phase, pos, visits, ready, caller, extra, stdio, input, spent, run, mark⟩ := h
  exact ⟨t.tokens, t.pos, site, v, m, c, bytes, t.J, phase, pos, ready, caller, extra, stdio, input,
    spent, run, mark.loopCut visits⟩

def Render (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {t p x}, t.site ≠ .system → Trimmed l ds t p x →
    Chunk .pure l ds t.J t.visits (Encoded l ds H t) p x

end ProvableZdr.Llama2c.Parts.Chat.NativePrompt
