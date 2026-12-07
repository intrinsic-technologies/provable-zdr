import ProvableZdr.Llama2c.ChatLoop.NativeEncode.Path

namespace ProvableZdr.Llama2c.Parts.Chat.NativeEncode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Llama2c.BuildTokenizer.Encode
open NativePrompt (Leg)

open Musl.Stdio

/-- All pure continuations refer to the same outer encode invocation. -/
structure Visit where
  tokens : Ptr
  pos : Nat
  visits : Nat
  site : Prompt.Site
  caller : Regs
  before : KernelData
  outer : Call
  bytes : List UInt8
  user : List UInt8
  phase : ChatInputPhase

noncomputable abbrev Visit.ec (v : Visit) (l : Launch) (ds : List Decision) (H : HeapState) : ChatCall :=
  let a := chatActivationAt l ds H
  ⟨l,a.loop v.tokens,v.outer,v.site,v.caller,v.before,v.bytes,v.pos,Public.history,a.persistent,
    (512 - (v.pos+1)) * Budget.need 57⟩

noncomputable abbrev Visit.stack (v : Visit) :=
  (Prompt.Encode.called (Prompt.Encode.repeated v.site) v.outer.args v.outer.mem).stack ++ mainCaller

structure Context (l : Launch) (ds : List Decision) (H : HeapState) (v : Visit) : Prop where
  ready : Ready (v.ec l ds H)
  caller : EncodeCaller l (atPrefix l ds) v.tokens v.caller v.before v.outer v.bytes
  outerFloor : 0x401100 ≤ v.outer.rsp.toNat
  tokenizer : word (chatCaller (atPrefix l ds)).args 6 = mainBase (atPrefix l ds) + 368
  fit : v.user.length < 512
  pos : v.pos < 512
  visits : v.visits ≤ v.pos
  budget : Loop.pipeSpent l v.outer.mem + 11 ≤ prefixLimit v.pos + Output.guideBytes v.pos true

def mallocSite : Allocation → ChatCallSite | .index => .index | .scratch => .scratch

def After (a : Allocation) (l : Launch) (ds : List Decision) (H : HeapState)
    (v : Visit) (J : HeapState) (c : Call) : Prop :=
  match a with
  | .index =>
    SelectedEncode.MallocFrame (v.ec l ds H) (atPrefix l ds) v.user v.phase J (Budget.need 57 + (v.ec l ds H).remNeed) c ∧
      ∃ t, SelectedEncode.IndexReturn (v.ec l ds H) (atPrefix l ds) v.user v.phase J c t
  | .scratch =>
    SelectedEncode.MallocFrame (v.ec l ds H) (atPrefix l ds) v.user v.phase J (v.ec l ds H).remNeed c ∧
      SelectedEncode.ScratchReturn (v.ec l ds H) (atPrefix l ds) J c

/-- CallLegs.Admission of an actual public entry. The prefix supplies the reply history
    used when the matching RET closes the allocator slice. -/
structure RootAt (l : Launch) (ds : List Decision) (r : ChatRoot) (p : List Decision)
    (x : State Img.image) : Prop extends Prefix l ds p x where
  admitted : r.Admitted l ds
  entry : r.invocation.key.entry = ds ++ p
  start : r.invocation.start = x

def Back (l : Launch) (ds : List Decision) (r : ChatRoot) (p : List Decision) (x : State Img.image) : Prop :=
  ∃ o rs J, ChatClosed l ds (ds ++ p) r o rs J ∧
    Account l ds J (r.site.afterFixed r.visits) (r.site.afterVisits r.visits) p x ∧
    ∀ u, Thread.ret Img.image r.invocation.stack o = .next u → Running x l.tid u

def Invoke (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {r p x}, RootAt l ds r p x → Leg l ds H (Back l ds r) p x

def MallocGate (a : Allocation) (l : Launch) (ds : List Decision) (H : HeapState) : ChatPred := fun p x =>
  ∃ v : Visit, ∃ J c w r, Context l ds H v ∧ (a = .index → v.visits = 0) ∧
    AllocArgs a c w ∧ SelectedEncode.Malloc l (atPrefix l ds) J a c (After a l ds H v) ∧
    r.site = mallocSite a ∧ r.call = SelectedEncode.mallocCall l (atPrefix l ds) J (a.child c w) ∧
    r.pos = v.pos ∧ r.visits = v.visits ∧ r.invocation.stack = EncodeNative.frames a v.stack ∧ RootAt l ds r p x

/-- Pre-call timer expiries can be moved back across the register setup and
    return-address push. Reconstruct the typed malloc at that retimed store. -/
def SelectMalloc (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ (a : Allocation) {p x}, EncodeBlockAt l ds H a p x →
    ∃ v : Visit, ∃ J, ∃ c : Call, Context l ds H v ∧ (a = .index → v.visits = 0) ∧
      Account l ds J ((mallocSite a).fixed v.visits) v.visits p x ∧
      Running x l.tid (block a.label a.body c.args c.mem v.stack) ∧
      0x401100 ≤ (c.rsp - 8).toNat ∧
      ∀ k, TimersExpired c.mem k →
        SelectedEncode.Malloc l (atPrefix l ds) J a ⟨c.args,k⟩ (After a l ds H v)

def Dispatch (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ (a : Allocation) {p x}, EncodeBlockAt l ds H a p x → Leg l ds H (MallocGate a l ds H) p x

def Returned (a : Allocation) (l : Launch) (ds : List Decision) (H : HeapState) : ChatPred := fun p x =>
  ∃ v : Visit, ∃ J o, Context l ds H v ∧ (a = .index → v.visits = 0) ∧
    Account l ds J ((mallocSite a).afterFixed v.visits) ((mallocSite a).afterVisits v.visits) p x ∧
    Running x l.tid (EncodeNative.returnedAt a o v.stack) ∧ After a l ds H v J ⟨o.values,o.store⟩

def PayMalloc (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ (a : Allocation) {p x}, MallocGate a l ds H p x → Leg l ds H (Returned a l ds H) p x

/-- A successful seed/body leaves block 21 ready to tail-jump with exactly the
    pointer and heap delivered by the scratch malloc. -/
def ReleaseData (ec : ChatCall) (entry : KernelState) (J : HeapState) (ptr : Ptr)
    (v : Regs) (m : KernelData) : Prop :=
  ∃ g ids, SelectedEncode.Release ec entry J ptr g v m ∧ Stored m g.array g.num ids ∧
    Sequence ids ∧ ids.length ≤ 1152

def FreeGate (l : Launch) (ds : List Decision) (H : HeapState) : ChatPred := fun p x =>
  ∃ t : Visit, ∃ J ptr v m w r, Context l ds H t ∧ ReleaseData (t.ec l ds H) (atPrefix l ds) J ptr v m ∧
    ReleaseArgs t.outer v w m ∧ r.site = .release ∧
    r.call = ⟨⟨w,m⟩,heapEnv l,J,0x418078,encodeFreeKeep (atPrefix l ds)⟩ ∧
    r.pos = t.pos ∧ r.visits = t.visits+1 ∧ r.invocation.stack = t.stack ∧ RootAt l ds r p x

def ReleaseTimers : Prop :=
  ∀ {ec entry J ptr v m k}, ReleaseData ec entry J ptr v m → TimersExpired m k → ReleaseData ec entry J ptr v k

def InstalledTimers : Prop :=
  ∀ {ec entry user phase J w m k}, SelectedEncode.Installed ec entry user phase J ⟨w,m⟩ →
    TimersExpired m k → SelectedEncode.Installed ec entry user phase J ⟨w,k⟩

/-- These are the three concrete null stores in encode. The certificate covers
    the same residual with a possibly expired store. -/
def NullEnd (l : Launch) (u : Thread KernelData) : Prop :=
  u.fn = "encode" ∧ ChatStack u.stack ∧
    ∀ k, TimersExpired u.cursor.store k → CallsTaskEntry k l.tid →
      Nonempty (StoreFaultThread Img.instrs.knows Img.image l.tid (u.withStore k)) ∧
        (FaultAt 0x404a04 2 (u.withStore k) ∨ FaultAt 0x404817 5 (u.withStore k) ∨
         FaultAt 0x4048fe 2 (u.withStore k))

def FaultPoint (l : Launch) (ds : List Decision) : ChatPred := fun p x =>
  ∃ J fixed visits u, Account l ds J fixed visits p x ∧ paidPageCap fixed visits ≤ chatPageCap 512 ∧
    Running x l.tid u ∧ NullEnd l u

def FaultLeg (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {p x}, FaultPoint l ds p x → NativeSlice l ds H p x

def IndexRoute : Prop :=
  ∀ {l ds H v J} {o : Public.Out}, Context l ds H v → After .index l ds H v J ⟨o.values,o.store⟩ →
    let start := EncodeNative.returnedAt .index o v.stack
    (∃ w k, Path start (block 2 Img.Fn.encode.b2 w k v.stack) ∧
      SelectedEncode.Installed (v.ec l ds H) (atPrefix l ds) v.user v.phase J ⟨w,k⟩) ∨
    (∃ u, Path start u ∧ start ≠ u ∧ NullEnd l u)

def ScratchRoute : Prop :=
  ∀ {l ds H v J} {o : Public.Out}, Context l ds H v → After .scratch l ds H v J ⟨o.values,o.store⟩ →
    let start := EncodeNative.returnedAt .scratch o v.stack
    (∃ z m, Path start (block 21 Img.Fn.encode.b21 z m v.stack) ∧
      ReleaseData (v.ec l ds H) (atPrefix l ds) J (word o.values 0) z m) ∨
    (∃ u, Path start u ∧ start ≠ u ∧ NullEnd l u)

def ReleaseBlock (l : Launch) (ds : List Decision) (H : HeapState) : ChatPred := fun p x =>
  ∃ t : Visit, ∃ J ptr z m, Context l ds H t ∧
    Account l ds J (ChatCallSite.release.fixed (t.visits+1)) (t.visits+1) p x ∧
    ReleaseData (t.ec l ds H) (atPrefix l ds) J ptr z m ∧ Running x l.tid (block 21 Img.Fn.encode.b21 z m t.stack)

def ExitTo (a : Allocation) (l : Launch) (ds : List Decision) (H : HeapState) : ChatPred :=
  match a with
  | .index => StageAt l ds H .scratch
  | .scratch => ReleaseBlock l ds H

def RunReturn (a : Allocation) (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {p x}, Returned a l ds H p x →
    Leg l ds H (fun q y => ExitTo a l ds H q y ∨ FaultPoint l ds q y) p x

def OpenFree (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {p x}, ReleaseBlock l ds H p x → Leg l ds H (FreeGate l ds H) p x

def FinishFree (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {p x}, FreeGate l ds H p x → Leg l ds H (StageAt l ds H .assistant) p x

end ProvableZdr.Llama2c.Parts.Chat.NativeEncode
