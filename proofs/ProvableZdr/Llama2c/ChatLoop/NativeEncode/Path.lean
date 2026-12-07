import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Prefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.WriteCheck

namespace ProvableZdr.Llama2c.Parts.Chat.NativeEncode

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Llama2c.BuildTokenizer.Encode
open NativePrompt (Leg)

open Llama2c.Main.BuildTokenizerSampler

/-- The row history at a physical prefix, including the replies predating encode. -/
structure Prefix (l : Launch) (ds p : List Decision) (x : State Img.image) : Prop where
  exhausted : (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted
  machine : atPrefix l (ds ++ p) = x.machine
  agrees : Agrees Img.instrs.lifting x
  phys : Parts.Chat.ChatPhysInv l x.machine
  history : ∃ rs, NativeReplies l ds (ds ++ p) rs ∧ Public.history.holds rs

structure Account (l : Launch) (ds : List Decision) (J : HeapState) (fixed : List Nat)
    (visits : Nat) (p : List Decision) (x : State Img.image) : Prop extends Prefix l ds p x where
  anchor : ∃ a turns, p = a ++ turns ∧ ChatPaid l ds (ds ++ a) J fixed visits ∧
    NoReturn l (ds ++ a) turns
  pages : ReceiptPagesAt l (ds ++ p) (paidPageCap fixed visits)
  closed : RowReceiptLog l ds (ds ++ p) []

/-- The residual body and saved labels at a single source. The physical observation
    is made at the current store, including after an expiry. -/
structure Instruction (u : Thread KernelData) : Prop where
  member : Certificates.ChatCode.RegisteredExt.chatAllocMember u.fn
  reach : Certificates.ChatCode.ReachExt.chatReach u.fn u.label
  stack : ChatStack u.stack
  inside : u.fn ≠ "main"
  writes : BodyKeeps u.cursor.body
  timers : ExpiryLocal Img.code u.cursor.body
  observe : ∀ {l : Launch} {x k}, Agrees Img.instrs.lifting x → Running x l.tid (u.withStore k) →
    MallocReach.ordinaryPC x.machine.RIP = true ∧ ChatDecode l x

/-- Half-open coverage includes CALL and the matching RET as instruction sources.
    The public malloc/free endpoint can therefore be passed to the allocator. -/
def Path (a b : Thread KernelData) : Prop :=
  ∃ n, StepsN Img.image n a b ∧ ∀ i u, i < n → StepsN Img.image i a u → Instruction u

def Transport (l : Launch) (ds : List Decision) (H : HeapState) : Prop :=
  ∀ {J fixed visits p x a b}, Account l ds J fixed visits p x →
    paidPageCap fixed visits ≤ chatPageCap 512 → Running x l.tid a → Path a b → a ≠ b →
    Leg l ds H (fun q y => Account l ds J fixed visits q y ∧
      Running y l.tid (b.withStore y.machine.external) ∧ TimersExpired b.cursor.store y.machine.external) p x

/-- Static rows for entering a linked block. Residuals within the block inherit
    writes and locality through instruction advance. -/
structure Code (names : List String) : Prop where
  bodies : ∀ {fn e b body}, fn ∈ names → Img.image.entry fn = some e →
    Certificates.ChatCode.ReachExt.chatReach fn b → e.func.blocks b = some body →
    BodyKeeps body ∧ ExpiryLocal Img.code body
  observe : ∀ {l : Launch} {x} {u : Thread KernelData}, u.fn ∈ names → Certificates.ChatCode.ReachExt.chatReach u.fn u.label →
    Agrees Img.instrs.lifting x → Running x l.tid u →
    MallocReach.ordinaryPC x.machine.RIP = true ∧ ChatDecode l x

def searchNames := ["bsearch", "compare_tokens", "strcmp"]
def sortNames := ["qsort", "__qsort_r", "sift", "trinkle", "cycle", "wrapper_cmp", "compare", "memcpy"]

/-- The public sort is specialized to encode's comparator in its concrete precondition.
    The annotation extends under any labelled caller through the final RET. -/
def SortCall : Prop :=
  ∀ c : Qsort.Release, Qsort.publicSpec.pre c c.args c.mem →
    ∃ t o, Thread.enterFn Img.image "qsort" c.args c.mem [] = some t ∧ Qsort.publicSpec.post c o ∧
      ∀ st u, ChatStack st → Thread.ret Img.image st o = .next u → Path (t.withStack st) u

def Install : Prop :=
  ∀ {v m t dst E J} (st : Frames), ChatStack st → SortGeometry v m t dst E J → IndexRegs v t dst 0 →
    ∃ y k src, Path (block 48 Img.Fn.encode.b48 v m st) (block 2 Img.Fn.encode.b2 y k st) ∧
      Sorted k dst src ∧ (∀ i < 32000, memLoad k (SortTree.cell dst i) 64 = t.ptr m (src i)) ∧
      CalleeSavedKept v y ∧ word y 4 = word v 4 ∧ y[22].get 1 = 0 ∧
      KeptBytes m k (indexWritesAll (word v 4) dst)

def LookupPath : Prop :=
  ∀ (a : SearchSite) {v m key src} (st : Frames), ChatStack st → SearchMemory a v m key src →
    ∃ o : Public.Out, Path (block a.label a.body v m st) (block (a.label+1) a.after o.values o.store st) ∧
      Lookup o.store (word o.values 0) key ∧ CalleeSavedKept v o.values ∧ word o.values 4 = word v 4 ∧
      o.values[22] = v[22] ∧ KeptBytes m o.store (a.stackWrites (word v 4))

def SeedPath : Prop :=
  ∀ {v m bs src} (st : Frames), ChatStack st → StartRoom v m bs src →
    ∃ w k i, Path (block 22 Img.Fn.encode.b22 v m st) (block 33 Img.Fn.encode.b33 w k st) ∧
      Stored k (word v 5) (word v 14) [1,i] ∧ Sequence [1,i] ∧
      CString k (word w 3) (91::bs) ∧ word w 0 = 91 ∧ CalleeSavedKept v w ∧
      word w 4 = word v 4 ∧ w[22] = v[22] ∧ KeptBytes m k (seedWrites (word v 4) (word v 5) (word v 14))

def InputPath : Prop :=
  ∀ {g v m b bs ids} (st : Frames), ChatStack st → InputRoom g → InputState g v m (b::bs) ids →
    ∃ w k out, Path (block 33 Img.Fn.encode.b33 v m st) (block 5 Img.Fn.encode.b5 w k st) ∧
      InputState g w k [] out

def FormatPath : Prop :=
  ∀ {v m} (st : Frames) (a b : Nat), ChatStack st → a < 32000 → b < 32000 → PairRoom v m →
    (∀ w, PairArgs v w m → Musl.Fmt.Print.SprintfEntry (pairCall v w m a b)) →
    ∃ w, ∃ o : Public.Out, let c := pairCall v w m a b
      Path (block 8 Img.Fn.encode.b8 v m st) (block 9 Img.Fn.encode.b9 o.values o.store st) ∧
      PairArgs v w m ∧ c.Returns o ∧ o.values[22] = v[22] ∧
      CString o.store (word v 12) (Calls.Tokenizer.piece a ++ Calls.Tokenizer.piece b) ∧
      KeptBytes m o.store ([(word v 4-8,8)] ++ [Musl.Fmt.Print.output c,Musl.Fmt.Print.scratch c])

def MergePath : Prop :=
  ∀ {g ids v m} (st : Frames), ChatStack st → MergeArea g → MergeState g ids v m →
    (∀ k, KeptBytes g.seed k g.mergeWrites → Readable k (g.sp + 12) 1 ∧ memLoad k (g.sp + 12) 8 = 0) →
    ∃ w k out, Path (block 5 Img.Fn.encode.b5 v m st) (block 21 Img.Fn.encode.b21 w k st) ∧ MergeState g out w k

end ProvableZdr.Llama2c.Parts.Chat.NativeEncode
