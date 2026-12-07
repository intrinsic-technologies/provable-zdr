import ProvableZdr.Llama2c.BuildTokenizer.Machine.Slot
import ProvableZdr.Llama2c.CallLegs.Receipts
import ProvableZdr.Llama2c.Game.Carry

/-! The caller frame carried through the `build_tokenizer` row (B4's
`FrameState` for `LoopHead`). It is relative to the row's entry state
`s₀`: the six pushed callee-saved words and the return word below and at the
entry RSP, the thread's FS base and clear direction flag, main's stack window
with the heap facts for every allocator call, the main-frame bytes the builder
never writes, and the transformer objects, which pass through to the back cut.

The tokenizer object (`base+368`, 544 bytes) and the stdio list words are
excluded: the builder writes the former, and fopen/fclose (V's `FileState`)
own the latter. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler

/-- The callee-saved registers pushed by the prologue, with their depth below the entry RSP. -/
def builderSaves : List (X86.Syntax.Reg × Nat) :=
  [(.r15,8),(.r14,16),(.r13,24),(.r12,32),(.rbp,40),(.rbx,48)]

/-- Main's bytes the builder never writes. `base` is main's RSP after its
prologue, i.e. the entry RSP plus 8. -/
def frameKeep (s₀ : KernelState) : List Range :=
  let base := reg s₀ .rsp+8
  [(base,368),(base+912,64),(memLoad s₀.external (base+8) 64,5),
    (ProvableZdr.Llama2c.Main.Mode.Test.generate.literal,9),(ProvableZdr.Llama2c.Main.Mode.Test.chat.literal,5),
    (base-1729,1),(base-1217,1)]

/-- The transformer's objects, without the register it is reached through. -/
structure TransformerMem (l : Launch) (H : HeapState) (m : KernelData) (base : BitVec 64) : Prop where
  owns : ∀ i < 26, let p := ProvableZdr.Llama2c.Main.Cleanup.transformerField m (base+80) i
    p = 0 ∨ ∃ n, (p,n) ∈ H.allocs
  distinct : ∀ i < 26, ∀ j < i, let p := ProvableZdr.Llama2c.Main.Cleanup.transformerField m (base+80) i
    p ≠ 0 → p ≠ ProvableZdr.Llama2c.Main.Cleanup.transformerField m (base+80) j
  classifier : ProvableZdr.Llama2c.Main.Cleanup.transformerField m (base+80) 9 ≠ 0
  fd : memLoad m (base+80+264) 32 = 3
  descriptor : Musl.Stdio.DescriptorIs m 3 (.file l.ports.model)
  length : memLoad m (base+80+280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen
  mapping : ProvableZdr.Llama2c.Main.Cleanup.MappedModel l H m (ProvableZdr.Llama2c.Main.Cleanup.modelBase m base)

/-- B4's frame predicate for the tokenizer row, relative to the row's entry
prefix `entry` (state `s₀ := atPrefix l entry`) and entry heap `H₀`. It holds
at every loop head and at the loop exit (body RSP, `depth = 72`), and at the
front seams, where a pending call has pushed its return word (`depth = 80`). -/
structure TokFrame (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (s : KernelState) (depth : Nat := 72) : Prop where
  /-- RSP below the entry RSP: 72 in the body after the prologue, 80 at a call's entry. -/
  rsp : reg s .rsp=reg (atPrefix l entry) .rsp-BitVec.ofNat 64 depth
  rbp : reg s .rbp=reg (atPrefix l entry) .rsp+8+368
  saved : ∀ save ∈ builderSaves,
    Word s (reg (atPrefix l entry) .rsp-BitVec.ofNat 64 save.2) 8 (reg (atPrefix l entry) save.1).toNat
  ret : Word s (reg (atPrefix l entry) .rsp) 8 0x401220
  fs : Llama2c.word (argsOf (Machine.ThreadContext.capture s)) 53=0x418078
  df : (argsOf (Machine.ThreadContext.capture s))[22].get 1=0
  heap : Llama2c.Calls.HeapHere (heapEnv l) J 0x418078 (frameKeep (atPrefix l entry)) s.external
    (reg (atPrefix l entry) .rsp+8+968) 32712 56
  layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (reg (atPrefix l entry) .rsp+8+968) 32712 56
  kept : BytesKept (atPrefix l entry).external s.external (frameKeep (atPrefix l entry))
  built : TransformerMem l J s.external (reg (atPrefix l entry) .rsp+8)
  /-- Every allocation made since the entry avoids the transformer's pointers,
      so the tables and pieces are separate from them. -/
  fresh : ∀ a ∈ J.allocs, a ∉ H₀.allocs → ∀ i < 26,
    ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp+8+80) i ≠ a.1
  /-- The row's decision history and the receipts of every call since the entry. -/
  row : entry <+: ds
  walk : CallLegs.WalkReceipts l ds entry ds
  /-- The cut facts the back cut restates. -/
  kernel : KernelFacts l s
  reentry : Reentry s
  shutdown : CallLegs.ExitReads s.external
  tid : memLoad s.external 0x4180a8 32=BitVec.ofNat 32 l.tid.val
  auxv : J.ctx.initDone=0 → Readable s.external 0x417368 8 ∧ Auxv s J (memLoad s.external 0x417368 64)
  beforeChat : BeforeChat s.external

end ProvableZdr.Llama2c.BuildTokenizer.Machine
