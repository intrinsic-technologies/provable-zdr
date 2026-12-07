import ProvableZdr.Llama2c.Launch.TransformerCompute
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontBound
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontTables
import ProvableZdr.Llama2c.Calls.AllocatorReplies.Safety
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeferredExpiry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowEntry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowFrame
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FileState
import ProvableZdr.Llama2c.BuildTokenizer.BuildPlan
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainMalloc
import ProvableZdr.Llama2c.Launch.ParsedSlot

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Musl.Stdio Img

/-- Facts for one exhausted tokenizer prefix, with the exact heap and
    the body or public-call stack depth. -/
structure FrontReached (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (x : State image) (j depth : Nat) : Prop where
  exhausted : (Ladder.trace P l.initial ds).ending = .exhausted
  state : atPrefix l ds = x.machine
  agrees : Agrees instrs.lifting x
  only : OnlyTask x.machine l.tid
  physical : Calls.AllocatorReplies.PhysicalFacts l x.machine
  heap : HeapAt l ds J
  frame : TokFrame l entry H₀ ds J x.machine depth
  account : FrontAccount l J j
  receipts : FrontBound l ds j

/-- The tokenizer pathname and the unopened stdio state used when the
    builder invokes fopen. RBX holds the path after the prologue. -/
structure BeforeFopen (l : Launch) (entry : List Decision) (J : HeapState) (s : KernelState) : Prop where
  streams : Concrete.StdioInv l s J
  pristine : Pristine l s
  path : ParsedPath J s.external (reg (atPrefix l entry) .rsp + 8) (reg (atPrefix l entry) .rsi) 116
  openRoom : Nonempty (OpenEntry.KernelRoom s.external (reg (atPrefix l entry) .rsi) true)
  unmapped : ReadCheckpoint.UnmappedFile (Memory.space s.external) l.ports.tokenizer
  zero : (Memory.space s.external).mappingAt? 0 = none

/-- Entry heap bytes and the libc GS word at a tokenizer front boundary. -/
structure FrontMemory (s : KernelState) (H : HeapState) (m : KernelData) : Prop where
  bytes : BytesKept s.external m H.allocs
  gs : GsGlobal m

/-- Block 0 has pushed the vocabulary malloc's caller word. Timer expiries
    may already have shifted the thread's store. -/
structure TableEntry (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (x : State image) (w : Regs) : Prop
    extends FrontReached l entry H₀ ds H₀ x 0 80 where
  args : Build.TableArgs (entryCall (atPrefix l entry)) w
  running : ∃ u, Running x l.tid u ∧ Shifted (tableTarget (atPrefix l entry) w) u
  files : BeforeFopen l entry H₀ x.machine
  memory : FrontMemory (atPrefix l entry) H₀ x.machine.external

/-- Saved MXCSR bits of the lifted register bank relative to the entry machine. -/
def FrontControls (s : KernelState) (v : Regs) : Prop :=
  (savedControls v).2 = (savedControls (argsOf (Machine.ThreadContext.capture s))).2

/-- Block 2 at 0x40421b. The first return has been stored into the tokenizer
    and the second return is still in RAX. Either pointer may be NULL. -/
structure TablesBack (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (x : State image) (tables : Tables) : Prop
    extends FrontReached l entry H₀ ds J x 2 72 where
  running : ∃ v, Running x l.tid (Build.block 2 Fn.build_tokenizer.b2 v x.machine.external entryStack) ∧
    Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078
  ownership : TableOwnership H₀ J tables
  vocab : memLoad x.machine.external (reg x.machine .rbp) 64 = tables.vocab
  scores : reg x.machine .rax = tables.scores
  count : memLoad x.machine.external (reg x.machine .rbp + 24) 32 = 32000
  files : BeforeFopen l entry J x.machine
  retained : ∀ r ∈ H₀.allocs, r ∈ J.allocs
  memory : FrontMemory (atPrefix l entry) H₀ x.machine.external
  controls : FrontControls (atPrefix l entry) (argsOf (Machine.ThreadContext.capture x.machine))

/-- Block 8 at 0x40440b after the successful fopen guard. The header read
    will supply the tokenizer's maximum piece length. -/
structure HeaderEntry (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (x : State image) (tables : Tables) (fp : Ptr) : Prop
    extends FrontReached l entry H₀ ds J x 3 72 where
  running : ∃ v, Running x l.tid (Build.block 8 Fn.build_tokenizer.b8 v x.machine.external entryStack) ∧
    Build.AtScores (mainCaller (atPrefix l entry)) (entryCall (atPrefix l entry)) v 0x418078
  ownership : TableOwnership H₀ J tables
  file : FileStateAt l J x.machine fp 0
  nonnull : fp ≠ 0
  fpAt : reg x.machine .rax = fp
  read : Readable x.machine.external (reg x.machine .rbp) 544
  vocab : memLoad x.machine.external (reg x.machine .rbp) 64 = tables.vocab
  scores : memLoad x.machine.external (reg x.machine .rbp + 8) 64 = tables.scores
  sorted : memLoad x.machine.external (reg x.machine .rbp + 16) 64 = 0
  count : memLoad x.machine.external (reg x.machine .rbp + 24) 32 = 32000
  bytes : ∀ v : UInt8, let p := reg x.machine .rbp + BitVec.ofNat 64 (2*v.toNat) + 32
    memLoad x.machine.external p 8 = v.toBitVec ∧ memLoad x.machine.external (p+1) 8 = 0

/-- Block 10 at 0x40442e after a full four-byte fread. The caller enters
    the piece loop with the same tables and with the FILE at byte four. -/
structure HeaderDone (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (x : State image) (tables : Tables) (fp : Ptr) : Prop
    extends FrontReached l entry H₀ ds J x 3 72 where
  running : ∃ v, Running x l.tid (Build.block 10 Fn.build_tokenizer.b10 v x.machine.external entryStack)
  ownership : TableOwnership H₀ J tables
  object : Build.Object x.machine.external (reg x.machine .rbp) tables
  file : FileStateAt l J x.machine fp 4
  fpAt : reg x.machine .r12 = fp
  bytes : reg x.machine .r13 = 128000
  count : (reg x.machine .r15).setWidth 32 = 32000

end ProvableZdr.Llama2c.BuildTokenizer.Machine
