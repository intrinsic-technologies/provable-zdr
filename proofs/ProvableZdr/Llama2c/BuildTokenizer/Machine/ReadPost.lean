import ProvableZdr.Llama2c.BuildTokenizer.Machine.GuardSpan
import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticEndpoints

/-! The FILE-domain interface of the builder's reads, produced by the FILE
owner. `ReadReady` admits a one-item fread at its entry; `ReadPost` gives the
memory after its RET; `ShortReadExit` runs the shared short-read diagnostic
from block 22. The builder's frame splits into its memory part `TokMem`,
which these produce, and the register, kernel and history facts, which the
row supplies. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img

/-- The memory-only part of the builder's frame on a store `m`. -/
structure TokMem (l : Launch) (entry : List Decision) (J : HeapState) (m : KernelData) : Prop where
  saved : ∀ save ∈ builderSaves, ∀ s : KernelState, s.external = m →
    Composition.Word s (reg (atPrefix l entry) .rsp-BitVec.ofNat 64 save.2) 8 (reg (atPrefix l entry) save.1).toNat
  ret : ∀ s : KernelState, s.external = m → Composition.Word s (reg (atPrefix l entry) .rsp) 8 0x401220
  heap : Llama2c.Calls.HeapHere (heapEnv l) J 0x418078 (frameKeep (atPrefix l entry)) m
    (reg (atPrefix l entry) .rsp+8+968) 32712 56
  kept : BytesKept (atPrefix l entry).external m (frameKeep (atPrefix l entry))
  built : TransformerMem l J m (reg (atPrefix l entry) .rsp+8)
  shutdown : CallLegs.ExitReads m
  tid : memLoad m 0x4180a8 32 = BitVec.ofNat 32 l.tid.val
  beforeChat : BeforeChat m

/-- The memory part of a frame. -/
theorem TokFrame.mem {l entry H₀ ds J s depth} (frame : TokFrame l entry H₀ ds J s depth) :
    TokMem l entry J s.external :=
  ⟨fun save member t eq => by
      have := frame.saved save member
      unfold Composition.Word at this ⊢; rw [eq]; exact this,
    fun t eq => by
      have := frame.ret
      unfold Composition.Word at this ⊢; rw [eq]; exact this,
    frame.heap,frame.kept,frame.built,frame.shutdown,frame.tid,frame.beforeChat⟩

/-- **FILE readiness at a read's entry** (FILE owner). The state `y` is the
    fread entry reached by `readWalk` (`ReadPos.atEntry` / `readCallState`);
    `k` is the store before the CALL's return-word store, where the FILE
    facts are given. -/
def ReadReady (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {f : Build.Field} {ds J} {y : State image} {v w k fp pos}, f ≠ .piece →
    TokFrame l entry H₀ ds J y.machine 80 → Calls.AllocatorReplies.PhysicalFacts l y.machine →
    FileStateAt l J {y.machine with external := k} fp pos → Build.ReadArgs f v w k →
    y.machine.external = Build.pushed v (f.store v k) f.pc →
    Fread.Timer.RegularReady (Build.readCtx f v w k)

/-- **The memory after a read's RET** (FILE owner). Every outcome keeps the
    frame's memory, any caller-frame ranges `K` above the return slot and apart
    from the destination, and the FILE representation; a full item also advances the
    cursor by the item and delivers the file's bytes at the destination. -/
def ReadPost (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {f : Build.Field} {ds J} {y : State image} {v w k fp pos out rs} (K : List Range), f ≠ .piece →
    (∀ r ∈ K, Llama2c.Calls.InWindow (reg (atPrefix l entry) .rsp+8+968) 1048 56 r ∧ NumDisjoint r (f.dst v k,(f.size v).toNat)) →
    TokFrame l entry H₀ ds J y.machine 80 → Calls.AllocatorReplies.PhysicalFacts l y.machine →
    FileStateAt l J {y.machine with external := k} fp pos → Build.ReadArgs f v w k →
    y.machine.external = Build.pushed v (f.store v k) f.pc →
    Fread.Timer.regularSpec.post (Build.readCtx f v w k) out rs →
    TokMem l entry J out.store ∧ BytesKept y.machine.external out.store K ∧
    PipeStdioInv l (FileHeap.owns J) [⟨fp,.tokenizer⟩] {y.machine with external := out.store} ∧
    (Llama2c.word out.values 0 = 0 → ExitFile.consumed out.store fp) ∧
    (Llama2c.word out.values 0 = 1 →
      FileStateAt l J {y.machine with external := out.store} fp (pos + (f.size v).toNat) ∧
      ∀ i < (f.size v).toNat, memLoad out.store (f.dst v k + BitVec.ofNat 64 i) 8 =
        (Spec.Llama2c.tokBytes.toList.getD (pos+i) 0).toBitVec)

/-- **The short-read diagnostic** (FILE owner). At block 22, after a read
    returned zero items, with the frame, heap, physical facts and the linked
    FILE, the row reaches its diagnostic finish, charging only the budget after
    the `fwrite` call (`ShortReadExit` charges the whole diagnostic). -/
def ShortReadExitTail (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {ds J} {z : State image} {w fp}, TokFrame l entry H₀ ds J z.machine 72 → HeapAt l ds J →
    Calls.AllocatorReplies.PhysicalFacts l z.machine →
    PipeStdioInv l (FileHeap.owns J) [⟨fp,.tokenizer⟩] z.machine →
    ExitFile.consumed z.machine.external fp →
    (Ladder.trace P l.initial ds).ending = .exhausted → atPrefix l ds = z.machine →
    Agrees instrs.lifting z → Running z l.tid (Build.block 22 Fn.build_tokenizer.b22 w z.machine.external entryStack) →
    OnlyTask z.machine l.tid → DiagnosticFinish l ds (atPrefix l entry) z.machine

end ProvableZdr.Llama2c.BuildTokenizer.Machine
