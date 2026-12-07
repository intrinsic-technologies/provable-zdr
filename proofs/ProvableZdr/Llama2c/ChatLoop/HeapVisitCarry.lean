import ProvableZdr.Llama2c.ChatLoop.HeapVisitFacts
import ProvableZdr.Llama2c.ChatLoop.EncodeVisitReserve
import ProvableZdr.Llama2c.ChatLoop.LastPutchar
import ProvableZdr.Llama2c.ChatLoop.PipeFgets
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.ChatLoop.Loop.Select
import ProvableZdr.Llama2c.ChatLoop.Loop.Storage

/-! Carry the selected heap's visit facts (`ChatVisitHeap`) and the tokenizer's
    sorted-pointer word across the three kinds of prompt-turn memory steps:
    chat-local writes, `stdout` output (`StdoutBytesKept`) and `fgets`
    (`FgetsBytesKept`). With the current process, these move the encode
    reserve (`encodeReserveAt.transport`). -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls

/-- The visit facts and the sorted-pointer word survive any step that keeps
    the selected heap's main state, its live allocation bytes and main's frame. -/
theorem ChatVisitHeap.ofFrame {l entry m m' H}
    (visit : ChatVisitHeap l entry m H) (main' : MainHeapState l entry m' H)
    (kept : BytesKept m m' H.allocs)
    (mainLoad : ∀ {off bits : Nat}, 0 < bits / 8 → off + bits / 8 ≤ 976 →
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad m (mainBase entry + BitVec.ofNat 64 off) bits) :
    ChatVisitHeap l entry m' H ∧
      memLoad m' (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
  have vocab : memLoad m' (mainBase entry + 368) 64 = memLoad m (mainBase entry + 368) 64 :=
    mainLoad (off := 368) (bits := 64) (by decide) (by decide)
  have slot : memLoad m' (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 :=
    mainLoad (off := 384) (bits := 64) (by decide) (by decide)
  exact ⟨⟨main', visit.sortedValid.afterFrame visit.mainHeap main' vocab slot
    (fun r hr _ i hi => kept r hr i hi)⟩, slot⟩

/-- Across writes confined to chat-local ranges. -/
theorem ChatVisitHeap.afterLocal {l entry m m' H} {W : List Range}
    (p : ChatPersistent l entry m) (visit : ChatVisitHeap l entry m H)
    (sp : m'.currentSpace? = m.currentSpace?) (fs : m'.fileSystem = m.fileSystem)
    (hW : ∀ w ∈ W, ChatLocalWrite entry w)
    (bytesOut : ∀ x : BitVec 64, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x) :
    ChatVisitHeap l entry m' H ∧
      memLoad m' (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
  obtain ⟨main', kept, mainLoad⟩ :=
    mainHeapFrame_of_local visit.mainHeap p.window p.layout sp fs hW bytesOut
  exact visit.ofFrame main' kept mainLoad

/-- Across a pure `KeptBytes` frame confined to chat-local ranges. -/
theorem ChatVisitHeap.afterKept {l entry m m' H} {W : List Range}
    (p : ChatPersistent l entry m) (visit : ChatVisitHeap l entry m H)
    (fr : KeptBytes m m' W) (hW : ∀ w ∈ W, ChatLocalWrite entry w) :
    ChatVisitHeap l entry m' H ∧
      memLoad m' (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
  obtain ⟨b, rfl⟩ := fr.eq
  exact visit.afterLocal (W := W) p rfl rfl hW (fun x hx hap => fr.bytes x hx hap)

/-- Across `stdout` output from chat's stack pointer. -/
theorem ChatVisitHeap.afterStdout {l entry m m' H}
    (p : ChatPersistent l entry m) (visit : ChatVisitHeap l entry m H)
    (sp : m'.currentSpace? = m.currentSpace?) (fs : m'.fileSystem = m.fileSystem)
    (hKept : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m m') :
    ChatVisitHeap l entry m' H ∧
      memLoad m' (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
  obtain ⟨hMain, hSp, hLow, _, hLim⟩ := p.frameNat
  have main' := mainHeapState_afterStdout p visit.mainHeap sp fs hKept
  have kept := (hKept.heapInv p visit.mainHeap.inv sp fs (by omega)).2
  have above := hKept.above p (by omega)
  exact visit.ofFrame main' kept (fun hpos fit =>
    p.mainFrameLoad (fun x lo hi => above x (by omega) (by omega)) hpos fit)

/-- Across `fgets` whose stack frames stay below main's frame and whose
    destination lies in chat's frame. -/
theorem ChatVisitHeap.afterFgets {l entry m m' H} {sp dst : Ptr}
    (p : ChatPersistent l entry m) (visit : ChatVisitHeap l entry m H)
    (hSpace : m'.currentSpace? = m.currentSpace?) (hFs : m'.fileSystem = m.fileSystem)
    (hKept : FgetsBytesKept entry sp dst m m')
    (hSpLo : 0x419000 ≤ sp.toNat) (hSpHi : sp.toNat ≤ (mainBase entry).toNat)
    (hDstLo : (mainBase entry + 968).toNat - 32712 ≤ dst.toNat)
    (hDstHi : dst.toNat + 512 ≤ (mainBase entry).toNat)
    (tokEq : memLoad m' (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad m (Alloc.sp (chatCaller entry) + 8) 64) :
    ChatVisitHeap l entry m' H ∧
      memLoad m' (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
  obtain ⟨hMain, _, hLow, hSb, hLim⟩ := p.frameNat
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, hSpace]
  obtain ⟨inv', kept⟩ :=
    FgetsBytesKept.heapInv p visit.mainHeap.inv hSpace hFs hKept (by omega) ⟨hDstLo, by omega⟩
  have mainLoad : ∀ {off bits : Nat}, 0 < bits / 8 → off + bits / 8 ≤ 976 →
      memLoad m' (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad m (mainBase entry + BitVec.ofNat 64 off) bits := fun hpos fit =>
    p.mainFrameLoad (fun x lo hi => hKept.aboveOutsideDest p hSpLo (by omega) (by omega)
      (.inr (by omega))) hpos fit
  have gsEq : memLoad m' 0x417324 32 = memLoad m 0x417324 32 :=
    hKept.loadStaticOutside p (by omega) (by decide)
      (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)
  have main' : MainHeapState l entry m' H :=
    visit.mainHeap.afterFrame inv' view kept gsEq mainLoad tokEq
  exact visit.ofFrame main' kept mainLoad

/-- Move the reserve at any slot whose word and current process are unchanged. -/
theorem encodeReserveAt.transport {slot pos m m' H}
    (reserve : encodeReserveAt slot pos m H)
    (process : m'.currentProcess? = m.currentProcess?)
    (sorted : memLoad m' slot 64 = memLoad m slot 64) :
    encodeReserveAt slot pos m' H := by
  unfold encodeReserveAt DataRoom at *
  rw [sorted]
  exact fun proc lim selected found => reserve proc lim (process.symm.trans selected) found

/-- The loop's sorted-pointer slot is main's `+384` word. -/
theorem chatHeapActivation_loop_sortedSlot (l : Launch) (entry : KernelState) (H : HeapState)
    (pers : KernelData → Prop) (exit : Tid → Thread KernelData → Public.Replies → Prop)
    (fault : Knows → Tid → Thread KernelData → Public.Replies → Prop) (tokens : BitVec 64) :
    ((chatHeapActivation l entry H pers exit fault).loop tokens).sortedSlot = mainBase entry + 384 := by
  change (chatCaller entry).rsp + 8 + 384 = mainBase entry + 384
  rw [chatCaller_rsp]; rfl

/-- Both persistent stores of one chat activation run the entry's process. -/
theorem ChatPersistent.sameProcess {l entry m m'}
    (p : ChatPersistent l entry m) (p' : ChatPersistent l entry m') :
    m'.currentProcess? = m.currentProcess? :=
  p'.processAtEntry.trans p.processAtEntry.symm

/-! ### Loop facts that do not mention the context's heap facts -/

theorem Loop.Selected.heapFactsIrrel {ca tk e se fs t} {f g : KernelData → HeapState → Prop}
    {s : Compute.Greedy.Site} {pos fresh v m}
    (h : Loop.Selected ⟨ca, tk, e, se, fs, t, f⟩ s pos fresh v m) :
    Loop.Selected ⟨ca, tk, e, se, fs, t, g⟩ s pos fresh v m :=
  ⟨h.position, h.token, h.stack, h.sampler, h.controls, h.df, h.count, h.indexBound, h.forced⟩

theorem Loop.PipeMemoryAt.heapFactsIrrel {l ca tk e se fs t} {f g : KernelData → HeapState → Prop}
    {m H phase epoch user}
    (h : Loop.PipeMemoryAt l ⟨ca, tk, e, se, fs, t, f⟩ m H phase epoch user) :
    Loop.PipeMemoryAt l ⟨ca, tk, e, se, fs, t, g⟩ m H phase epoch user := by
  have st := h.toStorage
  exact ⟨⟨st.room, st.steps, st.saves, st.array, st.transformer, st.tokenizer, st.previousUser,
    st.rendered, st.format, st.allocated, st.heap, st.sys, st.injective, st.quiet, st.userText,
    st.arrayRead, st.capacity, st.tokensValid⟩, h.stdio, h.input, h.userFit, h.task⟩

theorem Loop.WriteLayout.heapFactsIrrel {ca tk e se fs t} {f g : KernelData → HeapState → Prop}
    {H W} (h : Loop.WriteLayout ⟨ca, tk, e, se, fs, t, f⟩ H W) :
    Loop.WriteLayout ⟨ca, tk, e, se, fs, t, g⟩ H W :=
  ⟨h.heap, h.slots, h.userText, h.tokens⟩

end ProvableZdr.Llama2c.ChatLoop
