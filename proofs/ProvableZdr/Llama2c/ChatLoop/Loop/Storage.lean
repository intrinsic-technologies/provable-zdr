import ProvableZdr.Llama2c.ChatLoop.Loop.State
import ProvableZdr.Llama2c.Calls.HeapStatics

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng
set_option maxRecDepth 12000

/-- Words retained across forward, sampling and decode. The scratch words
    beginning at offsets 64 and 96 are reused by the inlined decode. -/
def liveSlot (off bits : Nat) : Prop :=
  (off,bits) ∈ [(16,64),(24,64),(32,64),(44,32),(48,64),(56,64),(92,32)] ∨
    bits = 64 ∧ Output.Epilogue.watched off

private theorem slotBound {off bits} (h : liveSlot off bits) :
    off + bits/8 ≤ 2384 ∧ 0 < bits/8 := by
  rcases h with slots | ⟨rfl, hw⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at slots
    omega
  · rcases hw with rfl | rfl | ⟨i,rfl⟩ <;> omega

/-- Numerical separation needed to reconstruct the caller after a pure write
    footprint. Heap writes may be inside live model buffers. -/
structure WriteLayout (c : Context) (H : HeapState) (W : List Range) : Prop where
  heap : ∀ w ∈ W, w.1.toNat+w.2 ≤ Memory.userLimit ∧
    ((0x419000 ≤ w.1.toNat ∧ ∀ r ∈ H.regions, NumDisjoint r.range w) ∨ ∃ a ∈ H.allocs, Within w a)
  slots : ∀ off bits, liveSlot off bits → ∀ w ∈ W, NumDisjoint (Alloc.sp c.caller + BitVec.ofNat 64 off, bits/8) w
  userText : ∀ w ∈ W, NumDisjoint (Alloc.sp c.caller + 656, c.session.userLine.length+1) w
  tokens : ∀ w ∈ W, NumDisjoint (c.tokens, 4608) w

/-- Frame arbitrary visit-local input and timer facts across the model or
    scanner's actual writes. The source string may come from a failed read. -/
theorem Storage.afterWritesAt {c m k H W} {timerState : KernelData → Prop} {userLine : List UInt8}
    (old : Storage c m H timerState userLine) (fr : KeptBytes m k W)
    (heapWrites : ∀ w ∈ W, w.1.toNat+w.2 ≤ Memory.userLimit ∧
      ((0x419000 ≤ w.1.toNat ∧ ∀ r ∈ H.regions, NumDisjoint r.range w) ∨ ∃ a ∈ H.allocs, Within w a))
    (slots : ∀ off bits, liveSlot off bits → ∀ w ∈ W, NumDisjoint (Alloc.sp c.caller + BitVec.ofNat 64 off, bits/8) w)
    (text : ∀ w ∈ W, NumDisjoint (Alloc.sp c.caller + 656, userLine.length+1) w)
    (tokens : ∀ w ∈ W, NumDisjoint (c.tokens,4608) w) (timers : timerState k) :
    Storage c k H timerState userLine ∧ memLoad k (Alloc.sp c.caller+92) 32 = memLoad m (Alloc.sp c.caller+92) 32 := by
  have same (off bits : Nat) (h : liveSlot off bits) :
      memLoad k (Alloc.sp c.caller+BitVec.ofNat 64 off) bits = memLoad m (Alloc.sp c.caller+BitVec.ofNat 64 off) bits := by
    obtain ⟨bound, nz⟩ := slotBound h
    have addr : Alloc.sp c.caller-8+BitVec.ofNat 64 (8+off)=Alloc.sp c.caller+BitVec.ofNat 64 off := by
      rw [BitVec.ofNat_add]; bv_omega
    have rd := addr ▸ old.room.readAt (8+off) (bits/8) (by omega) nz
    exact fr.load rd.1 (fun w hw => old.injective.apart rd.1 (heapWrites w hw).1 (slots off bits h w hw))
  have count : memLoad k (Alloc.sp c.caller+92) 32 = memLoad m (Alloc.sp c.caller+92) 32 :=
    same 92 32 (Or.inl (by decide))
  have user := Trinkle.unchangedString old.userText fr
    (fun w hw => old.injective.apart old.userText.2.1.1 (heapWrites w hw).1 (text w hw))
  have bank : Output.Epilogue.Saved c.caller k := by
    have retAddr : Alloc.sp c.caller+2376=c.caller.rsp := by unfold Alloc.sp Alloc.bottom; bv_omega
    exact ⟨fun i => (same _ 64 (.inr ⟨rfl,.inr (.inr ⟨i,rfl⟩)⟩)).trans (old.saves.bank i),
      retAddr ▸ (same 2376 64 (.inr ⟨rfl,.inr (.inl rfl)⟩)).trans (retAddr ▸ old.saves.ret)⟩
  have ids : Assistant.Tokens k c.tokens (memLoad m (Alloc.sp c.caller+92) 32).toNat := by
    refine ⟨old.tokensValid.length, fun i hi => fr.readable (old.tokensValid.read i hi), ?_⟩
    intro i hi
    have small := old.capacity
    have addr : (Assistant.cell c.tokens i).toNat = c.tokens.toNat+4*i :=
      toNat_add_ofNat old.arrayRead.1 (by omega)
    have within_ : Within (Assistant.cell c.tokens i,4) (c.tokens,4608) := by
      change c.tokens.toNat ≤ _ ∧ _+4 ≤ c.tokens.toNat+4608
      rw [addr]; omega
    have rd := old.tokensValid.read i hi
    rw [fr.load rd.1 (fun w hw => old.injective.apart rd.1 (heapWrites w hw).1
      (Mallocng.NumDisjoint.within within_ (show Within w w from ⟨Nat.le_refl _,Nat.le_refl _⟩) (tokens w hw)))]
    exact old.tokensValid.vocab i hi
  obtain ⟨heap, sys⟩ := Calls.HeapStatics.preserve old.heap old.sys old.injective fr heapWrites
  obtain ⟨_, backing⟩ := fr.eq
  refine ⟨?_, count⟩
  exact {
    room := old.room.ofSpace fr.space
    steps := (same 44 32 (.inl (by decide))).trans old.steps
    saves := bank
    array := (same 8 64 (.inr ⟨rfl,.inl rfl⟩)).trans old.array
    transformer := (same 24 64 (.inl (by decide))).trans old.transformer
    tokenizer := (same 32 64 (.inl (by decide))).trans old.tokenizer
    previousUser := (same 16 64 (.inl (by decide))).trans old.previousUser
    rendered := (same 48 64 (.inl (by decide))).trans old.rendered
    format := (same 56 64 (.inl (by decide))).trans old.format
    allocated := old.allocated
    heap := heap
    sys := sys
    injective := old.injective.of_space fr.space
    quiet := timers
    userText := user
    arrayRead := fr.readable old.arrayRead
    capacity := by rw [count]; exact old.capacity
    tokensValid := by rw [count]; exact ids }

/-- Restore the memory part of the induction state from the actual forward
    or scanner frame. The token count and every still-live token keep their
    values, even though other model buffers have been overwritten. -/
theorem Storage.afterWrites {c m k H W} (old : Storage c m H) (fr : KeptBytes m k W) (g : WriteLayout c H W) :
    storedCount c H (memLoad m (Alloc.sp c.caller+92) 32) k := by
  apply old.afterWritesAt fr g.heap g.slots g.userText g.tokens
  obtain ⟨_,eq⟩ := fr.eq
  rw [eq]; exact old.quiet

end ProvableZdr.Llama2c.ChatLoop.Loop
