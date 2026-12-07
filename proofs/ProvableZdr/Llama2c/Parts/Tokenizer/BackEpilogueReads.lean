import ProvableZdr.Llama2c.BuildTokenizer.Machine.BackFacts

namespace ProvableZdr.Llama2c.Parts.Tokenizer

open LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler Musl.Stdio

open X86 X86Proofs LinuxUser LinuxUserProofs Llama2c.BuildTokenizer
open Llama2c.BuildTokenizer.Machine.BackFacts

/-- Recover the link and six saved registers after fclose. -/
theorem backEpilogueReads {l entry H₀ ds J fp}
    (cut : CutState l .tokenizer entry H₀)
    (head : LoopHead (FileState l) (TokFrame l entry H₀) l entry ds 32000 J fp)
    (extra : LoopExtra l entry H₀ ds J (atPrefix l ds) fp 32000)
    (consumed : Fflush.consumed (atPrefix l ds).external fp)
    (closed : heapCallsClosed l ds) :
    Reads l entry ds J := by
  intro p k w y finish z K out land post
  let s := atPrefix l ds
  let S := reg (atPrefix l entry) .rsp
  let root := S + 8 + 968
  let bank := root - 1056
  have win : Llama2c.Calls.Window s.external root 32712 56 := head.frame.heap.window
  have bankRead : Readable s.external bank 1112 := win.readAt (by decide) (by decide)
  have bankNat : bank.toNat = root.toNat - 1056 := win.at_ (by decide)
  have low := win.low
  have bankHi : bank.toNat + 1112 ≤ Memory.userLimit := bankRead.1
  have floor : 0x419000 ≤ root.toNat - 32712 := head.frame.layout.stackBase
  have slot : Build.slot (regs l ds) = bank := by
    have sp : word (regs l ds) 4 = reg s .rsp := argsOf_get64 _ 4 (by decide)
    have depth : reg s .rsp = S - 72 := head.frame.rsp
    unfold Build.slot
    rw [sp, depth]
    dsimp only [bank, root]; bv_omega
  have wsp : word w 4 = bank := land.args.stack.trans slot
  have rsp : word out.values 4 = bank + 8 := by
    exact post.returns.2.1.trans (congrArg (· + 8) wsp)
  have inKeep : (bank,1112) ∈ post.freeCall.keep := by
    rw [post.freeKeep]
    change (bank,1112) ∈ Llama2c.ReadCheckpoint.closeKeep (word w 4) 1112
    simp [Llama2c.ReadCheckpoint.closeKeep, wsp]
  have newRead : Readable z.machine.external bank 1112 :=
    readableTimers (post.freePost.keepAfter _ inKeep).2 post.timesAfterFree
  -- All seven reads lie above the return address pushed by the fclose CALL.
  have load (i : Nat) (afterSlot : 8 ≤ i) (fits : i + 8 ≤ 1112) :
      memLoad z.machine.external (bank + BitVec.ofNat 64 i) 64 =
      memLoad s.external (bank + BitVec.ofNat 64 i) 64 := by
    let a := bank + BitVec.ofNat 64 i
    have addr : a.toNat = bank.toNat + i := toNat_add_ofNat bankHi (by omega)
    have bound : a.toNat + 8 ≤ Memory.userLimit := by omega
    have pre : memLoad post.freeCall.call.mem a 64 = memLoad y.machine.external a 64 := by
      apply memLoad_congr
      intro j hj
      let x := a + BitVec.ofNat 64 j
      have xNat : x.toNat = a.toNat + j := toNat_add_ofNat bound hj
      apply post.preFreeBytes x (by omega)
      · intro r hr
        have mem := (List.mem_append.mp hr).elim id id
        have dis := head.frame.heap.stackOff.regions r mem
        change r.base.toNat + r.len ≤ (root - 32712).toNat ∨
          (root - 32712).toNat + 32768 ≤ r.base.toNat at dis
        have b : (root - 32712).toNat = root.toNat - 32712 := win.base
        omega
      · change OutsideAll [(word w 4 - 56, 56), (ListAdd.head, 8)] x.toNat
        rw [wsp]
        have small : (bank - 56).toNat = bank.toNat - 56 := rsp_sub_toNat (k := 56) (by omega)
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · change ¬ ((bank - 56).toNat ≤ x.toNat ∧ x.toNat < (bank - 56).toNat + 56)
          omega
        · change ¬ (0x4177c0 ≤ x.toNat ∧ x.toNat < 0x4177c0 + 8)
          omega
    have push : memLoad y.machine.external a 64 = memLoad k a 64 := by
      rw [land.store]
      unfold Build.pushed
      rw [slot]
      apply memLoad_memStore_apart_kernel k _ bound
      apply (win.of_space (timersSpaceEq land.timers)).injective.apart bound (by omega)
      exact Or.inr (by change bank.toNat + 8 ≤ a.toNat; omega)
    exact (timersMemLoadEq post.timesAfterFree a 64).trans
      ((FileHeap.fieldKept (off := i) (bits := 64) post.freePost.keep inKeep fits).trans
        (pre.trans (push.trans (timersMemLoadEq land.timers a 64))))
  have epi (i : Nat) : word out.values 4 + BitVec.ofNat 64 i =
      bank + BitVec.ofNat 64 (8 + i) := by rw [rsp, BitVec.ofNat_add]; bv_omega
  have wordAt (i : Nat) (value : BitVec 64) (fit : i ≤ 72)
      (old : Composition.Word s (bank + BitVec.ofNat 64 (8+i)) 8 value.toNat) :
      memLoad z.machine.external (word out.values 4 + BitVec.ofNat 64 i) 64 = value := by
    rw [epi, load (8+i) (by omega) (by omega)]
    simpa only [Nat.reduceMul, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      loadOfWord (old.readable (by decide)) (by decide) (old.bound (by decide)) old value.isLt
  constructor
  · intro i hi
    have small : ∀ j ∈ ([24,32,40,48,56,64,72] : List Nat), j ≤ 72 := by decide
    have fit := small i hi
    rw [epi]
    have addr := toNat_add_ofNat bankHi (i := 8+i) (by omega)
    exact newRead.sub (by rw [addr]; omega) (by rw [addr]; omega)
  · change word out.values 4 = S - 72
    rw [rsp]; dsimp only [bank, root]; bv_omega
  · apply wordAt 72 _ (by decide)
    rw [show bank + BitVec.ofNat 64 (8+72) = S by dsimp only [bank, root]; bv_omega]
    exact head.frame.ret
  · apply wordAt 24 _ (by decide)
    rw [show bank + BitVec.ofNat 64 (8+24) = S - 48 by dsimp only [bank, root]; bv_omega]
    exact head.frame.saved (.rbx, 48) (by decide)
  · apply wordAt 32 _ (by decide)
    rw [show bank + BitVec.ofNat 64 (8+32) = S - 40 by dsimp only [bank, root]; bv_omega]
    exact head.frame.saved (.rbp, 40) (by decide)
  · apply wordAt 40 _ (by decide)
    rw [show bank + BitVec.ofNat 64 (8+40) = S - 32 by dsimp only [bank, root]; bv_omega]
    exact head.frame.saved (.r12, 32) (by decide)
  · apply wordAt 48 _ (by decide)
    rw [show bank + BitVec.ofNat 64 (8+48) = S - 24 by dsimp only [bank, root]; bv_omega]
    exact head.frame.saved (.r13, 24) (by decide)
  · apply wordAt 56 _ (by decide)
    rw [show bank + BitVec.ofNat 64 (8+56) = S - 16 by dsimp only [bank, root]; bv_omega]
    exact head.frame.saved (.r14, 16) (by decide)
  · apply wordAt 64 _ (by decide)
    rw [show bank + BitVec.ofNat 64 (8+64) = S - 8 by dsimp only [bank, root]; bv_omega]
    exact head.frame.saved (.r15, 8) (by decide)

end ProvableZdr.Llama2c.Parts.Tokenizer
