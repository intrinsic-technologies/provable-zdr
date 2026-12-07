import ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals.Memory
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

namespace ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Musl.Stdio Llama2c.BuildTokenizer.Machine Llama2c.Main.BuildTokenizerSampler
open Llama2c.Calls Llama2c.Main.Cleanup

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem returnHeap {l entry H₀ ds J s m K}
    (slot : TokenizerSlot l H₀ (atPrefix l entry))
    (fr : TokFrame l entry H₀ ds J s 72)
    (mem : ReturnMemory l J (reg (atPrefix l entry) .rsp + 8) s.external m)
    (inv : HeapInv (heapEnv l) m K) (sys : HeapSys m) (errno : ErrnoOk (heapEnv l) m 0x418078)
    (inj : AllInjective m) (warm : K.ctx.initDone ≠ 0)
    (stat : ∀ r ∈ FileHeap.staticRanges, (∀ g ∈ K.regions, NumDisjoint (keepRange r) g.range) ∧
      Readable m r.1 (max 1 r.2))
    (pointer : let B := reg (atPrefix l entry) .rsp + 8
               memLoad m (B+8) 64 = memLoad (atPrefix l entry).external (B+8) 64)
    (argv : let q := memLoad m (reg (atPrefix l entry) .rsp + 8 + 8) 64
            (∀ g ∈ K.regions, NumDisjoint (q,5) g.range) ∧ Readable m q 5) :
    let B := reg (atPrefix l entry) .rsp + 8
    HeapHere (heapEnv l) K 0x418078 (samplerKeep m B) m (B+968) 32712 56 := by
  intro B
  let top := B + 968
  have old := fr.heap.window
  have layout := fr.layout
  have full := layout.stackForeign
  have low : FileHeap.Foreign (heapEnv l) (top-32712) 32712 := by
    obtain ⟨r,hr,a,b⟩ := full
    exact ⟨r,hr,a,Nat.le_trans (Nat.add_le_add_left (by decide : 32712 ≤ 32712+56) _) b⟩
  have win : Window m top 32712 56 :=
    ⟨old.low,old.high,mem.access.readable full old.read,mem.access.writable low old.write,inj⟩
  have stack := Llama2c.ReadCheckpoint.foreignOff fr.heap.stackOff inv full
  have tp := Llama2c.ReadCheckpoint.foreignOff fr.heap.tpOff inv
    (show FileHeap.Foreign (heapEnv l) 0x418078 8 from ⟨_,layout.dataSeg,by decide,by decide⟩)
  have err := Llama2c.ReadCheckpoint.foreignOff fr.heap.errnoOff inv
    (show FileHeap.Foreign (heapEnv l) (errnoAddr 0x418078) 4 from ⟨_,layout.dataSeg,by decide,by decide⟩)
  let Held (r : Range) := (∀ g ∈ K.regions, NumDisjoint (keepRange r) g.range) ∧
    Readable m r.1 (max 1 r.2)
  have stackRange (k n : Nat) (hk : k ≤ 32712) (hn : n ≤ k+56) (pos : 0 < n) :
      Held (top - BitVec.ofNat 64 k,n) := by
    have sized : max 1 n = n := by omega
    change (∀ g ∈ K.regions, NumDisjoint (_,max 1 n) g.range) ∧ Readable m _ (max 1 n)
    rw [sized]
    exact ⟨regionGap inv (win.foreignAt full hk hn),win.readAt hk hn⟩
  have genSize : Llama2c.Main.Mode.Test.generate.bytes.length+1 = 9 := by decide +kernel
  have chatSize : Llama2c.Main.Mode.Test.chat.bytes.length+1 = 5 := by decide +kernel
  have lit (t : Llama2c.Main.Mode.Test) : Held (t.literal,t.bytes.length+1) := by
    have f : FileHeap.Foreign (heapEnv l) t.literal (t.bytes.length+1) :=
      ⟨_,layout.rodata,by cases t <;> decide +kernel,by cases t <;> decide +kernel⟩
    have member : (t.literal,t.bytes.length+1) ∈ frameKeep (atPrefix l entry) := by
      cases t <;> simp [frameKeep,genSize,chatSize]
    have rd := fr.heap.keepMapped _ member
    change (∀ g ∈ K.regions, NumDisjoint (_,max 1 (t.bytes.length+1)) g.range) ∧ Readable m _ _
    simp only [Nat.max_eq_right (by omega : 1 ≤ t.bytes.length+1)] at rd ⊢
    exact ⟨regionGap inv f,mem.access.readable f rd⟩
  have held (r) (hr : r ∈ samplerKeep m B) : Held r := by
    simp only [samplerKeep,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with ((rfl | rfl | rfl | rfl) | rfl | rfl) | static
    · rw [show B = top - BitVec.ofNat 64 968 by dsimp [top]; bv_omega]
      exact stackRange 968 976 (by decide) (by decide) (by decide)
    · exact argv
    · simpa only [genSize] using lit .generate
    · simpa only [chatSize] using lit .chat
    · rw [show B-1729 = top - BitVec.ofNat 64 2697 by dsimp [top]; bv_omega]
      exact stackRange 2697 1 (by decide) (by decide) (by decide)
    · rw [show B-1217 = top - BitVec.ofNat 64 2185 by dsimp [top]; bv_omega]
      exact stackRange 2185 1 (by decide) (by decide) (by decide)
    · exact stat _ static
  have eqKeep : samplerKeep m B = samplerKeep (atPrefix l entry).external B := by
    change memLoad m (B+8) 64 = _ at pointer
    simp only [samplerKeep,pointer]
    rfl
  exact ⟨win,inv,sys,errno,fr.heap.tpOut,stack,tp,err,fun cold => (warm cold).elim,
    fun r hr => ⟨(held r hr).1,(slot.heap.keepOff r (eqKeep ▸ hr)).2⟩,fun r hr => (held r hr).2⟩

end ProvableZdr.Llama2c.Parts.Tokenizer.BackLocals
