import ProvableZdr.Llama2c.MapWeights.StoreCursor
import ProvableZdr.Llama2c.MapWeights.EmbeddingExpiry
import ProvableZdr.Llama2c.MapWeights.MapperSpan

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img.Fn.memory_map_weights

/-- The pre-push mapper store and the public callee at the first instruction
    of the embedding malloc. Both heaps are indexed by the same prefix. -/
structure EmbeddingEntry {l row} (F : CallerFrame l Img.instrs (RowStop l .weights row))
    (p : Plan) (tok : Grant) (H : HeapState) (frames : Frames) (ds : List Decision)
    (q : List Decision) (x : State Img.image) (v : Regs) (m : KernelData) (w : Regs)
    (t : Thread KernelData) : Prop where
  live : (Ladder.trace Spec.P l.initial q).ending = .exhausted
  physical : atPrefix l q = x.machine
  held : F.holds x
  agrees : Agrees Img.instrs.lifting x
  runs : Running x l.tid t
  alone : OnlyTask x.machine l.tid
  embedding : AtEmbedding p tok H v m
  entered : Thread.enterFn Img.image "malloc" w (Allocation.embedding.pushed v m)
    (Allocation.embedding.frames frames) = some t
  size : (word w 7).toNat = 524288000
  args : Allocation.embedding.Args v w
  callee : Allocation.embedding.CalleeAt v m w
  heap : HeapAt l q H
  receipts : MapperPops l ds q [16]
  closed : heapCallsClosed l q

private theorem embedMalloc {p tok H l row ds s v m q x b} {F : CallerFrame l Img.instrs (RowStop l .weights row)}
    (at_ : AtEmbedding p tok H v m) (r : Ready p) (env : p.env = heapEnv l)
    (base : H.dataBase = (firstHeap l).dataBase)
    (point : MapperPoint F ds [16] H (block 4 (b4 π) v m s) q x) (room : F.expiryBudget ≤ b)
    (next : ∀ {q x v m w t}, EmbeddingEntry F p tok H s ds q x v m w t →
      IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine (b+16) := by
  obtain ⟨w,step,args,callee⟩ := Allocation.mallocEntryAt (at_.callRoom r) s
  have found : Img.image.func "malloc" = some (Img.Fn.malloc.ir Img.place_malloc) := Musl.Stdio.FileHeap.publicLookup false
  obtain ⟨t,entered⟩ : ∃ t, Thread.enterFn Img.image "malloc" w
      (Allocation.embedding.pushed v m) (Allocation.embedding.frames s) = some t := by
    rw [Thread.enterFn_of_func found]; exact ⟨_,rfl⟩
  rw [entered] at step
  have path := StepsN.of_blockStep lookup step
  have hand := point.prepend path (fun path lt => blockPrefixFn lookup path lt) room (by
    intro finish y end_
    obtain ⟨actual,runs,shift⟩ := end_.running
    obtain ⟨m',times,actualEntry,store⟩ := Allocation.enterAfterTimers entered shift
    have installed := at_.afterTimers times
    have pushed := installed.live.stores r (Allocation.pushFrame .embedding v m') (installed.callPieces r)
    have mem : (atPrefix l finish).external = Allocation.embedding.pushed v m' :=
      (congrArg (fun z : KernelState => z.external) end_.state).trans (((running_relation end_.agrees runs).store).symm.trans store)
    have heap : HeapAt l finish H := ⟨mem ▸ env ▸ pushed.heap.inv,base,end_.history⟩
    exact next ⟨end_.exhausted,end_.state,end_.held,end_.agrees,runs,end_.only,installed,actualEntry,
      (congrArg BitVec.toNat args.bytes).trans (Allocation.requestNat (a:=.embedding) at_.bytes),
      args,⟨callee.rbx,callee.rbp,callee.r13,callee.r14,callee.r15⟩,heap,end_.paid,end_.closed⟩)
  exact ⟨hand.game.weaken (Nat.add_le_add_left (by change max 1 (((ir π).counts 4).length-0) ≤ 16; decide) _),hand.sites⟩

/-- Resume the first malloc at main memory_map_weights block 3. The fault
    continuation receives the represented failing store on the actual VM. -/
theorem AtTokens.toEmbeddingOrStore {p v m w o rs H l s row ds q x b}
    (F : CallerFrame l Img.instrs (RowStop l .weights row)) (at_ : AtTokens p v m)
    (r : Ready p) (tid : p.tid = l.tid) (env : p.env = heapEnv l)
    (out : CallOut p [] p.initial (.descriptor .tokens) v m w o rs H)
    (ex : (Ladder.trace Spec.P l.initial q).ending = .exhausted) (state : atPrefix l q = x.machine)
    (held : F.holds x) (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid (block 3 (b3 π) o.values o.store s)) (only : OnlyTask x.machine l.tid)
    (heap : HeapAt l q H) (paid : MapperPops l ds q [16]) (closed : heapCallsClosed l q)
    (room : F.expiryBudget ≤ b)
    (embed : ∀ {q y v m w t}, EmbeddingEntry F p ⟨.descriptor .tokens,word o.values 0,rs⟩ H s ds q y v m w t →
      IndexedToCut l .weightsBack (RowStop l .weights row) q y.machine b)
    (fault : ∀ {q y t}, (Ladder.trace Spec.P l.initial q).ending = .exhausted → atPrefix l q = y.machine →
      F.holds y → Agrees Img.instrs.lifting y → Running y l.tid t → OnlyTask y.machine l.tid →
      StoreCursor l t →
      IndexedToCut l .weightsBack (RowStop l .weights row) q y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine (b+25) := by
  let start : MapperPoint F ds [16] H (block 3 (b3 π) o.values o.store s) q x :=
    ⟨ex,state,held,ag,⟨_,run,.start _⟩,only,paid,closed,heap.history⟩
  have len3 : 9 ≤ max 1 (((ir π).counts 3).length-0) := by decide
  rcases at_.resume r s out with ⟨null,u,path,stuck⟩ | ⟨v4,⟨n,size,path⟩,embedding⟩
  · have hand := start.prepend path (fun part lt => blockPrefixFn lookup part (Nat.lt_of_lt_of_le lt (Nat.le_trans (by decide : 4 ≤ 9) len3))) room (by
      intro finish y end_
      obtain ⟨_,active,k,times,rfl⟩ := end_.running
      have loc := Locality.cursor (running_relation end_.agrees active).boundary stuck.name
      obtain ⟨b',same⟩ := stuck.store
      have initialTask : CallsTaskEntry u.cursor.store l.tid := by rw [same,←tid]; exact out.task.of_tasks rfl rfl
      have fatal : Fatal u.cursor.store l.tid := by rw [same,←tid]; exact out.fatal.backing _
      have cursor := stuck.storeCursor loc initialTask fatal
      exact fault end_.exhausted end_.state end_.held end_.agrees active end_.only
        (cursor.shifted ⟨k,times,rfl⟩))
    exact ⟨hand.game.weaken (by omega),hand.sites⟩
  · have hand := start.prepend path (fun part lt => blockPrefixFn lookup part (Nat.lt_of_lt_of_le lt (Nat.le_trans size len3)))
      (Nat.le_trans room (Nat.le_add_right b 16)) (fun atBlock => embedMalloc embedding r env heap.base atBlock room embed)
    exact ⟨hand.game.weaken (by omega),hand.sites⟩

/-- The original one-state admission is the initial instance of the
    expiry-stable store cursor. -/
theorem AtTokens.toEmbeddingOrFault {p v m w o rs H l s row ds q x b}
    (F : CallerFrame l Img.instrs (RowStop l .weights row)) (at_ : AtTokens p v m)
    (r : Ready p) (tid : p.tid = l.tid) (env : p.env = heapEnv l)
    (out : CallOut p [] p.initial (.descriptor .tokens) v m w o rs H)
    (ex : (Ladder.trace Spec.P l.initial q).ending = .exhausted) (state : atPrefix l q = x.machine)
    (held : F.holds x) (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid (block 3 (b3 π) o.values o.store s)) (only : OnlyTask x.machine l.tid)
    (heap : HeapAt l q H) (paid : MapperPops l ds q [16]) (closed : heapCallsClosed l q)
    (room : F.expiryBudget ≤ b)
    (embed : ∀ {q y v m w t}, EmbeddingEntry F p ⟨.descriptor .tokens,word o.values 0,rs⟩ H s ds q y v m w t →
      IndexedToCut l .weightsBack (RowStop l .weights row) q y.machine b)
    (fault : ∀ {q y t}, (Ladder.trace Spec.P l.initial q).ending = .exhausted → atPrefix l q = y.machine →
      F.holds y → Agrees Img.instrs.lifting y → Running y l.tid t → OnlyTask y.machine l.tid →
      t.fn = "memory_map_weights" → Nonempty (StoreFaultThread Img.instrs.knows Img.image l.tid t) →
      IndexedToCut l .weightsBack (RowStop l .weights row) q y.machine b) :
    IndexedToCut l .weightsBack (RowStop l .weights row) q x.machine (b+25) := by
  apply at_.toEmbeddingOrStore F r tid env out ex state held ag run only heap paid closed room embed
  intro q y t live physical held agree runs alone cursor
  exact fault live physical held agree runs alone cursor.name (cursor.cert (.start _))

end ProvableZdr.Llama2c.MapWeights
