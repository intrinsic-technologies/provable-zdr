import ProvableZdr.Llama2c.BuildTokenizer.Machine.FrontKeep
import ProvableZdr.Llama2c.BuildTokenizer.Machine.PieceRules
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableExpiry
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainTables

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio
open Build Composition Concrete

/-- The actual vocabulary request, with the pathname and caller bank added
    to main's retained ranges and its entry store adjusted for expiries. -/
theorem vocabMallocReady {l caller v m c H keep w k}
    (native : MainHeap caller v m (heapEnv l) H 0x418078 keep 32712 56)
    (passed : Entered v m c) (layout : ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 caller.rsp 32712 56)
    (read : Readable m (word c.args 6) 8) (high : caller.rsp.toNat ≤ (word c.args 6).toNat)
    (apart : ∀ r ∈ (ctxAddr,ctxSize) :: H.regions.map Region.range, NumDisjoint (word c.args 6,8) r)
    (args : TableArgs c w) (account : FrontAccount l H 0) (limit : TokDataLimit m)
    (times : TimersExpired (firstMem c) k) :
    let call : HeapCall := ⟨⟨w,k⟩,heapEnv l,H,0x418078,tableKeep caller.rsp (word c.args 6) keep⟩
    (mallocSpec replyRule).pre call w k ∧ call.call.ret = 0x40420f := by
  let extended := tableKeepReady native layout read high apart
  obtain ⟨_,changed,_⟩ := mainFirstFrame extended passed
  have allowed := account.room (by decide) (limit.kept changed) (need:=Budget.need 256000) (by decide)
  have first_ := mainTableMalloc extended passed args allowed
  let site : HeapCall := ⟨Allocation.table.call c w,heapEnv l,H,0x418078,tableKeep caller.rsp (word c.args 6) keep⟩
  have ready : (mallocSpec replyRule).pre site w (firstMem c) := first_
  refine ⟨tablePreAfterTimers ready times,?_⟩
  have room := mainEntryRoom native passed
  have wr : Writable Img.code (countMem c) (c.rsp-80) 8 := by
    unfold countMem
    rw [writable_memStore_iff]
    exact (StackWords.save_kept c (savedWords c) c.mem).writable (room.1.write 10 (by decide))
  change memLoad k (word w 4) 64 = 0x40420f
  rw [Musl.memLoad_of_memory times.memory.1 times.memory.2.1,args.sp]
  exact memLoad_memStore_kernel Img.code (countMem c) _ (by decide) (by decide) _ wr

/-- The score wrapper receives 128000 bytes after the vocabulary result has
    been written at RBP, including when that result was NULL. -/
theorem scoresMallocReady {l caller v m c H J keep u before w k}
    (native : MainHeap caller v m (heapEnv l) H 0x418078 keep 32712 56)
    (here : Calls.HeapHere (heapEnv l) J 0x418078 keep before caller.rsp 32712 56)
    (regs : AtScores caller c u 0x418078) (args : Allocation.scores.args ⟨u,before⟩ w)
    (account : FrontAccount l J 1) (limit : TokDataLimit before)
    (times : TimersExpired (Allocation.scores.call ⟨u,before⟩ w).mem k) :
    let call : HeapCall := ⟨⟨w,k⟩,heapEnv l,J,0x418078,keep⟩
    word w 7 = 128000 ∧ (mallocSpec replyRule).pre call w k ∧ call.call.ret = 0x40421b := by
  obtain ⟨_,changed,_⟩ := mainScoresFrame (m:=before) (w:=w) regs (by decide : 2080 ≤ 32712)
  have allowed := account.room (by decide) (limit.kept changed) (need:=Budget.need 128000) (by decide)
  obtain ⟨size,issued⟩ := mainScoresMalloc native here regs args allowed
  let nominal : HeapCall := ⟨Allocation.scores.call ⟨u,before⟩ w,heapEnv l,J,0x418078,keep⟩
  have ready : (mallocSpec replyRule).pre nominal w nominal.call.mem := issued
  refine ⟨size,tablePreAfterTimers ready times,?_⟩
  change memLoad k (word w 4) 64 = 0x40421b
  rw [Musl.memLoad_of_memory times.memory.1 times.memory.2.1,args.2.1]
  have room := mainScoresRoom here regs (by decide : 2080 ≤ 32712)
  exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ (by
    change Writable Img.code (memStore before (word u 5) (word u 0)) (slot u) 8
    rw [writable_memStore_iff]; exact room.2)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
