import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableAdmission
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableCaller
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableObject

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Mallocng Musl.Stdio Build

/-- Admission and the caller resources needed again when that invocation
    returns. All four fields refer to the same timer-shifted physical store. -/
structure TablePrepared (caller outer : Call) (hc : HeapCall) (guard : BitVec 64) : Prop where
  ready : (mallocSpec replyRule).pre hc hc.call.args hc.call.mem
  ret : hc.call.ret = guard
  registers : TableCaller caller outer hc.call.args hc.tp
  heap : Calls.HeapHere hc.E hc.H hc.tp hc.keep hc.call.mem caller.rsp 32712 56

theorem prepareVocab {l caller v m c H keep w k}
    (native : MainHeap caller v m (Concrete.heapEnv l) H 0x418078 keep 32712 56)
    (passed : Entered v m c) (layout : ReadCheckpoint.StdioLayout (Concrete.heapEnv l) 0x418078 caller.rsp 32712 56)
    (read : Readable m (word c.args 6) 8) (high : caller.rsp.toNat ≤ (word c.args 6).toNat)
    (apart : ∀ r ∈ (ctxAddr,ctxSize) :: H.regions.map Region.range, NumDisjoint (word c.args 6,8) r)
    (args : TableArgs c w) (account : FrontAccount l H 0) (limit : TokDataLimit m)
    (times : TimersExpired (firstMem c) k) :
    let hc : HeapCall := ⟨⟨w,k⟩,Concrete.heapEnv l,H,0x418078,tableKeep caller.rsp (word c.args 6) keep⟩
    TablePrepared caller c hc 0x40420f ∧ memLoad k (word c.args 7+24) 32=32000 := by
  obtain ⟨admits,ret⟩ := vocabMallocReady native passed layout read high apart args account limit times
  have ext := tableKeepReady native layout read high apart
  exact ⟨⟨admits,ret,TableCaller.vocab native passed args,tableHeapAfterTimers (mainFirstHeap ext passed) times⟩,
    vocabEntryCount native passed times⟩

theorem prepareScores {l caller outer v initial H J keep u before w k}
    (native : MainHeap caller v initial (Concrete.heapEnv l) H 0x418078 keep 32712 56)
    (here : Calls.HeapHere (Concrete.heapEnv l) J 0x418078 keep before caller.rsp 32712 56)
    (regs : AtScores caller outer u 0x418078) (args : Allocation.scores.args ⟨u,before⟩ w)
    (count : memLoad before (word u 5+24) 32=32000) (account : FrontAccount l J 1)
    (limit : TokDataLimit before) (times : TimersExpired (Allocation.scores.call ⟨u,before⟩ w).mem k) :
    let hc : HeapCall := ⟨⟨w,k⟩,Concrete.heapEnv l,J,0x418078,keep⟩
    TablePrepared caller outer hc 0x40421b ∧ word w 7=128000 ∧
    memLoad k (word u 5) 64=word u 0 ∧ memLoad k (word u 5+24) 32=32000 := by
  obtain ⟨size,admits,ret⟩ := scoresMallocReady native here regs args account limit times
  have afterStore := mainScoresHeap (w:=w) here regs (by decide) (by decide)
  exact ⟨⟨admits,ret,TableCaller.scores regs args,tableHeapAfterTimers afterStore times⟩,
    size,scoresEntryObject here regs count times⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine
