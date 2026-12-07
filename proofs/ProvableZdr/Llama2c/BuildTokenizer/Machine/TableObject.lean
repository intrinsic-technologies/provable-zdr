import ProvableZdr.Llama2c.BuildTokenizer.BuildMainTables
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TableExpiry

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Build

/-- The prologue stores 32,000 at object+24. The subsequent CALL writes its
    return PC at a distinct stack address; expiries preserve both mappings. -/
theorem vocabEntryCount {caller v m E H tp keep c k}
    (native : MainHeap caller v m E H tp keep 32712 56) (passed : Entered v m c)
    (times : TimersExpired (firstMem c) k) :
    memLoad k (word c.args 7+24) 32=32000 := by
  have regs := passed.1
  have here := native.heap.window.of_space regs.kept.space
  have obj : word c.args 7+24 = caller.rsp-576 := by rw [regs.obj,native.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  have guard : c.rsp-80 = caller.rsp-1056 := by rw [regs.stack,native.stack]; unfold Llama2c.Main.Argv.sp; bv_omega
  have apart : Apart c.mem (word c.args 7+24) 4 (c.rsp-80) 8 := by
    rw [obj,guard]; exact here.apartAt (k:=576) (k':=1056) (by decide) (by decide) (by decide) (by decide) (by decide)
  have saved := StackWords.save_kept c (savedWords c) c.mem
  have frame := saved.trans (KeptBytes.store _ (word c.args 7+24) (32000#32))
  have writable := (mainEntryRoom native passed).2.2
  rw [Musl.memLoad_of_memory times.memory.1 times.memory.2.1]
  calc
    _ = memLoad (countMem c) (word c.args 7+24) 32 :=
      memLoad_memStore_apart_kernel (n:=32) (countMem c) (0x40420f : BitVec 64) writable.1 (Apart.of_space' frame.space apart)
    _ = _ := memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ (saved.writable writable)

/-- The two writes in builder block 1 install the vocab pointer and preserve
    the count. Their target and the score call's pushed return word are disjoint. -/
theorem scoresEntryObject {caller outer v m E H tp keep w k}
    (here : Calls.HeapHere E H tp keep m caller.rsp 32712 56) (regs : AtScores caller outer v tp)
    (old : memLoad m (word v 5+24) 32=32000)
    (times : TimersExpired (Allocation.scores.call ⟨v,m⟩ w).mem k) :
    memLoad k (word v 5) 64=word v 0 ∧ memLoad k (word v 5+24) 32=32000 := by
  have obj := regs.object
  have count : word v 5+24=caller.rsp-576 := by rw [obj]; bv_omega
  have guard : slot v=caller.rsp-1056 := by unfold slot; rw [regs.stack]; bv_omega
  have room := mainScoresRoom here regs (by decide : 2080≤32712)
  have distinct : Apart m (word v 5) 8 (slot v) 8 := by
    rw [obj,guard]; exact here.window.apartAt (k:=600) (k':=1056) (by decide) (by decide) (by decide) (by decide) (by decide)
  have sep : Apart m (word v 5+24) 4 (word v 5) 8 := by
    rw [count,obj]; exact here.window.apartAt (k:=576) (k':=600) (by decide) (by decide) (by decide) (by decide) (by decide)
  have pushedApart : Apart m (word v 5+24) 4 (slot v) 8 := by
    rw [count,guard]; exact here.window.apartAt (k:=576) (k':=1056) (by decide) (by decide) (by decide) (by decide) (by decide)
  have read : Readable m (word v 5+24) 4 := count ▸ here.window.readAt (k:=576) (by decide) (by decide)
  simp only [Musl.memLoad_of_memory times.memory.1 times.memory.2.1]
  change memLoad (memStore (memStore m _ _) (slot v) (0x40421b#64)) _ 64=_ ∧
    memLoad (memStore (memStore m _ _) (slot v) (0x40421b#64)) _ 32=_
  constructor
  · rw [memLoad_memStore_apart_kernel _ _ room.1.1 (Apart.of_space' (space_memStore ..) distinct)]
    exact memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ room.1
  · rw [memLoad_memStore_apart_kernel _ _ read.1 (Apart.of_space' (space_memStore ..) pushedApart),
      memLoad_memStore_apart_kernel _ _ read.1 sep]
    exact old

end ProvableZdr.Llama2c.BuildTokenizer.Machine
