import ProvableZdr.Llama2c.Calls.Room.Release
import ProvableZdr.Llama2c.Main.LegPlans.Sampler
import ProvableZdr.Llama2c.ChatLoop.Alloc.Site
import ProvableZdr.Llama2c.BuildTokenizer.EncodeAllocate
import ProvableZdr.Llama2c.BuildTokenizer.BuildIndex

namespace ProvableZdr.Llama2c.Calls.Room

open LinuxUser Mallocng Budget Llama2c.BuildTokenizer

theorem checkpointRoom {m m' : KernelData} {H}
    (entry : DataRoom m H (cost beforePieces + pieceTail))
    (process : m'.currentProcess? = m.currentProcess?) : DataRoom m' H (need Musl.Stdio.allocationBytes) := by
  have prior : Prefix H beforePieces H (.checkpointFile :: beforePieces.tail) := .start
  exact prior.admits entry process rfl

theorem tableRoom {m : KernelData} {H I plan} {c : Call}
    (entry : DataRoom m H (cost plan + pieceTail))
    (prior : Prefix H plan I [.table, .scores, .tokenizerFile])
    (process : c.mem.currentProcess? = m.currentProcess?) (base : I.dataBase = H.dataBase) :
    DataRoom (Build.firstMem c) I (need 256000) := by
  have stores := StackWords.save_kept c (Build.savedWords c) c.mem
  apply prior.admits entry _ base
  simpa only [Build.firstMem, Build.countMem, storeProcess] using (writesProcess stores).trans process

theorem scoresRoom {m : KernelData} {H I plan} {c : Call} (w : Regs)
    (entry : DataRoom m H (cost plan + pieceTail))
    (prior : Prefix H plan I [.scores, .tokenizerFile])
    (process : c.mem.currentProcess? = m.currentProcess?) (base : I.dataBase = H.dataBase) :
    DataRoom (Build.Allocation.scores.call c w).mem I (need 128000) := by
  apply prior.admits entry _ base
  simpa only [Build.Allocation.call, Build.Allocation.beforePush, storeProcess] using process

theorem tokenizerFileRoom {m m' : KernelData} {H I plan}
    (entry : DataRoom m H (cost plan + pieceTail))
    (prior : Prefix H plan I [.tokenizerFile])
    (process : m'.currentProcess? = m.currentProcess?) (base : I.dataBase = H.dataBase) :
    DataRoom m' I (need Musl.Stdio.allocationBytes) := prior.admits entry process base

/-- Rewrite both the precondition and the returned charge with the length read
from this frozen record and the sign-extended size in RDI. -/
theorem pieceRequest {i : Nat} {c : Call} {w : Regs} (valid : i < 32000)
    (length : Build.recordLen c.args c.mem = BitVec.ofNat 32 (Build.bytesAt i))
    (args : Build.Allocation.piece.args c w) : (word w 7).toNat = pieceBytes i := by
  obtain ⟨_, small, same, _⟩ := Build.recordBytes valid
  rw [args.1, length, (Build.pieceSizeWord valid).2, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), pieceBytes, same]

theorem samplerRoom {origin m : KernelData} {H I plan rest tail v c}
    (entry : DataRoom origin H (cost plan + tail)) (prior : Prefix H plan I (.sampler :: rest))
    (process : m.currentProcess? = origin.currentProcess?) (base : I.dataBase = H.dataBase)
    (args : Main.LegPlans.SamplerArgs v m c) : DataRoom c.mem I (need (word c.args 7).toNat) := by
  have cur : c.mem.currentProcess? = m.currentProcess? := by
    simp only [args.store, Main.LegPlans.samplerMem, storeProcess]
  rw [args.bytes]
  exact prior.admits entry (cur.trans process) base

theorem promptRoom {origin : KernelData} {H I plan rest tail} {c : Call}
    (entry : DataRoom origin H (cost plan + tail)) (prior : Prefix H plan I (.prompt :: rest))
    (process : c.mem.currentProcess? = origin.currentProcess?) (base : I.dataBase = H.dataBase) :
    DataRoom (ChatLoop.Alloc.stored c) I (need (word (ChatLoop.Alloc.args c) 7).toNat) :=
  prior.admits entry ((writesProcess (ChatLoop.Alloc.frame c)).trans process) base

def encodeSite : Encode.Allocation → Site | .index => .index | .scratch => .scratch

theorem encodeRoom {origin : KernelData} {a : Encode.Allocation} {H I plan rest tail c w}
    (entry : DataRoom origin H (cost plan + tail)) (prior : Prefix H plan I (encodeSite a :: rest))
    (process : c.mem.currentProcess? = origin.currentProcess?) (base : I.dataBase = H.dataBase)
    (args : Encode.AllocArgs a c w) : DataRoom (a.child c w).mem I (need (word w 7).toNat) := by
  have cur : (a.child c w).mem.currentProcess? = c.mem.currentProcess? := by
    simpa only [Encode.Allocation.child, storeProcess] using writesProcess (a.frame c)
  have room := prior.admits entry (cur.trans process) base
  rw [args.bytes]
  cases a <;> exact room

end ProvableZdr.Llama2c.Calls.Room
