import ProvableZdr.Llama2c.Parts.ChatLoop.GuideGateway.Slots
import ProvableZdr.Llama2c.Launch.Foreign.Segments

namespace ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.ChatLoop Musl.Stdio Mallocng Parts.Chat Parts.Chat.NativePrompt

theorem markReserve {l ds J visits p x pos} (mark : Mark l ds J visits p x) (bounded : visits ≤ 512) :
    encodeReserve (atPrefix l ds) pos x.machine.external J := by
  obtain ⟨heap,mid,built,setup,pieces,calls⟩ := mark.paid.selected
  have pages : J.dataPages ≤ 1246890 := by
    cases visits with
    | zero => exact pagesAtChatAllocation (spent := [256000,4608]) setup pieces calls ⟨[512000],rfl⟩ (by decide)
    | succ v => exact pagesAtChatAllocation (spent := [256000,4608,512000]) setup pieces calls ⟨[],rfl⟩ (by simpa using bounded)
  have base : J.dataBase ≤ 3 := by rw [heap.base]; exact Launch.Foreign.dataPagesAtLaunch l.ok.loaded
  intro proc lim current found
  have soft := mark.phys.kernel.dataLimit.soft current found
  change 5368709120 ≤ lim.soft.toNat at soft
  change J.dataBase + J.dataPages + ((if _ then 128 else 0) + (512-pos)*24) ≤ lim.soft.toNat / 4096
  split <;> omega

theorem reverseKept {entry sp dst a b} (keep : FgetsBytesKept entry sp dst a b) :
    FgetsBytesKept entry sp dst b a :=
  fun x hx hs hd hi hb he => (keep x hx hs hd hi hb he).symm

/-- Use the selected heap at the return and apply the byte footprint in reverse
    to recover exactly the allocation ranges shared with the gateway. -/
theorem visitReturned {l entry a b J sp dst}
    (p : ChatPersistent l entry b) (old : ChatVisitHeap l entry a J)
    (inv : HeapInv (heapEnv l) b J)
    (space : b.currentSpace? = a.currentSpace?) (fs : b.fileSystem = a.fileSystem)
    (kept : FgetsBytesKept entry sp dst b a)
    (spLo : 0x419000 ≤ sp.toNat) (spHi : sp.toNat ≤ (mainBase entry).toNat)
    (dLo : (mainBase entry + 968).toNat - 32712 ≤ dst.toNat)
    (dHi : dst.toNat + 512 ≤ (mainBase entry).toNat)
    (tok : memLoad b (Alloc.sp (chatCaller entry) + 8) 64 =
      memLoad a (Alloc.sp (chatCaller entry) + 8) 64) : ChatVisitHeap l entry b J := by
  obtain ⟨hMain, _, hLow, hSb, hLim⟩ := p.frameNat
  have view : Memory.space b = Memory.space a := by simp [Memory.space,space]
  have bytes := (kept.heapInv p inv space.symm fs.symm (by omega) ⟨dLo,by omega⟩).2
  have same : BytesKept a b J.allocs := fun r hr i hi => (bytes r hr i hi).symm
  have main {off bits : Nat} (nz : 0 < bits/8) (fit : off + bits/8 ≤ 976) :
      memLoad b (mainBase entry + BitVec.ofNat 64 off) bits =
        memLoad a (mainBase entry + BitVec.ofNat 64 off) bits :=
    (p.mainFrameLoad (fun x lo hi => kept.aboveOutsideDest p spLo (by omega) (by omega)
      (.inr (by omega))) nz fit).symm
  have gs : memLoad b 0x417324 32 = memLoad a 0x417324 32 :=
    (kept.loadStaticOutside p (by omega) (by decide)
      (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).symm
  exact (old.ofFrame (old.mainHeap.afterFrame inv view same gs main tok) same main).1

end ProvableZdr.Llama2c.Parts.ChatLoop.TrimLine
