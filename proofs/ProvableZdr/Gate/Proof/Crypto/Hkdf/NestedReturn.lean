import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyRestores
import ProvableZdr.Gate.CryptoBridge.Walk.StackReturn
import ProvableZdr.Gate.CryptoBridge.Walk.BlockSites

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Pop a checked internal RET from the wrapper's allocated stack. Its raw
invocation identifies the actual continuation after every peer schedule. -/
theorem nestedReturn {w h e ret state initial f g n m tick depth pc target final live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live pc (depth+8))
    (fit : depth+8 ≤ w.stackBudget)
    (row : ∃ row, (keyBodyTable w key).lookup pc.toNat = some row ∧ row.bytes = [0xc3])
    (low : ∀ {r p k}, KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k → (stackTop r).toNat < 2^32)
    (path : Advances (returnBoundary initial) (tick+1) initial final)
    (ip : final.RIP = target) (sp : stackPtr final = stackPtr initial - BitVec.ofNat 64 depth) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) live target depth := by
  constructor
  · apply PairedPrefix.extend src base.paired (by omega)
    intro j r p k here lo hi _ i
    obtain rfl : j = tick := by omega
    obtain ⟨pos,rsp⟩ := base.position here
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨full,small,text,_⟩ := here.images key v dep ep call fp src
      (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
    obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨x,h,_⟩ := (deploymentAtCall dep ep call).user; exact ⟨x,h⟩)
    obtain ⟨read,watch⟩ := keyStackWord key v dep ep call valid fp src here rsp fit
    have sameSP : stackPtr k = stackPtr r := congrArg (fun regs => regs[gprIndex 4]) cur.fullCPU.regs.symm
    have sameWord : stackTop r = stackTop k := by
      change memLoad r.external (stackPtr r) 64 = memLoad k.external (stackPtr k) 64
      rw [sameSP]
      exact cur.fullCPU.bytes.load _ 64 watch
    obtain ⟨row,found,bytes⟩ := row
    have pcK : k.RIP = pc := cur.fullCPU.rip.symm.trans pos
    obtain ⟨t,q,u,owned,ready,_⟩ := StackReturn.reached key cur (pcK ▸ found) bytes full small text ref sel
      (base.paired.2 here) (sameSP ▸ watch) (sameSP ▸ read.low) (sameWord ▸ low here) i
    exact ⟨t,q,u,owned,ready⟩
  · intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    exact ⟨ip,sp⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
