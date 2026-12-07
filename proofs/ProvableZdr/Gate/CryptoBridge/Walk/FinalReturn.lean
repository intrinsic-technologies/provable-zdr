import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn
import ProvableZdr.Gate.CryptoBridge.Walk.ReturnPrefix

namespace ProvableZdr.Gate.CryptoBridge.StackReturn
open Proof Proof.Crypto Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Pair the final RET in the entry stack slot. Its evaluated writes, tables
and byte frame apply to the returning instruction itself. -/
theorem pairedFinalReturn {w h e ret state initial f g n m tick pc live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live pc 0)
    (row : ∃ row, (keyBodyTable w key).lookup pc.toNat = some row ∧ row.bytes = [0xc3])
    (low : ∀ {r p k}, KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k → (stackTop r).toNat < 2^32) :
    PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) live := by
  apply PairedPrefix.extend src base.paired (by omega)
  intro j r p k here lo hi _ i
  obtain rfl : j = tick := by omega
  obtain ⟨pos,rsp⟩ := base.position here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨full,small,text,_⟩ := here.images key v dep ep call fp src
    (keyLoadedAtEntry valid) (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨ref,sel⟩ := here.selected src (by obtain ⟨x,h,_⟩ := (deploymentAtCall dep ep call).user; exact ⟨x,h⟩)
  obtain ⟨read,watch⟩ := HkdfRows.keyStackWord key v dep ep call valid fp src here rsp (Nat.zero_le _)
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

/-- The last non-returning prefix fixes the minimum fuel of a successful run. -/
theorem uniqueAtLast {initial before final : RamState} {boundary tick}
    (hb : nearReturn64Boundary initial = .ok boundary) (beforeRet : Advances boundary tick initial before)
    (returned : X86Proofs.Returns boundary (tick+1) initial final) : UniqueExecution initial (tick+1) final := by
  obtain ⟨least,b,hb',run,minimal⟩ := returned.unique_of_boundary hb
  have eq : b = boundary := Except.ok.inj (hb'.symm.trans hb)
  subst b
  have upper := (minimal (tick+1) final returned).1
  have last : least = tick+1 := by
    by_cases le : least ≤ tick
    · have early := X86Proofs.Returns.mono run le
      cases Option.some.inj (beforeRet.symm.trans early)
    · omega
  subst least
  exact ⟨boundary,hb,run,minimal⟩

end ProvableZdr.Gate.CryptoBridge.StackReturn
