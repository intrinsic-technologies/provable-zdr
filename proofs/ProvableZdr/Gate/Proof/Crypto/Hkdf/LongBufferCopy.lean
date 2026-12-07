import Hkdf.Proofs.Key.Hash.Copy
import ProvableZdr.Gate.Proof.Crypto.Hkdf.MemcpyPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.Instructions Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem copySetup : RegisterEffect.Sequence HkdfBody.table 3 0x20016432 GuardOp.live 0x2001643f GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x20016437) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2001643c) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- The key normalizer copies its 104-byte stream to the padding workspace in
thirteen physical MOVSQ steps, following three register instructions. -/
theorem bufferCopyPrefix {h e ret state initial f g n m tick s args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (stride : UnitStringStride bodyBindings) (outside : ¬ InProgram (returnBoundary initial).rip)
    (ready : ReadyToStep s) (loaded : ProgramLoaded s) (pre : Key.Hash.Copy.Pre s)
    (path : Advances (returnBoundary initial) tick initial s) (sp : stackPtr s = stackPtr initial-904)
    (base : RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick 0x20016432 GuardOp.live) :
    RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+16) 0x20016442 GuardOp.live := by
  obtain ⟨u,_,first,rd,code,hp,count,di,si,_⟩ := Key.Hash.Copy.run_observed stride outside ready loaded pre
  have cnt : (rcx.read u).toNat = 13 := by rw [count]; rfl
  have loop : P256Body.CopySite.words.loop u 13 := by
    refine ⟨rd.midRep,hp.df,hp.rip ▸ code.bytesAt,hp.rip ▸ code.low (by decide) (by decide),count,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [cnt] using hp.srcLow
    · simpa only [cnt] using hp.dstLow
    · simpa only [cnt] using hp.srcMem
    · simpa only [cnt] using hp.dstMem
    · simpa only [cnt] using hp.disjoint
    · simpa only [cnt] using hp.dstTables
    · simpa only [cnt,hp.rip] using hp.dstCode
  have mid := copySetup.run (w := .extract) (by decide) v dep ep call machine valid fp src base
  have reg : CopyRepeat.CopyRepeatRow HkdfBody.table .words 0x2001643f := ⟨_,rfl,rfl,rfl,rfl⟩
  have stack := stackOfValid .extract valid
  have srcAddr : rsi.read u = stackPtr initial-672 := by
    rw [si,show rspOf s = stackPtr initial-904 from sp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  have dstAddr : rdi.read u = stackPtr initial-840 := by
    rw [di,show rspOf s = stackPtr initial-904 from sp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  apply CopyRepeat.copyPhasePrefix (w := .extract) (by decide) v dep ep call machine valid fp src .words reg
    mid (path.trans first) hp.rip count (fun _ => loop)
    (boundary_ne_program outside (inProgram_of_textOffset 0x1643f (by decide)))
    (boundary_ne_program outside (inProgram_of_textOffset 0x16442 (by decide)))
  · intro j hj
    change j < 104 at hj
    apply ScalarStore.watchFootprint fp src (keyResidentAtCall .extract v dep ep call fp)
    · have low := hp.srcLow
      rw [cnt] at low
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [srcAddr]
      exact stackBytesInside .extract v call stack (offset := 672) (bytes := 104) (by decide) (by decide) ⟨j,hj,rfl⟩
  · intro j hj
    rw [dstAddr]
    exact stackBytesInsideEntry (im := .hkdf) .extract v stack (offset := 840) (bytes := 104) (by decide) (by decide) ⟨j,hj,rfl⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
