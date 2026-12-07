import Hkdf.Proofs.Common.StreamPadding.Execution.Prepare
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FinalizerPaddingRows
import ProvableZdr.Gate.Proof.Crypto.Hkdf.FillPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer.Padding
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.StreamPadding Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Pair the marker, zero-fill call and branch which selects the final SHA block count. -/
theorem preparePrefix {h e ret state initial f g n m tick start out msg fuel args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (machine : MachineReady initial) (valid : extractOp.valid initial args) (fp : Footprint v .hkdf)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (stages : Execution.PreparePath (_root_.Crypto.BlockRow.restrict loadSites HkdfBody.table.guardedRamWrites?)
      (_root_.Crypto.BlockRow.restrict markSites HkdfBody.table.guardedRamWrites?) .hmac (returnBoundary initial) start out msg fuel)
    (path : Advances (returnBoundary initial) tick initial start) (stack : stackPtr start = stackPtr initial-936)
    (base : PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick GuardOp.live) :
    PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+fuel) GuardOp.live := by
  obtain ⟨l,a,c,t,load,loadTrace,spL,mark,markTrace,pcA,spA,write,one,pre,spC,dst,zero,len,back,fill,_,_,rfl⟩ := stages
  have stackOK := stackOfValid .extract valid
  have inBuffer {off bytes : Nat} (fits : off+bytes ≤ 176) (addr : BitVec 64)
      (hit : (Component.mem (stackPtr start+BitVec.ofNat 64 off) bytes).Covers addr) : frame e addr.toNat := by
    obtain ⟨i,hi,rfl⟩ := hit
    apply stackBytesInsideEntry (im := .hkdf) .extract v stackOK (offset := 936) (bytes := 176) (by decide) (by decide)
    exact ⟨off+i,by omega,by rw [stack,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl⟩
  have afterLoad := stackBlockPrefix (w := .extract) (by decide) v dep ep call machine valid fp src loadSites loads
    loadsStack path (loadTrace.mono (fun _ h => h.elim)) (depth := 936) stack (by decide) (by decide) base
  have afterMark := stackBlockPrefix (w := .extract) (by decide) v dep ep call machine valid fp src markSites marks
    marksStack (path.trans load) (markTrace.mono (by
      intro addr hit
      rw [spL] at hit
      exact inBuffer (off := 72+msg.size%64) (bytes := 1) (by omega) addr hit))
    (depth := 936) (spL.trans stack) (by decide) (by decide) afterLoad
  have seen := (path.trans load).trans mark
  have atCall : RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+5+5) 0x2000dde6 GuardOp.live := by
    refine ⟨afterMark,?_⟩
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans seen)
    exact pcA
  have slot : pushAddr a = stackPtr initial-944 := by
    change stackPtr a-8=_
    rw [spA,stack,BitVec.sub_sub]; rfl
  obtain ⟨reg,word,_⟩ := IndirectCall.hkdf_checked (s := ⟨0x2000dde6,0xff354c,0x2000dd10⟩) (by decide)
  obtain ⟨called,_⟩ := memoryCalledAt (w := .extract) (by decide) v dep ep call machine valid fp src atCall reg word
    seen write (depth := 944) slot (by
      intro addr hit
      rw [slot] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v stackOK (offset := 944) (bytes := 8) (by decide) (by decide) hit)
  have returned := memsetPrefix (w := .extract) (by decide) rfl v dep ep call machine valid fp src pre
    (by rw [zero]; rfl) len (by omega) (seen.trans one) (depth := 936)
    (by rw [spC,stack,BitVec.sub_sub]; rfl) (by decide) (by
      intro addr hit
      change (Component.mem (c.regValue .rdi) _).Covers addr at hit
      rw [dst] at hit
      exact inBuffer (off := 72+(msg.size%64+1)) (bytes := 64-(msg.size%64+1)) (by omega) addr hit) called
  rw [back] at returned
  let j := tick+5+5+1+Common.Memory.memsetSteps c (64-(msg.size%64+1))
  have cmpAt : RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      j 0x2000ddec GuardOp.live := ⟨returned.paired,fun here => (returned.position here).1⟩
  have cmp : RegisterEffect.Registered HkdfBody.table 0x2000ddec 0x2000ddf0 (.write (fun _ => True)) := by check_register_row
  have jump := cmpAt.step (w := .extract) (by decide) v dep ep call machine valid fp src cmp (after := GuardOp.live) (fun _ _ => trivial)
  have branch : (GuardOp.branch (.conditional 7) 6 0xa4).Registered HkdfBody.table 0x2000ddf0 :=
    GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl
  have last : PairedPrefix HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (j+2) GuardOp.live := by
    apply PairedPrefix.extend src jump.paired (by omega)
    intro idx r p k here lo hi rd i
    obtain rfl : idx = j+1 := by omega
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    exact GuardOp.reached (w := .extract) (by decide) v dep ep call machine valid fp src here branch
      (cur.fullCPU.rip.symm.trans (jump.rip here)) rd i
  simpa only [j,Nat.add_assoc,Nat.reduceAdd] using last

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Extract.Finalizer.Padding
