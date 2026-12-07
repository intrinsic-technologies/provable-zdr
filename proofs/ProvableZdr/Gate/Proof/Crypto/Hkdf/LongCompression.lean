import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongKeySetup
import Hkdf.Proofs.Key.Hash.Blocks
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.Invocation
import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The first SHA call in long-salt normalization consumes every complete
64-byte block. Its trace measures every actual destination in the outer caller's
stack, including the digest writes through RDI. -/
theorem extractLongCompression {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = extractOp.entry)
    (machine : MachineReady initial) (valid : extractOp.valid initial args) (fp : Footprint v .hkdf)
    (long : 64 < (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    let count := key.size / 64
    let steps := 9 + (14 + (Hkdf.Proofs.Common.SHA256.Compression.Decoded.instructions.length+3)*count + 1+8+8)
    ∃ u last, Advances (returnBoundary initial) 59 initial u ∧
      CompressionPre u (returnBoundary initial) NIST.SHA256.initialHash (fullBlocks key) count ∧
      Advances (returnBoundary initial) steps u last ∧ last.RIP = 0x20016413 ∧
      _root_.Crypto.StoreTrace HkdfBody.table.guardedRamWrites? (returnBoundary initial) u steps
        (fun a => frame e a.toNat) ∧
      RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
        e.after 59 0x200095c0 longSetupLive := by
  let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
  obtain ⟨helper,_,s,prior,branch,setup,ctx,sp,prepared,_⟩ := extractLongKeySetup v call machine valid long
  have path : Advances (returnBoundary initial) 58 initial s := (prior.trans branch).trans setup
  obtain ⟨⟨write,u,one,rspU,ptrU,retU,pre⟩,_⟩ := Key.Hash.compress_full_blocks_observed ctx prepared
  obtain ⟨last,elapsed,result,marked⟩ := Compression.invocationTrace pre
  have pos : key.size / 64 ≠ 0 := by change 64 < key.size at long; omega
  simp only [show (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size / 64 ≠ 0 from pos,
    ite_false] at elapsed marked
  have spU : stackPtr u = stackPtr initial - 912 := by rw [rspU,sp,BitVec.sub_sub]; rfl
  have outU : u.regValue .rdi = stackPtr initial - 608 := by
    rw [ptrU,prepared.hashPointer,Key.blockAddress,sp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  have stack := stackOfValid .extract valid
  refine ⟨u,last,path.trans one,pre,elapsed,result.rip.trans (congrArg ReturnBoundary.rip retU),marked.mono ?_,?_⟩
  · rintro a (inside | output)
    · exact .inr (.inl (stackInside v call stack (depth := 912) (by decide) spU inside))
    · rw [outU] at output
      exact stackBytesInsideEntry (im := .hkdf) .extract v stack (offset := 608) (by decide) (by decide) output
  · obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
    obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
    have base := extractLongKeyPrepared v dep ep call entry machine valid fp long
    have row : StackPush.Registered HkdfBody.table 0x2001640e 0x200095c0 (.imm 0x20016413) :=
      StackPush.register rfl rfl rfl
    apply RegisterEffect.AtPC.advance src base
    intro r p k here i
    have rd := base.paired.2 here
    have same := RunResult.outOfFuel.inj (Option.some.inj (path.symm.trans here.rawAdvances.1))
    subst r
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have slot (a) (hit : (Component.mem (pushAddr s) 8).Covers a) : frame e a.toNat := by
      have addr : pushAddr s = stackPtr initial - 912 := by
        change stackPtr s - 8 = _
        rw [prepared.rsp,Key.blockAddress,sp,BitVec.sub_sub,BitVec.sub_sub]
        rfl
      rw [addr] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v stack (offset := 912) (by decide) (by decide) hit
    obtain ⟨t,q,z,step,after,raw,_⟩ := StackPush.reached (w := .extract) (by decide) v dep ep call machine valid fp
      src here row (cur.fullCPU.rip.symm.trans prepared.rip) rd ⟨write.low,write.mem,write.tables⟩ slot i
    exact ⟨t,q,z,step,after,raw.rip⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
