import Hkdf.Proofs.Key.Hash.Buffer
import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongFirstHash
import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongBufferCopy
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortReturn
import ProvableZdr.Gate.Proof.Crypto.Hkdf.HashSetupPrefix

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private abbrev bufferRows := Key.Hash.BufferSetup.rows

private theorem bufferRegistered : _root_.Crypto.BlockRow.Checked HkdfBody.table.guardedRamWrites? bufferRows := by
  check_block_rows Key.Hash.BufferSetup.rows

private theorem bufferCovered : SetupRowsCovered HkdfBody.table bufferRows := by
  intro pc hp
  change pc ∈ [0x20016413,0x2001641b,0x20016423,0x20016426,0x20016429] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact .inl (registeredMove (by decide))
  · exact .inr (.inr ⟨0x20016423,by check_register_row⟩)
  · exact .inr (.inr ⟨0x20016426,by check_register_row⟩)
  · exact .inr (.inr ⟨0x20016429,by check_register_row⟩)
  · exact .inr (.inr ⟨0x2001642c,by check_register_row⟩)

/-- After the full salt blocks return, the measured prefix buffers exactly
the remaining salt bytes and reaches the SHA padding code with that stream. -/
theorem extractLongBufferAt {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = extractOp.entry)
    (machine : MachineReady initial) (valid : extractOp.valid initial args) (obs : extractOp.observed e.after args)
    (fp : Footprint v .hkdf) (long : 64 < (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    ∃ helper out,
      let tick := 59 + Compression.nonemptySteps (key.size/64) + 5 + 1 + shortMemcpySteps (key.size%64) + 16
      Advances (returnBoundary initial) 22 initial helper ∧
      Key.Context helper (returnBoundary initial) key ∧ stackPtr helper = stackPtr initial - 528 ∧
      Advances (returnBoundary initial) tick initial out ∧ Key.Hash.Working helper (returnBoundary initial) out ∧
      Common.StreamAt out (rspOf out+64) key ∧ out.RIP = 0x20016442 ∧
      RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v)
        e.after tick 0x20016442 GuardOp.live := by
  let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
  change 64 < key.size at long
  obtain ⟨helper,_,s,entered,branch,setup,ctx,sp,prepared,_⟩ := extractLongKeySetup v call machine valid long
  obtain ⟨⟨_,u,one,_⟩,restore⟩ := Key.Hash.compress_full_blocks_for_result ctx prepared
  obtain ⟨z,t,pathZ,elapsed,result,paired⟩ := extractLongFirstHash v dep ep call entry machine valid obs fp long
  have pathU : Advances (returnBoundary initial) 59 initial u := ((entered.trans branch).trans setup).trans one
  cases Option.some.inj (pathU.symm.trans pathZ)
  obtain ⟨work,ip,hash,tailP,tailN,blockCount⟩ := restore one result
  have block : rspOf t = Key.blockAddress helper := work.rsp
  have spT : stackPtr t = stackPtr initial-904 := by rw [work.rsp,Key.blockAddress,sp,BitVec.sub_sub]; rfl
  obtain ⟨beforeCopy,copy,returned,out,five,trace,site,write,siteSP,invoke,copyPre,copySP,dest,source,length,
      copied,continuation,_,restSP,localPre,ready,loaded,last,finalState,paddingPC,stream⟩ :=
    Key.Hash.buffer_observed ctx work ip (by rw [block]; exact hash) (tailP.trans prepared.tailPointer)
      (tailN.trans prepared.tailLength) _ bufferRegistered.restrict (by rw [block]; exact blockCount)
  have stk := stackOfValid .extract valid
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  have path := pathU.trans elapsed
  have slot : rspOf t + 295 = stackPtr initial - 609 := by
    rw [show rspOf t = stackPtr initial-904 from spT]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  have setupDone := measuredSetupPrefix (w := .extract) (by decide) v dep ep call machine valid fp src bufferRows
    bufferCovered path (trace.mono (by
      intro a ha
      rw [slot] at ha
      exact stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 609) (by decide) (by decide) ha)) paired.paired
  have atCall : RegisterEffect.AtPC _ _ _ _ _ _ _ _ 0x2001642c _ := ⟨setupDone,fun here => by
    cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans five))
    exact site⟩
  have push : pushAddr beforeCopy = stackPtr initial-912 := by
    change stackPtr beforeCopy - 8 = _
    rw [siteSP,spT,BitVec.sub_sub]; rfl
  obtain ⟨reg,word,_⟩ := IndirectCall.hkdf_checked (s := ⟨0x2001642c,0xfeaee6,0x2000dd60⟩) (by decide)
  obtain ⟨called,_⟩ := memcpyCalledAt (w := .extract) (depth := 912) (by decide) v dep ep call machine valid fp src
    atCall reg word (path.trans five) write push
    (fun _ hit => stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 912) (by decide) (by decide) (push ▸ hit))
  obtain ⟨_,helper',saltPtr,toCall,_,_,_,entered',_,_,_,_⟩ := extractKeyInvocationSource v call machine valid
  cases Option.some.inj ((toCall.trans entered').symm.trans entered)
  have nonempty : args.salt.isEmpty ≠ true := by
    intro empty
    simp [key,empty,Standard.saltKey] at long
    exact (by decide : ¬ 64 < (⟨Array.replicate 32 0⟩ : ByteArray).size) long
  have size : key = args.salt := by simp [key,nonempty,Standard.saltKey]
  have saltRead := obs.2.2.2
  rw [ite_eq_right nonempty] at saltRead
  have address := (saltPtr.trans (ite_eq_right nonempty)).trans (v.registers .rcx)
  have low := ctx.inputBounded
  change (helper.regValue .rsi).toNat + key.size < 2^32 at low
  rw [address,size] at low
  have watch := observedWatch v fp saltRead low
  have remSize := Nat.mod_lt key.size (by decide : 0 < 64)
  have dst : rdi.read copy = stackPtr initial-672 := by rw [show rdi.read copy = _ from dest,sp,BitVec.sub_sub]; rfl
  have copyPath := ((path.trans five).trans invoke)
  have back := memcpyPrefix (w := .extract) (depth := 904) (by decide) rfl v dep ep call machine valid fp src
    copyPre length (by change key.size%64 < 2^32; omega) copyPath (by rw [copySP,sp,BitVec.sub_sub]; rfl) (by decide)
    (fun j hj => by
      change v.watch (copy.regValue .rsi + BitVec.ofNat 64 j)
      rw [source,address,BitVec.add_assoc,← BitVec.ofNat_add]
      apply watch
      apply Nat.lt_of_lt_of_eq _ (congrArg ByteArray.size size)
      change 64*(key.size/64)+j < key.size
      change j < key.size%64 at hj
      omega)
    (fun a hit => by
      rw [dst] at hit
      exact stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 672) (by decide) (by change key.size%64 ≤ 672; omega) hit) called
  rw [continuation] at back
  have start := copyPath.trans copied
  have done := bufferCopyPrefix v dep ep call machine valid fp src ctx.stride ctx.outerBoundary ready loaded localPre
    start (restSP.trans spT) ⟨back.paired,fun here => (back.position here).1⟩
  have align : (stackPtr helper).toNat % 16 = 8 := ctx.stack.2.2.2
  have room : 720 ≤ (stackPtr helper).toNat := ctx.stack.2.2.1
  have steps := memcpyStepsOfAligned (copy := copy) (key.size%64) (by
    have offset : (stackPtr helper - 144).toNat = (stackPtr helper).toNat - 144 :=
      Key.stack_sub_toNat ctx.toCalleePre (offset := 144) (by decide)
    rw [dest,offset]
    omega)
  refine ⟨helper,out,entered,ctx,sp,?_,finalState,stream,paddingPC,?_⟩
  · rw [← steps]
    exact start.trans last
  · rw [← steps]
    exact done

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
