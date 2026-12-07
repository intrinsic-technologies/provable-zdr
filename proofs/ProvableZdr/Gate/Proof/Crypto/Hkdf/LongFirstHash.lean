import ProvableZdr.Gate.Proof.Crypto.Hkdf.LongCompression
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortOperands
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalInvocation

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem firstInput {helper s u b key} (ctx : Key.Context helper b key) (prepared : Key.Hash.InitialBlocks helper b key s)
    (one : Advances b 1 s u) (write : MemWritable s (pushAddr s) 8) :
    u.regValue .rsi = helper.regValue .rsi := by
  have address : pushAddr s = stackPtr helper - 384 := by
    change stackPtr s - 8 = _
    rw [prepared.rsp,Key.blockAddress,BitVec.sub_sub]
    rfl
  have code := programText_slice (programLoaded_codeIn prepared.loaded) 0x1640e (encodeCallRel32 0xffff31ad)
    (by decide) (by decide +kernel)
  have separate : RangeApart (pushAddr s) 8 0x2001640e 5 := by
    rw [address]
    exact Key.stack_codeApart ctx (offset := 384) (codeOffset := 0x1640e) (by decide) (by decide) (by decide)
  obtain ⟨t,step,_,held⟩ := (call_rel32_effect_step 0x2001640e 0xffff31ad (by decide)).advances
    (supportedMachine_readyToStep prepared.machine) code ⟨prepared.rip,write,separate⟩
    (boundary_ne_program ctx.outerBoundary (inProgram_of_textOffset 0x95c0 (by decide)))
  cases Option.some.inj (step.symm.trans one)
  exact (held.agrees.read (n := 64) (r := 6) (by simp [callEffect,pushEffect_components])).trans prepared.inputPointer

/-- The first long-salt SHA invocation returns to the key normalizer after all
full salt blocks. The chaining state and the physical prefix refer to
this exact invocation and number of retired instructions. -/
theorem extractLongFirstHash {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (entry : e.after.RIP.toNat = extractOp.entry)
    (machine : MachineReady initial) (valid : extractOp.valid initial args) (obs : extractOp.observed e.after args)
    (fp : Footprint v .hkdf) (long : 64 < (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    let count := key.size/64
    ∃ u t, Advances (returnBoundary initial) 59 initial u ∧
      Advances (returnBoundary initial) (Compression.nonemptySteps count) u t ∧
      CompressionResult u t (returnBoundary initial) NIST.SHA256.initialHash (fullBlocks key) ∧
      StackPush.Located HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
        (59+Compression.nonemptySteps count) GuardOp.live 0x20016413 904 := by
  let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
  change 64 < key.size at long
  obtain ⟨helper,_,s,entered,branch,setup,ctx,sp,prepared,_⟩ := extractLongKeySetup v call machine valid long
  obtain ⟨⟨write,u,one,stack,hash,target,pre⟩,_⟩ := Key.Hash.compress_full_blocks_observed ctx prepared
  have path : Advances (returnBoundary initial) 59 initial u := ((entered.trans branch).trans setup).trans one
  obtain ⟨_,helper',source,toCall,_,_,_,invoke,_,_,_,_⟩ := extractKeyInvocationSource v call machine valid
  cases Option.some.inj ((toCall.trans invoke).symm.trans entered)
  have nonempty : args.salt.isEmpty ≠ true := by
    intro empty
    simp [key,empty,Standard.saltKey] at long
    exact (by decide : ¬ 64 < (⟨Array.replicate 32 0⟩ : ByteArray).size) long
  have size : key = args.salt := by simp [key,nonempty,Standard.saltKey]
  have pointer : u.regValue .rsi = e.after.regValue .rcx :=
    (firstInput ctx prepared one write).trans ((source.trans (if_neg nonempty)).trans (v.registers .rcx))
  have saltRead := obs.2.2.2
  rw [if_neg nonempty] at saltRead
  have saltBound := ctx.inputBounded
  change (helper.regValue .rsi).toNat + key.size < 2^32 at saltBound
  have saltPointer := (source.trans (if_neg nonempty)).trans (v.registers .rcx)
  rw [saltPointer,size] at saltBound
  have saltWatch := observedWatch v fp saltRead saltBound
  have spU : stackPtr u = stackPtr initial - 912 := by rw [stack,sp,BitVec.sub_sub]; rfl
  have outU : u.regValue .rdi = stackPtr initial - 608 := by
    rw [hash,prepared.hashPointer,Key.blockAddress,sp]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceNeg,BitVec.reduceAdd]
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  obtain ⟨_,_,_,_,_,_,_,begun⟩ := extractLongCompression v dep ep call entry machine valid fp long
  have stk := stackOfValid .extract valid
  have validCopy := valid
  obtain ⟨_,preW⟩ := validCopy
  have pages : (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha page => (preW.stackSeparation.2 _ (by simp <;> rfl)).2 a ha (.inr page)
  obtain ⟨t,steps,result,paired⟩ := Compression.physicalInvocation (w := .extract) (by decide) rfl v dep ep call
    machine valid fp src (depth := 904) pre (by change 0 < key.size / 64; omega) path spU pages (by decide) (by decide)
    (fun _ member => .inr (.inl (stackInside v call stk (depth := 912) (by decide) spU member)))
    (fun _ member => stackBytesInsideEntry (im := .hkdf) .extract v stk (offset := 608) (by decide) (by decide) (outU ▸ member))
    (fun j hj => by rw [pointer]; apply saltWatch; rw [← size]; change j < 64*(key.size/64) at hj; omega) begun
  rw [target] at paired
  exact ⟨u,t,path,steps,result,paired⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
