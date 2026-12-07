import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyOutputBlock
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyRelease
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortReturn
import ProvableZdr.Gate.Proof.Crypto.Hkdf.NestedReturn
import Hkdf.Proofs.Key.Hash

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

theorem outputReturnLow {before start inside initial small origin r p k watch b allow}
    (here : KeyReach HkdfBody.table inside b watch initial small origin (before+23) r p k)
    (path : Advances b before initial start)
    (trace : _root_.Crypto.StoreTrace (_root_.Crypto.BlockRow.restrict keyReturnRows HkdfBody.table.guardedRamWrites?)
      b start 24 allow) (ip : r.RIP = 0x20016692) : (stackTop r).toNat < 2^32 := by
  obtain ⟨_,row,found,_,guard,_⟩ := here.atBlockSite path trace (by decide)
  obtain ⟨fixed,encoded,raw⟩ : ∃ row, HkdfBody.table.lookup 0x20016692 = some row ∧
      row.ramGuard = DataRetPre 0x20016692 := ⟨_,rfl,rfl⟩
  rw [ip] at found
  cases Option.some.inj (found.symm.trans encoded)
  exact (raw ▸ guard : DataRetPre 0x20016692 r).2

theorem extractKeyOutputAt {h e ret state initial args key start before helper} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf)
    (ctx : Key.Context helper (returnBoundary initial) key)
    (built : Key.Ready helper (returnBoundary initial) key start)
    (path : Advances (returnBoundary initial) before initial start)
    (sp : stackPtr helper = stackPtr initial - 528)
    (dest : helper.regValue .rdi = stackPtr initial - 400)
    (back : returnBoundary helper = ⟨0x20001497, stackPtr initial - 520⟩) :
    ∃ final, start.RIP = 0x20016639 ∧
      stackPtr start = stackPtr initial - 904 ∧
      Advances (returnBoundary initial) 24 start final ∧ final.RIP = 0x20001497 ∧ stackPtr final = stackPtr initial - 520 ∧
      (⟨(stackPtr initial - 400).toNat,64⟩ : MemoryRegion).HasBytes final.external (Common.HMAC.keyBlock key) ∧
      (PairedPrefix HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
          before GuardOp.live →
        StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
          (before+24) GuardOp.live 0x20001497 520) := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  have base : stackPtr start = stackPtr initial - 904 := by rw [built.rsp,Key.blockAddress,sp,BitVec.sub_sub]; rfl
  obtain ⟨copied,copyRun,copyPC,copySP,stores⟩ := keyOutputTrace ctx built
  obtain ⟨final,exit,allStores,post,bytes⟩ := keyReturnTrace ctx built
  have outSP : stackPtr final = (returnBoundary helper).rsp := post.rsp
  have outIP := post.rip
  rw [back] at outSP outIP
  refine ⟨final,built.rip,base,exit,outIP,outSP,?_,?_⟩
  · simpa only [registerRegion,dest] using bytes
  · intro ready
    have located : StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after (before+23) GuardOp.live 0x20016692 528 := by
      apply keyReleaseAndRestore (w := .extract) (tick := _+17) (depth := 528) (by decide) rfl
        v dep ep call machine valid fp src _ (by decide)
      constructor
      · apply keyOutputPrefix (w := .extract) (by decide) v dep ep call machine valid fp src keyOutputRows path
          (depth := 904) _ base (by decide) (by decide) ready
        apply stores.mono
        intro a hit
        rw [dest] at hit
        exact stackBytesInsideEntry (im := .hkdf) .extract v (stackOfValid .extract valid) (offset := 400) (by decide) (by decide) hit
      · intro r p k here
        cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans copyRun))
        exact ⟨copyPC,copySP.trans base⟩
    exact nestedReturn (w := .extract) (depth := 520) (by decide) v dep ep call machine valid fp src located
      (by decide) ⟨_,rfl,rfl⟩ (fun here => outputReturnLow here path allStores (located.position here).1)
      (path.trans exit) outIP outSP

theorem extractShortKeyOutput {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf)
    (fits : (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size ≤ 64) :
    let key := Standard.saltKey (if args.salt.isEmpty then none else some args.salt)
    ∃ start final, Advances (returnBoundary initial) (42 + shortMemcpySteps key.size) initial start ∧ start.RIP = 0x20016639 ∧
      stackPtr start = stackPtr initial - 904 ∧
      Advances (returnBoundary initial) 24 start final ∧ final.RIP = 0x20001497 ∧ stackPtr final = stackPtr initial - 520 ∧
      (⟨(stackPtr initial - 400).toNat,64⟩ : MemoryRegion).HasBytes final.external (Common.HMAC.keyBlock key) ∧
      (PairedPrefix HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
          (42 + shortMemcpySteps key.size) GuardOp.live →
        StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
          ((42 + shortMemcpySteps key.size)+24) GuardOp.live 0x20001497 520) := by
  obtain ⟨_,helper,prior,_,_,_,called,ctx,sp,dest,back⟩ := extractKeyInvocation v call machine valid
  obtain ⟨c,helperEq⟩ := shortCopyFrom (prior.trans called) ctx fits
  have elapsed := c.elapsed
  rw [c.alignedSteps] at elapsed
  have path := (c.entered.trans elapsed).trans c.finalJump
  rw [Nat.add_right_comm _ _ 1] at path
  obtain ⟨final,result⟩ := extractKeyOutputAt v dep ep call machine valid fp c.ctx c.ready path
    ((congrArg stackPtr helperEq).trans sp) ((congrArg (fun s : RamState => s.regValue .rdi) helperEq).trans dest)
    ((congrArg returnBoundary helperEq).trans back)
  exact ⟨c.output,final,path,result⟩

theorem expandKeyOutputAt {h e ret state initial args key start before helper} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (fp : Footprint v .hkdf)
    (ctx : Key.Context helper (returnBoundary initial) key)
    (built : Key.Ready helper (returnBoundary initial) key start)
    (path : Advances (returnBoundary initial) before initial start)
    (sp : stackPtr helper = stackPtr initial - 384)
    (dest : helper.regValue .rdi = stackPtr initial - 192)
    (back : returnBoundary helper = ⟨0x20001263, stackPtr initial - 376⟩) :
    ∃ final, start.RIP = 0x20016639 ∧
      stackPtr start = stackPtr initial - 760 ∧
      Advances (returnBoundary initial) 24 start final ∧ final.RIP = 0x20001263 ∧ stackPtr final = stackPtr initial - 376 ∧
      (⟨(stackPtr initial - 192).toNat,64⟩ : MemoryRegion).HasBytes final.external (Common.HMAC.keyBlock key) ∧
      (PairedPrefix HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
          before GuardOp.live →
        StackPush.Located HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
          (before+24) GuardOp.live 0x20001263 376) := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  have base : stackPtr start = stackPtr initial - 760 := by rw [built.rsp,Key.blockAddress,sp,BitVec.sub_sub]; rfl
  obtain ⟨copied,copyRun,copyPC,copySP,stores⟩ := keyOutputTrace ctx built
  obtain ⟨final,exit,allStores,post,bytes⟩ := keyReturnTrace ctx built
  have outSP : stackPtr final = (returnBoundary helper).rsp := post.rsp
  have outIP := post.rip
  rw [back] at outSP outIP
  refine ⟨final,built.rip,base,exit,outIP,outSP,?_,?_⟩
  · simpa only [registerRegion,dest] using bytes
  · intro ready
    have located : StackPush.Located HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial
        (runnerRAM v) e.after (before+23) GuardOp.live 0x20016692 384 := by
      apply keyReleaseAndRestore (w := .expand) (tick := _+17) (depth := 384) (by decide) rfl
        v dep ep call machine valid fp src _ (by decide)
      constructor
      · apply keyOutputPrefix (w := .expand) (by decide) v dep ep call machine valid fp src keyOutputRows path
          (depth := 760) _ base (by decide) (by decide) ready
        apply stores.mono
        intro a hit
        rw [dest] at hit
        exact stackBytesInsideEntry (im := .hkdf) .expand v (stackOfValid .expand valid) (offset := 192) (by decide) (by decide) hit
      · intro r p k here
        cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans copyRun))
        exact ⟨copyPC,copySP.trans base⟩
    exact nestedReturn (w := .expand) (depth := 376) (by decide) v dep ep call machine valid fp src located
      (by decide) ⟨_,rfl,rfl⟩ (fun here => outputReturnLow here path allStores (located.position here).1)
      (path.trans exit) outIP outSP

theorem expandShortKeyOutput {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    let key := args.prk
    ∃ start final, Advances (returnBoundary initial) (57) initial start ∧ start.RIP = 0x20016639 ∧
      stackPtr start = stackPtr initial - 760 ∧
      Advances (returnBoundary initial) 24 start final ∧ final.RIP = 0x20001263 ∧ stackPtr final = stackPtr initial - 376 ∧
      (⟨(stackPtr initial - 192).toNat,64⟩ : MemoryRegion).HasBytes final.external (Common.HMAC.keyBlock key) ∧
      (PairedPrefix HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
          (57) GuardOp.live →
        StackPush.Located HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
          ((57)+24) GuardOp.live 0x20001263 376) := by
  obtain ⟨_,helper,prior,_,_,_,called,ctx,sp,dest,back⟩ := expandKeyInvocation v call obs machine valid
  have len : args.prk.size = 32 := obs.2.1
  have fits : args.prk.size ≤ 64 := by omega
  obtain ⟨c,helperEq⟩ := shortCopyFrom (prior.trans called) ctx fits
  have elapsed := c.elapsed
  rw [c.alignedSteps] at elapsed
  have path := (c.entered.trans elapsed).trans c.finalJump
  rw [len,show 37+shortMemcpySteps 32+1 = 57 by decide] at path
  obtain ⟨final,result⟩ := expandKeyOutputAt v dep ep call machine valid fp c.ctx c.ready path
    ((congrArg stackPtr helperEq).trans sp) ((congrArg (fun s : RamState => s.regValue .rdi) helperEq).trans dest)
    ((congrArg returnBoundary helperEq).trans back)
  exact ⟨c.output,final,path,result⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
