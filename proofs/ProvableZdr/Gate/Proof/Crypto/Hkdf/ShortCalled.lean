import ProvableZdr.Gate.Proof.Crypto.Hkdf.ShortCallSite
import ProvableZdr.Gate.CryptoBridge.Walk.IndirectSites

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The measured indirect CALL enters the measured memory routine and places its continuation on
the same stack slot in each reached execution. -/
theorem memoryCalledAt {w h e ret state initial f g n m tick depth actual pc disp target} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (previous : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick pc GuardOp.live)
    (reg : IndirectCall.Registered (keyBodyTable w key) pc disp)
    (word : IndirectCall.MeasuredWord (operation w).2.image (IndirectCall.slot pc disp) target)
    (path : Advances (returnBoundary initial) tick initial actual) (write : MemWritable actual (pushAddr actual) 8)
    (addr : pushAddr actual = stackPtr initial - BitVec.ofNat 64 depth)
    (bound : ∀ a, (Component.mem (pushAddr actual) 8).Covers a → frame w e a.toNat) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+1) GuardOp.live target depth ∧
    ∀ {r p k}, KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) r p k → stackTop r = pc+6 := by
  have physical {r p k} (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) (i : StepInputs) :
      ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch (frame w e) r p k i t q u ∧
        KeyReady GuardOp.live t q u ∧ (t.RIP = target ∧ stackPtr t = stackPtr initial - BitVec.ofNat 64 depth) ∧
        stackTop t = pc+6 := by
    have eq : actual = r := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path)).symm
    subst actual
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,ready,ip,_,_,held,_⟩ := IndirectCall.reached key v dep ep call machine valid fp src here
      reg (cur.fullCPU.rip.symm.trans (previous.rip here)) word (previous.paired.2 here)
      ⟨write.low,write.mem,write.tables⟩ bound i
    exact ⟨t,q,u,owned,ready,⟨ip,held.writes.1.trans addr⟩,(IndirectCall.progress held).2.1⟩
  have pos {r p k} (here : KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+1) r p k) :
      (r.RIP = target ∧ stackPtr r = stackPtr initial - BitVec.ofNat 64 depth) ∧ stackTop r = pc+6 := by
    apply here.afterOne src (fun r _ _ => (r.RIP = target ∧ stackPtr r = stackPtr initial - BitVec.ofNat 64 depth) ∧
      stackTop r = pc+6) (fun _ old => old)
    intro r p k prev i
    obtain ⟨t,q,u,owned,_,next⟩ := physical prev i
    exact ⟨t,q,u,owned,next⟩
  refine ⟨⟨?_,fun reached => (pos reached).1⟩,fun reached => (pos reached).2⟩
  apply PairedPrefix.extend src previous.paired (by omega)
  intro j r p k here lo hi _ i
  obtain rfl : j = tick := by omega
  obtain ⟨t,q,u,owned,ready,_⟩ := physical here i
  exact ⟨t,q,u,owned,ready⟩

theorem memcpyCalledAt {w h e ret state initial f g n m tick depth actual pc disp} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (previous : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick pc GuardOp.live)
    (reg : IndirectCall.Registered (keyBodyTable w key) pc disp)
    (word : IndirectCall.MeasuredWord (operation w).2.image (IndirectCall.slot pc disp) 0x2000dd60)
    (path : Advances (returnBoundary initial) tick initial actual) (write : MemWritable actual (pushAddr actual) 8)
    (addr : pushAddr actual = stackPtr initial - BitVec.ofNat 64 depth)
    (bound : ∀ a, (Component.mem (pushAddr actual) 8).Covers a → frame w e a.toNat) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (tick+1) GuardOp.live 0x2000dd60 depth ∧
    ∀ {r p k}, KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) r p k → stackTop r = pc+6 :=
  memoryCalledAt key v dep ep call machine valid fp src previous reg word path write addr bound

theorem extractMemcpyCalled {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf)
    (fits : (Standard.saltKey (if args.salt.isEmpty then none else some args.salt)).size ≤ 64) :
    StackPush.Located HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      41 GuardOp.live 0x2000dd60 912 ∧
    ∀ {r p k}, KeyReach HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 41 r p k → stackTop r = 0x20016389 := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  obtain ⟨reg,word,_⟩ := IndirectCall.hkdf_checked (s := ⟨0x20016383,0xfeaf8f,0x2000dd60⟩) (by decide)
  obtain ⟨prev,t,path,_,write,addr,bound⟩ := extractShortCallSite v dep ep call entry machine valid fp fits
  exact memcpyCalledAt (w := .extract) (by decide) v dep ep call machine valid fp src prev reg word path write addr bound

theorem expandMemcpyCalled {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    StackPush.Located HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      37 GuardOp.live 0x2000dd60 768 ∧
    ∀ {r p k}, KeyReach HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after 37 r p k → stackTop r = 0x20016389 := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  obtain ⟨reg,word,_⟩ := IndirectCall.hkdf_checked (s := ⟨0x20016383,0xfeaf8f,0x2000dd60⟩) (by decide)
  obtain ⟨prev,t,path,_,write,addr,bound⟩ := expandShortCallSite v dep ep call entry machine valid obs fp
  exact memcpyCalledAt (w := .expand) (by decide) v dep ep call machine valid fp src prev reg word path write addr bound

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
