import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyCalls
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandSetup
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExtractSetup
import ProvableZdr.Gate.CryptoBridge.Walk.StackPush

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem keyCallPrefix {w h e ret state initial n m f g first pc cont} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (before : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after first GuardOp.live)
    (row : StackPush.Registered (keyBodyTable w key) pc 0x20016320 (.imm cont))
    {actual : RamState} (path : Advances (returnBoundary initial) first initial actual) (pos : actual.RIP = pc)
    (write : MemWritable actual (pushAddr actual) 8)
    (slot : ∀ a, (Component.mem (pushAddr actual) 8).Covers a → frame w e a.toNat) :
    PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (first+1) GuardOp.live := by
  apply PairedPrefix.extend src before (Nat.le_succ _)
  intro j r p k here lo hi ready i
  obtain rfl : first = j := by omega
  have same : actual = r := RunResult.outOfFuel.inj (Option.some.inj (path.symm.trans here.rawAdvances.1))
  subst actual
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨t,q,u,owned,rd,_⟩ := StackPush.reached key v dep ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans pos) ready ⟨write.low,write.mem,write.tables⟩ slot i
  exact ⟨t,q,u,owned,rd⟩

/-- Every reached physical instruction through extract's CALL into the key
helper, with the three ready states and live flags upon callee entry. -/
theorem extractKeyCallPrefix {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = extractOp.entry) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) :
    PairedPrefix HkdfBody.table (frame .extract e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      22 GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExtract.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .extract args (by decide) v dep ep call machine valid fp run
  obtain ⟨_,_,path,pos,write,slot,_⟩ := extractKeyInvocation v call machine valid
  have row : StackPush.Registered HkdfBody.table 0x20001492 0x20016320 (.imm 0x20001497) :=
    StackPush.register rfl rfl rfl
  exact keyCallPrefix (w := .extract) (by decide) v dep ep call machine valid fp src
    (extractSetupPrefix v dep ep call entry machine valid fp) row path pos write slot

/-- Every reached physical instruction through expand's CALL into the key
helper with its observed 32-byte PRK. -/
theorem expandKeyCallPrefix {h e ret state initial args} (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall .hkdf e ret)
    (entry : e.after.RIP.toNat = expandOp.entry) (machine : MachineReady initial) (valid : expandOp.valid initial args)
    (obs : expandOp.observed e.after args) (fp : Footprint v .hkdf) :
    PairedPrefix HkdfBody.table (frame .expand e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      18 GuardOp.live := by
  obtain ⟨_,_,run⟩ := labeledExpand.1 initial args machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v dep ep call machine valid fp run
  obtain ⟨_,_,path,pos,write,slot,_⟩ := expandKeyInvocation v call obs machine valid
  have row : StackPush.Registered HkdfBody.table 0x2000125e 0x20016320 (.imm 0x20001263) :=
    StackPush.register rfl rfl rfl
  exact keyCallPrefix (w := .expand) (by decide) v dep ep call machine valid fp src
    (expandSetupPrefix v dep ep call entry machine valid obs fp) row path pos write slot

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
