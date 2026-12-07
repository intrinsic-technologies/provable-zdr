import ProvableZdr.Gate.CryptoBridge.Walk.P256Initialized
import ProvableZdr.Gate.CryptoBridge.Walk.P256Descriptors
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import P256.Proofs.PublicKeyWrapper.Entry.Prologue

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

abbrev PublicAt {e : Edge} {initial : RamState} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) :=
  RegisterEffect.AtPC table (Wrapper.publicKey.writeFootprint (CryptoImage.p256.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
    e.after tick pc GuardOp.live

/-- The three argument checks and two descriptor loads reach the public-key
input copy on the same selected RAM used by the primitive proof. -/
theorem publicArguments {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ t, Advances (returnBoundary initial) 23 initial t ∧ P256.Proofs.PublicKeyWrapper.Entry.GuardedEntry initial t input ∧
      PublicAt v 23 0x101d80 := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  obtain ⟨t,path,guarded,⟨a,toA,ipA,ap,al⟩,⟨u,toU,ipU⟩,⟨mid,toMid,ipMid⟩⟩ :=
    P256.Proofs.PublicKeyWrapper.Entry.guards_correct_exact machine.1 machine.2 valid.choose_spec
  have base := publicKeyInitializedRows v rc ep call entry machine valid obs fp src
  have test : PublicAt v 14 0x101d5b := base.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have count : PublicAt v 15 0x101d61 := test.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 6 0x32e) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨a,toA,ipA⟩
  have saved : PublicAt v 16 0x101d64 := count.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  obtain ⟨ptrMem,ptrWatch⟩ := singletonDescriptors v fp valid.choose_spec obs.1.2.1 (regNo := .rdi) (.inl rfl)
  obtain ⟨lenMem,lenWatch⟩ := singletonDescriptors v fp valid.choose_spec obs.1.2.1 (regNo := .rdx) (.inr rfl)
  have ptr : PublicAt v 17 0x101d67 := by
    apply RegisterEffect.AtPC.loadEntryOperand key v rc ep call machine valid fp src
      ⟨0x101d64,3,.base 7 .none,64,1⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) saved ptrMem ptrWatch
    intro r p k here
    apply (BitVec.add_zero _).trans
    refine RegisterEffect.AtPC.keepRegister (reg := 7) src count saved ?_ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ here
    intro r p k prev
    cases Option.some.inj (prev.rawAdvances.1.symm.trans toA)
    exact ap
  have len : PublicAt v 18 0x101d6a := by
    apply RegisterEffect.AtPC.loadEntryOperand key v rc ep call machine valid fp src
      ⟨0x101d67,3,.base 2 .none,64,0⟩ (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) ptr lenMem lenWatch
    intro r p k here
    apply (BitVec.add_zero _).trans
    refine RegisterEffect.AtPC.keepRegister (reg := 2) src saved ptr ?_ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ here
    intro r p k before
    refine RegisterEffect.AtPC.keepRegister (reg := 2) src count saved ?_ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ before
    intro r p k prev
    cases Option.some.inj (prev.rawAdvances.1.symm.trans toA)
    exact al
  have testPtr : PublicAt v 19 0x101d6d := len.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  have nonzero : PublicAt v 20 0x101d73 := testPtr.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 4) 6 0x30a) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨u,toU,ipU⟩
  have cmp : PublicAt v 21 0x101d77 := nonzero.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have size : PublicAt v 22 0x101d7d := cmp.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 5) 6 0x312) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨mid,toMid,ipMid⟩
  exact ⟨t,path,guarded,size.step key v rc ep call machine valid fp src (action := .keep)
    (by check_register_row) (fun _ h => h)⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
