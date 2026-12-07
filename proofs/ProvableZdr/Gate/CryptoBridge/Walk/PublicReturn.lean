import ProvableZdr.Gate.CryptoBridge.Walk.PublicScrub
import ProvableZdr.Gate.CryptoBridge.Walk.FinalReturn
import ProvableZdr.Gate.CryptoBridge.Walk.ReturnPrefix
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyRestores
import ProvableZdr.Gate.Proof.Crypto.KeySchedule
import P256.Proofs.PublicKeyWrapper.Finish.Tail.Restore
import P256.Proofs.PublicKeyWrapper.Finish.Tail.Store

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

private abbrev lengthStore : ScalarStore := ⟨0x102078,3,.base 3 .none,64,.move (.reg 15)⟩

/-- The output-length store uses the caller buffer, followed by the successful return status. -/
theorem publicLength (point : PublicPointRows) (serializer : SerializerRows)
    {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ j t, Advances (returnBoundary initial) j initial t ∧ Finish.Copied initial t input 0x10207d ∧ PublicAt v j 0x10207d := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  obtain ⟨j,t,path,st,base⟩ := publicScrub point serializer v rc ep call entry machine valid obs fp src
  have pre := Finish.pre_of_call raw st.bytes.1
  obtain ⟨u,two,post,_,_⟩ := Finish.Tail.finish_store_exact pre st (outer_boundary raw machine.2 machine.1)
  have addr : lengthStore.addr t = initial.regValue .rcx := (BitVec.add_zero _).trans st.output
  have row : lengthStore.Registered table := ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl
  obtain ⟨rule,found,checked,_⟩ := row.row
  have guard : rule.ramGuard t := by
    rw [checked.bareGuard,ScalarStore.rawPre]
    refine ⟨st.rip,?_⟩
    rw [addr]
    have word := (st.output_writable pre).add 0 (len := 8) (by decide)
    simp only [BitVec.add_zero] at word
    exact ⟨word.low,word.mem,word.tables⟩
  have ready := readyToStep st.machine st.bindingsSupported
  have decoded : table.guardedRamWrites? t = some (lengthStore.effect t).writes := by
    simp only [BodyTable.guardedRamWrites?,st.rip,found,Option.bind_some,ready,guard,and_self,ite_true,checked.bareEffect]
  have trace : _root_.Crypto.StoreTrace table.guardedRamWrites? (returnBoundary initial) t 1
      (fun a => p256Owned .publicKey e a.toNat) := by
    apply _root_.Crypto.StoreTrace.one decoded
    rintro a ⟨wr,mem,hit⟩
    obtain ⟨dst,onlyDst,component⟩ := lengthStore.destination t
    obtain rfl : wr = dst := (List.mem_singleton.mp mem).trans (List.mem_singleton.mp onlyDst).symm
    rw [component] at hit
    apply publicOutputInside v valid st.bytes.1
    apply pre.output_contains (off := 0) (len := 8) (by decide)
    change (Component.mem (lengthStore.addr t) 8).Covers a at hit
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero,addr] using hit
  have stored := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace
    (j := 0) (by decide) lengthStore row rfl base
  have clear : PublicAt v (j+2) 0x10207d := stored.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  exact ⟨j+2,u,path.trans two,post,clear⟩

/-- The complete outer public-key walk, with the mathematical point and
serialization helpers provided on the same selected RAM. -/
theorem publicKeyRowsOfNested (point : PublicPointRows) (serializer : SerializerRows) : KeyRowsFor .publicKey table := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  apply KeyRowsFor.ofReturnPrefix (w := .publicKey) key
  intro input h e ret state initial v rc ep call entry _ obs machine valid fp
  obtain ⟨_,_,complete⟩ := Proof.Crypto.publicKey.1 initial input machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .publicKey input key v rc ep call machine valid fp complete
  obtain ⟨tick,t,path,st,base⟩ := publicLength point serializer v rc ep call entry machine valid obs fp src
  have raw := valid.choose_spec
  have hb := initial_boundary raw machine.2 machine.1
  obtain ⟨boundary,eq,low,outside⟩ := raw.returnAddress
  rw [hb] at eq
  cases eq
  obtain ⟨⟨a,one,popPC,popSP⟩,⟨z,seven,retPC,retWord⟩,u,eight,_⟩ :=
    Finish.Tail.restore_exact (Finish.pre_of_call raw st.bytes.1) st outside low
  have afterAdd : PublicAt v (tick+1) 0x102084 := base.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have start : StackPush.Located table _ _ _ _ _ _ (tick+1) GuardOp.live 0x102084 48 :=
    ⟨afterAdd.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one)))
      rw [eq]
      exact ⟨popPC,popSP⟩⟩
  have p1 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 40) start
    (pc := 0x102084) (len := 1) (dst := 3) (StackRow.register rfl rfl rfl) (by decide)
  have p2 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 32) p1
    (pc := 0x102085) (len := 2) (dst := 12) (StackRow.register rfl rfl rfl) (by decide)
  have p3 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 24) p2
    (pc := 0x102087) (len := 2) (dst := 13) (StackRow.register rfl rfl rfl) (by decide)
  have p4 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 16) p3
    (pc := 0x102089) (len := 2) (dst := 14) (StackRow.register rfl rfl rfl) (by decide)
  have p5 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 8) p4
    (pc := 0x10208b) (len := 2) (dst := 15) (StackRow.register rfl rfl rfl) (by decide)
  have p6 := HkdfRows.popLocated key v rc ep call machine valid fp src (depth := 0) p5
    (pc := 0x10208d) (len := 1) (dst := 5) (StackRow.register rfl rfl rfl) (by decide)
  have atRet := path.trans seven
  refine ⟨tick+8,u,GuardOp.live,StackReturn.uniqueAtLast hb atRet (path.returns eight),?_⟩
  apply StackReturn.pairedFinalReturn key v rc ep call machine valid fp src p6 ⟨_,rfl,rfl⟩
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atRet))
  rwa [eq,retWord]

end ProvableZdr.Gate.CryptoBridge.P256Body
