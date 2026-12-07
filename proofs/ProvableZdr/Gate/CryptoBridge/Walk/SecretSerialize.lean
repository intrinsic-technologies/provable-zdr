import ProvableZdr.Gate.CryptoBridge.Walk.SerializeTrace
import ProvableZdr.Gate.CryptoBridge.Walk.TracedMove
import ProvableZdr.Gate.CryptoBridge.Walk.SecretPrepared
import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Run
import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Tail

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.SecretKeyWrapper
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.secretKey.writeFootprint (CryptoImage.p256.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem outputBound {e : Edge} {initial off len a} (v : EntryView e.after initial)
    (pre : Epilogue.Success.Pre initial) (bound : off+len ≤ 40)
    (hit : (Component.mem (initial.regValue .rcx + BitVec.ofNat 64 off) len).Covers a) :
    frame e a.toNat := by
  have contains := Epilogue.Success.output_contains pre bound hit
  change (initial.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (initial.regValue .rcx).toNat + 40 at contains
  have capacity := pre.capacity
  apply Or.inl
  change (e.after.regValue .rcx).toNat ≤ a.toNat ∧ a.toNat < (e.after.regValue .rcx).toNat + (e.after.regValue .r8).toNat
  rw [← v.registers .rcx,← v.registers .r8]
  omega

section
variable {h e ret state initial input f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
  (machine : MachineReady initial) (valid : secretOp.valid initial input) (fp : Footprint v .p256)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp src in
theorem secret_serialize {tick t} (base : SecretAt v tick 0x101c29)
    (path : Advances (returnBoundary initial) tick initial t) (pre : Epilogue.Success.Pre initial)
    (st : Epilogue.State initial t) (ip : t.RIP = 0x101c29) : SecretAt v (tick+8) 0x101c45 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,_,words⟩ := serialize_trace pre.outside (readyToStep st.machine st.bindingsSupported)
    (programText_slice (programLoaded_codeIn st.loaded) 0x1c29 Epilogue.Success.serializeBytes (by decide) (by decide +kernel))
    (Epilogue.Success.serialize_pre pre st ip)
  have trace := words.mono fun a ha => outputBound v pre (off := 8) (len := 32) (by decide) (st.output ▸ ha)
  have swap1 : SecretAt v (tick+1) 0x101c2c := base.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have swap2 : SecretAt v (tick+2) 0x101c2f := swap1.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have swap3 : SecretAt v (tick+3) 0x101c32 := swap2.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have swap4 : SecretAt v (tick+4) 0x101c35 := swap3.step key v rc ep call machine valid fp src
    (action := .keep) (by check_register_row) (fun _ h => h)
  have save1 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 4) (by decide)
    ⟨0x101c35,4,.base 3 (.d8 8),64,.move (.reg 5)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl swap4
  have save2 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 5) (by decide)
    ⟨0x101c39,4,.base 3 (.d8 16),64,.move (.reg 13)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl save1
  have save3 := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 6) (by decide)
    ⟨0x101c3d,4,.base 3 (.d8 24),64,.move (.reg 12)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl save2
  exact RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 7) (by decide)
    ⟨0x101c41,4,.base 3 (.d8 32),64,.move (.reg 15)⟩ (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl save3

private abbrev header : ScalarStore := ⟨0x101c9b,7,.base 3 .none,64,.move (.imm 32)⟩

include v rc ep call machine valid fp src in
theorem secret_length {tick t} (base : SecretAt v tick 0x101c9b)
    (path : Advances (returnBoundary initial) tick initial t) (pre : Epilogue.Success.Pre initial)
    (st : Epilogue.State initial t) (ip : t.RIP = 0x101c9b) : SecretAt v (tick+3) 0x101c0d := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨u,three,_,next,_⟩ := Epilogue.Success.finish_store pre st ip
  have addr : header.addr t = initial.regValue .rcx := (BitVec.add_zero _).trans st.output
  have row : header.Registered table := ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl
  obtain ⟨rule,found,checked,_⟩ := row.row
  have guard : rule.ramGuard t := by
    rw [checked.bareGuard,ScalarStore.rawPre]
    refine ⟨ip,?_⟩
    rw [addr]
    have word := (Epilogue.Success.output_writable pre st).add 0 (len := 8) (by decide)
    simp only [BitVec.add_zero] at word
    exact ⟨word.low,word.mem,word.tables⟩
  have ready := readyToStep st.machine st.bindingsSupported
  have decoded : table.guardedRamWrites? t = some (header.effect t).writes := by
    simp only [BodyTable.guardedRamWrites?,ip,found,Option.bind_some,ready,guard,and_self,ite_true,checked.bareEffect]
  have trace : _root_.Crypto.StoreTrace table.guardedRamWrites? (returnBoundary initial) t 1 (fun a => frame e a.toNat) := by
    apply _root_.Crypto.StoreTrace.one decoded
    rintro a ⟨wr,mem,hit⟩
    obtain ⟨dst,onlyDst,component⟩ := header.destination t
    obtain rfl : wr = dst := (List.mem_singleton.mp mem).trans (List.mem_singleton.mp onlyDst).symm
    rw [component] at hit
    apply outputBound v pre (off := 0) (len := 8) (by decide)
    change (Component.mem (header.addr t) 8).Covers a at hit
    simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero,addr] using hit
  have stored := RegisterEffect.AtPC.moveFromTrace key v rc ep call machine valid fp src path trace (j := 0) (by decide)
    header row rfl base
  have clear : SecretAt v (tick+2) 0x101ca4 := stored.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  exact clear.guardTo key v rc ep call machine valid fp src (op := .branch .jump 5 ((0xffffff64 : BitVec 32).signExtend 64))
    (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨u,path.trans three,next⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
