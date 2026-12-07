import ProvableZdr.Gate.CryptoBridge.Walk.CopySchedule
import ProvableZdr.Gate.CryptoBridge.Walk.PublicTag
import P256.Proofs.PublicKeyWrapper.Finish.Copy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

/-- The first 73 output bytes are the eight-byte length and the uncompressed SEC1 key. -/
theorem publicOutputInside {e initial input} {a : Nat} (v : EntryView e.after initial)
    (valid : publicOp.valid initial input) (size : (Keys.publicKeyOfSecret #[input]).size = 65)
    (hit : (registerRegion initial .rcx 73).Contains a) : p256Owned .publicKey e a := by
  apply Or.inl
  change (e.after.regValue .rcx).toNat ≤ a ∧ a < (e.after.regValue .rcx).toNat + (e.after.regValue .r8).toNat
  rw [← v.registers .rcx,← v.registers .r8]
  change (initial.regValue .rcx).toNat ≤ a ∧ a < (initial.regValue .rcx).toNat + 73 at hit
  have cap := (Finish.pre_of_call valid.choose_spec size).capacity
  omega

theorem publicOutputCopy (point : PublicPointRows) (serializer : SerializerRows)
    {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ j u, Advances (returnBoundary initial) j initial u ∧ Finish.Copied initial u input ∧ PublicAt v j 0x10202b := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have stack := stackOfValid .publicKey valid
  have outside := outer_boundary raw machine.2 machine.1
  obtain ⟨j,s,start,path,serialized,st,ip,di,si,dx,len,mem,base⟩ :=
    publicTag point serializer v rc ep call entry machine valid obs fp src
  obtain ⟨c,u,copy,post⟩ := Finish.copy_correct_traced raw st outside ip si di dx len
    (by rw [mem]; exact serialized.bytes)
  have setup : PublicAt v (j+1) 0x11c930 := by
    apply base.advance src
    intro r p k here i
    have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
    subst r
    have addr : pushAddr s = stackPtr initial - 352 := by rw [pushAddr,st.rsp,BitVec.sub_sub]; rfl
    have write := writable_of_grow (stack_sub_writable8 stack (offset := 352)
      (fun a hit tab => call_stack_avoids raw a hit (.inr tab)) (by decide) (by decide)) st.allocated
    have data : DataWritable s (pushAddr s) 8 := by rw [addr]; exact ⟨write.low,write.mem,write.tables⟩
    obtain ⟨row,word,_⟩ := IndirectCall.p256_checked (s := ⟨0x102025,0x1024cd,0x11c930⟩) (by decide)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,ready,target,_⟩ := IndirectCall.reached key v rc ep call machine valid fp src here row
      (cur.fullCPU.rip.symm.trans ip) word (base.paired.2 here) data (fun a hit => by
        rw [addr] at hit
        exact stackBytesInsideEntry (im := .p256) .publicKey v stack (offset := 352) (bytes := 8) (by decide) (by decide) hit) i
    exact ⟨t,q,u,owned,ready,target⟩
  have atC := path.trans copy.enter
  have reads := stackArgumentCovers (off := 344) (bytes := 65) .publicKey v rc ep call stack fp src copy.source
    (by decide) (by decide)
  have atRet := copySchedulePrefix (w := .publicKey) rfl v rc ep call machine valid fp src atC setup copy.valid copy.schedule
    (fun n hn => by
      have h := reads ⟨n,hn⟩
      simpa only [registerRegion,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using h)
    (fun n hn => by
      apply publicOutputInside v valid serialized.bytes.1
      rw [copy.destination]
      change (initial.regValue .rcx).toNat ≤ _ ∧ _ < (initial.regValue .rcx).toNat + 73
      have bound : (initial.regValue .rcx).toNat + 73 < 2^32 := (Finish.pre_of_call raw serialized.bytes.1).outputBounded
      have off : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
      have plus : ((initial.regValue .rcx)+8).toNat = (initial.regValue .rcx).toNat+8 :=
        BitVec.toNat_add_of_lt (by change _ + 8 < 2^64; omega)
      rw [BitVec.toNat_add_of_lt (by rw [plus,off]; omega),plus,off]
      omega)
  obtain ⟨top,atTop,topState,_⟩ := copy.schedule.retAt
  have returned := RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src atC (by omega)
    copy.valid.stack (fun a hit => nestedStackInsideEntry .publicKey v stack copy.state.rsp (by decide) (by decide) hit) atRet
    (depth := 0) (target := 0x10202b) ⟨_,rfl,rfl⟩ (fun here => by
      have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (atC.trans atTop)))
      rw [same]
      exact ⟨by simpa using topState.stackPtr_eq,
        (topState.stackTop_eq copy.valid (Nat.le_refl _)).trans copy.returnWord⟩) (by decide) (by decide)
  simp only [Finish.copyRetTick,Finish.copyWords,Finish.copyTail,Nat.add_assoc] at returned
  exact ⟨j+1+(Finish.copyRetTick c+1),u,atC.trans copy.returned,post,by
    simp only [Finish.copyRetTick,Finish.copyWords,Finish.copyTail,Nat.add_assoc]
    exact returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
