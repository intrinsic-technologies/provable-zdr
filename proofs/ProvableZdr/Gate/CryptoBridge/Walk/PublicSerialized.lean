import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointCall
import P256.Proofs.PublicKeyWrapper.Compute.Serialize
import P256.Proofs.PublicKeyWrapper.Model

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.Program P256.Proofs.PublicKeyWrapper
attribute [local instance] bodyBindings

/-- Pair the wrapper's argument moves and CALL to the common SEC1 serializer.
The serialized bytes and the physical prefix are for the same returned state. -/
theorem publicSerialized (point : PublicPointRows) (serializer : SerializerRows)
    {h e ret state initial input f g n m}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .p256 e ret) (entry : e.after.RIP.toNat = publicOp.entry) (machine : MachineReady initial)
    (valid : publicOp.valid initial input) (obs : publicOp.observed e.after input) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after) :
    ∃ j t, Advances (returnBoundary initial) j initial t ∧ Serialized initial t input ∧
      P256At (w := .publicKey) rfl v j 0x101fbe (fun _ => False) := by
  have key : (operation .publicKey).2.image ≠ .aesGcm := by decide
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  have stack := stackOfValid .publicKey valid
  obtain ⟨j,a,path,st,ip,saved,affine,base⟩ := publicAfterPoint point v rc ep call entry machine valid obs fp src
  obtain ⟨x,three,stX,ipX,srcX,dstX,rdxX,pointX⟩ := Compute.prepare_serializer_exact raw st outside ip saved affine
  have di : P256At (w := .publicKey) rfl v (j+1) 0x101fb4 (fun _ => False) :=
    base.step key v rc ep call machine valid fp src (action := .keep) (by check_register_row) (fun _ h => h)
  have si : P256At (w := .publicKey) rfl v (j+2) 0x101fb7 (fun _ => False) :=
    di.step key v rc ep call machine valid fp src (action := .keep) (by check_register_row) (fun _ h => h)
  have dx : PublicAt v (j+3) 0x101fb9 := si.step key v rc ep call machine valid fp src
    (action := .write GuardOp.live) (by check_register_row) (fun _ h => h)
  obtain ⟨c,one,stC,source,dest,word,pre,affineC,format⟩ := Compute.serialize_entry raw stX outside ipX srcX dstX rdxX pointX
  have toX := path.trans three
  have location : StackPush.Located table _ _ _ _ _ _ (j+3) GuardOp.live 0x101fb9 344 :=
    ⟨dx.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans toX))
      rw [eq]
      exact ⟨ipX,stX.rsp⟩⟩
  have pushed := location.push key v rc ep call machine valid fp src (target := 0x110d70) (value := .imm 0x101fbe)
    (StackPush.register rfl rfl rfl) (fun a hit tab => call_stack_avoids raw a hit (.inr tab)) (by decide) (by decide)
  have atCall : PublicAt v (j+4) 0x110d70 := ⟨pushed.paired,fun here => (pushed.position here).1⟩
  let pt := Points.mul (Arith.uint input) Operations.domain.G
  have reads := stackArgumentCovers (bytes := 72) (off := 120) .publicKey v rc ep call stack fp src source
    (by decide) (by decide)
  have toC := toX.trans one
  obtain ⟨count,t,run,result,post,after⟩ := serializer pt .publicKey rfl input v rc ep call machine
    valid fp src toC (nestedEntry atCall) ⟨pre,affineC,format⟩
    (by intro r hr; rw [List.mem_singleton.mp hr]; exact reads)
    (by intro a hit; rcases hit with out | temp
        · exact stackArgumentInside (off := 344) .publicKey v call stack dest (by decide) (by decide) out
        · exact nestedStackInsideEntry .publicKey v stack stC.rsp (by decide) (by decide) temp)
  rw [word] at after
  obtain ⟨_,positive,bound⟩ := (arguments_iff input).mp raw.argumentsValid
  have bytes : (MemoryRegion.mk (stackPtr initial-344).toNat 65).HasBytes t.external
      (P256.Proofs.Sec1Serialize.encodedPoint pt) := by simpa only [registerRegion,dest] using post.2
  exact ⟨j+4+count,t,toC.trans run,
    ⟨stC.after_callee raw result dest (by decide) (by decide) (by decide) (by decide),
      result.rip.trans word,(P256.Proofs.PublicPoint.publicKeyOfSecret_encoding input positive bound) ▸ bytes⟩,after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
