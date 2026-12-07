import ProvableZdr.Gate.CryptoBridge.Walk.SecretZeroBranch
import ProvableZdr.Gate.CryptoBridge.Walk.SecretSerialize
import ProvableZdr.Gate.CryptoBridge.Walk.SecretScrub
import P256.Proofs.SecretKeyWrapper.Accepted

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Proofs.SecretKeyWrapper
attribute [local instance] bodyBindings

/-- For a valid nonzero scalar, serialize the four words and the length,
clear the eight words in the stack scrub block, restore SysV registers and return. -/
theorem secret_success_return {h e ret state initial input}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (entry : e.after.RIP.toNat = secretOp.entry) (machine : MachineReady initial)
    (valid : secretOp.valid initial input) (obs : secretOp.observed e.after input) (fp : Footprint v .p256)
    (range : Arith.uint input < Operations.domain.n) (nonzero : Arith.uint input ≠ 0) :
    SecretReturned v 416 := by
  have key : (operation .secretKey).2.image ≠ .aesGcm := by decide
  obtain ⟨_,_,run⟩ := Proof.Crypto.secretKeyFromBytes.1 initial input machine valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .secretKey input key v rc ep call machine valid fp run
  obtain ⟨t,path,stage,ip,base,limb0,limb1,limb2,limb3⟩ := secret_zero_branch v rc ep call entry machine valid obs fp range
  simp only [nonzero,ite_false] at ip base
  have model : Keys.secretFromBytes #[input] = some (Keys.octets32 (Arith.uint input)) := by
    rw [P256.Proofs.SecretKeyFromBytes.secretFromBytes_eq]
    simp [obs.2,Nat.pos_of_ne_zero nonzero,range]
  have pre := success_pre machine.1 machine.2 valid.choose_spec model
  obtain ⟨b,two,sb,ipB,fb⟩ := Epilogue.Success.capacity_payload pre (Epilogue.State.of_inline stage.toInlineState) ip
  have toB := path.trans two
  have cmp : SecretAt v 384 0x101c23 := base.step key v rc ep call machine valid fp src
    (action := .write (fun _ => True)) (by check_register_row) (fun _ _ => trivial)
  have size : SecretAt v 385 0x101c29 := cmp.guardTo key v rc ep call machine valid fp src
    (op := .branch (.conditional 6) 6 0xbf) (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl) ⟨b,toB,ipB⟩
  obtain ⟨c,eight,sc,ipC,_⟩ := Epilogue.Success.serialize_run_exact pre sb ipB
    ((fb.read (n:=64) (r:=15) (by simp)).trans limb0) ((fb.read (n:=64) (r:=12) (by simp)).trans limb1)
    ((fb.read (n:=64) (r:=13) (by simp)).trans limb2) ((fb.read (n:=64) (r:=5) (by simp)).trans limb3)
  have payload := secret_serialize v rc ep call machine valid fp src size toB pre sb ipB
  have toC := toB.trans eight
  obtain ⟨z,twelve,sz,ipZ,_⟩ := Epilogue.Success.zeroize_run_exact pre sc ipC
  have scrub := secret_scrub v rc ep call machine valid fp src payload toC sc ipC
  have toZ := toC.trans twelve
  obtain ⟨g,three,sg,ipG,_⟩ := Epilogue.Success.finish_store pre sz ipZ
  have length := secret_length v rc ep call machine valid fp src scrub toZ pre sz ipZ
  exact secret_restore v rc ep call machine valid fp src length (toZ.trans three) sg ipG

/-- All reached rows of the measured secret-key wrapper, for rejected, zero
and accepted inputs, through their respective first returns. -/
theorem secretKeyRows : KeyRowsFor .secretKey table := by
  apply KeyRowsFor.ofReturnPrefix (w := .secretKey) (by decide)
  intro input h e ret state initial v rc ep call entry _ obs machine valid fp
  by_cases range : Arith.uint input < Operations.domain.n
  · by_cases zero : Arith.uint input = 0
    · obtain ⟨final,run,rows⟩ := secret_zero_return v rc ep call entry machine valid obs fp zero
      exact ⟨392,final,GuardOp.live,run,rows⟩
    · obtain ⟨final,run,rows⟩ := secret_success_return v rc ep call entry machine valid obs fp range zero
      exact ⟨416,final,GuardOp.live,run,rows⟩
  · obtain ⟨final,run,rows⟩ := secret_out_of_range_return v rc ep call entry machine valid obs fp (Nat.le_of_not_lt range)
    exact ⟨323,final,GuardOp.live,run,rows⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
