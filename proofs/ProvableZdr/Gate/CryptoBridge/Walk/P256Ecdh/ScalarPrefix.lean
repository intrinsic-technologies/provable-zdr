import P256.Proofs.EcdhWrapper.Scalar.Prefix
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.SelectReturn
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Nonzero

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
attribute [local instance] bodyBindings

/-- From wrapper initialization through all three shared scalar calls and the
local Choice, the checked scalar and its live save slots share one raw and paired prefix. -/
theorem ecdh_scalar_prefix {h e ret state initial args f g n m}
    (decodeRows : EcdhScalarRows) (selectRows : EcdhScalarSelectRows) (eqRows : EcdhScalarZeroRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entryPC : e.after.RIP.toNat = ecdhOp.entry) (obs : ecdhOp.observed e.after args) :
    ∃ tick u, Advances (returnBoundary initial) tick initial u ∧ Scalar.CheckedPrefix initial u args.1 ∧
      EcdhAt v tick 0x106923 := by
  obtain ⟨k,first,d,a,c,t,entry,dr,clear,ag,sr,spC,outC,path,it,spT,r14,tag,scalar,atT⟩ :=
    ecdh_decoded_selected decodeRows selectRows v rc ep call machine valid fp src entryPC obs
  have growth := Scalar.selected_grows entry dr clear ag sr
  obtain ⟨l,u,steps,iu,spU,al,value,saved,support,mu,df,loaded,grow,mx,fcw,frame,agree,atU⟩ :=
    ecdh_nonzero eqRows v rc ep call machine valid fp src atT path sr.bindingsSupported sr.machine
      sr.directionFlag sr.loaded growth it spT r14 scalar
  have run := path.trans steps
  exact ⟨_,u,run,Scalar.prefix_of_stages valid.choose_spec entry dr clear ag sr spC outC tag ⟨_,run⟩
    iu spU al value saved support mu df loaded grow mx fcw frame agree,atU⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
