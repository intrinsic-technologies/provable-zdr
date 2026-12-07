import P256.Proofs.EcdhWrapper.Scalar.Payload
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.ScalarPrefix

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.EcdhWrapper
open P256.Proofs.EcdhWrapper.Scalar P256.Proofs.Program.ScalarFrame P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

/-- Save and copy the accepted scalar, including the combined validity CALL and branch. -/
theorem ecdh_scalar_payload {h e ret state initial args f g n m tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : EcdhAt v tick 0x106923 live) (path : Advances (returnBoundary initial) tick initial s)
    (checked : CheckedPrefix initial s args.1) :
    ∃ t, Advances (returnBoundary initial) 26 s t ∧ ReadyToStep t ∧
      ProgramLoaded t ∧ t.RIP = 0x1069b6 ∧ stackPtr t = stackPtr initial-504 ∧
      Nat256At t (stackPtr initial-160) (Arith.uint args.1) ∧
      MemoryWriteFrame initial t (wrapperRegions ecdhDiffieHellman initial) ∧
      AgreesExcept (payloadClobbers initial) s t ∧ EcdhAt v (tick+26) 0x1069b6 := by
  have raw := valid.choose_spec
  have outside := outer_boundary raw machine.2 machine.1
  obtain ⟨a,ra,readyA,ea,valueA⟩ := first_copy_exact raw outside (readyToStep checked.machine checked.bindingsSupported)
    checked.loaded checked.allocated checked.rip checked.rsp checked.scalar
  have ga := first_copy_agrees checked.rsp ea
  have frameA := memoryWriteFrame_trans checked.frame (ga.memoryWriteFrame (payload_writes raw.stackAvailable.1))
  have spA : stackPtr a = stackPtr initial-504 :=
    (ea.agrees.read (n := 64) (r := 4) (by simp [FirstCopy.effect,Effect.components])).trans checked.rsp
  have alA : (a.regValue .rax).setWidth 8 = 1 :=
    (congrArg (BitVec.setWidth 8)
      (ea.agrees.read (n := 64) (r := 0) (by simp [FirstCopy.effect,Effect.components]))).trans checked.nonzero
  have bplA : (a.regValue .rbp).setWidth 8 = 1 :=
    (congrArg (BitVec.setWidth 8)
      (ea.agrees.read (n := 64) (r := 5) (by simp [FirstCopy.effect,Effect.components]))).trans checked.valid
  have ldA := wrapper_frame_loaded raw raw.programLoaded frameA
  obtain ⟨c,two,rdC,ripC,bitC,agC⟩ := validity_arguments outside readyA ldA ea.rip alA bplA
  have spanC : AgreesExcept (payloadClobbers initial) s c := (ga.trans agC).mono (by simp [payloadClobbers,Nonzero.clobbers])
  have frameC := memoryWriteFrame_trans checked.frame (spanC.memoryWriteFrame (payload_writes raw.stackAvailable.1))
  have spC : stackPtr c = stackPtr initial-504 := (agC.read (n := 64) (r := 4) (by simp)).trans spA
  have rowsC := ecdh_save_scalar v rc ep call machine valid fp src base path checked.rip checked.rsp
  have toC := (path.trans ra).trans two
  obtain ⟨b,eight,readyB,ripB,back,gb,endB⟩ := ecdh_scalar_valid_branch v rc ep call machine valid fp src rowsC
    toC rdC (wrapper_frame_loaded raw raw.programLoaded frameC) (fun a ha => spanC.grow a (checked.allocated a ha))
    ripC spC bitC
  have rspB := back.trans spC
  have ab : AgreesExcept (Nonzero.clobbers initial) a b := (agC.trans gb).mono (by simp [Nonzero.clobbers])
  have totalB : AgreesExcept (payloadClobbers initial) s b := (ga.trans ab).mono (by simp [payloadClobbers,Nonzero.clobbers])
  have frameB := memoryWriteFrame_trans checked.frame (totalB.memoryWriteFrame (payload_writes raw.stackAvailable.1))
  have valueB := validity_scalar raw.stackAvailable.1 ab valueA
  obtain ⟨t,rt,readyT,et,valueT⟩ := second_copy_exact raw outside readyB
    (wrapper_frame_loaded raw raw.programLoaded frameB) (fun z hz => totalB.grow z (checked.allocated z hz)) ripB rspB valueB
  have gt := second_copy_agrees rspB et
  have total : AgreesExcept (payloadClobbers initial) s t := (totalB.trans gt).mono (by simp)
  have frameT := memoryWriteFrame_trans checked.frame (total.memoryWriteFrame (payload_writes raw.stackAvailable.1))
  have rows := ecdh_copy_scalar v rc ep call machine valid fp src endB (toC.trans eight) ripB rspB
  refine ⟨t,((ra.trans two).trans eight).trans rt,readyT,wrapper_frame_loaded raw raw.programLoaded frameT,
    et.rip,?_,valueT,frameT,total,rows⟩
  exact ((Copy32.frame et).read (n := 64) (r := 4) (by simp [Copy32.components])).trans rspB

end ProvableZdr.Gate.CryptoBridge.P256Body
