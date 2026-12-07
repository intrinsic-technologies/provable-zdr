import P256.Proofs.EcdhWrapper.Computed
import P256.Proofs.EcdhWrapper.Finish

set_option autoImplicit false

namespace P256.Proofs.EcdhWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem ecdh_success_of_raw [bindings : Bindings]
    (raw : ∀ (s : RamState) (boundary : ReturnBoundary) (bytes : ByteArray),
      Sec1.AffineDecodePre s boundary bytes → ∃ t, CalleeResult s t boundary 80 3360 ∧
        Sec1.AffineResultAt t (s.regValue .rdi) (Points.decodePoint bytes))
    {initial : RamState} {secret peer : ByteArray}
    (hBindings : MachineRamUnitStrideDecodable bindings initial)
    (hMachine : SupportedIntegerMachineState bindings.processor initial)
    (hCall : ValidCall ecdhDiffieHellman initial [secret,peer]) :
    Gate.Success ecdhDiffieHellman initial [secret,peer] (P256.Spec.Ecdh.diffieHellman #[secret,peer]) 32 := by
  obtain ⟨slices,call⟩ := hCall
  obtain ⟨s,⟨n,run⟩,hb,hm,df,loaded,grow,rip,rsp,data,frame,saved,ret,out,cap,_,_⟩ :=
    computed_of_raw raw hBindings hMachine call
  exact Finish.correct hBindings hMachine call run hb hm df loaded grow rip rsp data frame saved ret out cap

end P256.Proofs.EcdhWrapper
