import ProvableZdr.Gate.Contracts.Wire.MainStoreRun
import X86Proofs.Lift.Generated.Footprints.Call

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs X86.UserProcess

noncomputable def wrapperRetLocation : Bool → Control.Location
  | false => ⟨⟨Img.Fn.f_4000c0.fn,Img.place_f_4000c0⟩,2,5,Img.Fn.f_4000c0.b2 Img.place_f_4000c0⟩
  | true => ⟨⟨Img.Fn.f_400160.fn,Img.place_f_400160⟩,2,5,Img.Fn.f_400160.b2 Img.place_f_400160⟩

end ProvableZdr.Gate.Contracts.Wire
