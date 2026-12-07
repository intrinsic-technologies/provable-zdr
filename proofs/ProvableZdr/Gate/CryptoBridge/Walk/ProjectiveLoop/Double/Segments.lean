import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Page00
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Page01
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Page02
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Page03
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Page04
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Double.Segments.Page05

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Double Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

theorem spanRows {off n stop} (mem : (off,n,stop) ∈ bodySpans) : SpanRows off n stop := by
  simp only [bodySpans,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact span_105dc3
  · exact span_105e21
  · exact span_105e34
  · exact span_105e92
  · exact span_105ea2
  · exact span_105f29
  · exact span_105f75
  · exact span_105f85
  · exact span_105fd1
  · exact span_106053
  · exact span_10609f
  · exact span_1060eb
  · exact span_1060fe
  · exact span_106113
  · exact span_10615f
  · exact span_1061ae
  · exact span_106224
  · exact span_10623a
  · exact span_10624a
  · exact span_106296
  · exact span_1062a8
  · exact span_1062e8
  · exact span_1062fe
  · exact span_106347
  · exact span_10635a
  · exact span_1063b9
  · exact span_1063cc
  · exact span_106415
  · exact span_10642d
  · exact span_106445
  · exact span_106455
  · exact span_106462

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.DoubleWalk
