import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Llama2c.Musl.Libm.Sqrt
import ProvableZdr.Llama2c.Musl.Libm.Trig
import ProvableZdr.Llama2c.Musl.Libm.Expf
import ProvableZdr.Llama2c.Musl.Libm.Floor
import ProvableZdr.Llama2c.Musl.Libm.Roundf
import ProvableZdr.Llama2c.Musl.Libm.Scalbn
import ProvableZdr.Llama2c.Musl.Libm.Sincosf
import ProvableZdr.Llama2c.Musl.Libm.Powf

namespace ProvableZdr.Llama2c.Musl.Libm
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Lookups of the actual function bodies, including libm's private tail callees. -/
structure Lookups (img : Image KernelData) (symbols : Sym → BitVec 64) : Prop where
  sqrt : img.func "sqrtf" = some (Img.Fn.sqrtf.ir (placement symbols "sqrtf"))
  floor : img.func "floor" = some (Img.Fn.floor.ir (placement symbols "floor"))
  round : img.func "roundf" = some (Img.Fn.roundf.ir (placement symbols "roundf"))
  scale : img.func "scalbn" = some (Img.Fn.scalbn.ir (placement symbols "scalbn"))
  trig : Sincosf.Lookups img (placement symbols "sincosf")
  exp : Expf.Lookups img (placement symbols "expf")
  pow : Powf.Lookups img (placement symbols "powf")

/-- The concrete specifications for the ten libm entries. -/
noncomputable def specs (img : Image KernelData) (symbols : Sym → BitVec 64) (rest : Sym → PureSpec) : Sym → PureSpec
  | "sqrtf" => ⟨scalarSpec, fun _ => 2⟩
  | "__sindf" => ⟨polynomialSpec (Sindf.coefficients (placement symbols "__sindf")), fun _ => 19⟩
  | "__cosdf" => ⟨polynomialSpec (Cosdf.coefficients (placement symbols "__cosdf")), fun _ => 17⟩
  | "expf" => ⟨Expf.spec img (placement symbols "expf"), fun _ => 42⟩
  | "floor" => ⟨Scratch.spec img.code (Floor.Reads (placement symbols "floor")) 8, fun _ => 28⟩
  | "roundf" => ⟨Scratch.spec img.code (Roundf.Reads (placement symbols "roundf")) 4, fun _ => 31⟩
  | "scalbn" => ⟨Scalbn.spec (placement symbols "scalbn"), fun _ => 60⟩
  | "__rem_pio2f" => ⟨RemPio2f.spec img.code (placement symbols "__rem_pio2f"), fun _ => 44⟩
  | "sincosf" => ⟨Sincosf.spec img.code (placement symbols "sincosf"), fun _ => 129⟩
  | "powf" => ⟨Powf.spec img (placement symbols "powf"), fun _ => 117⟩
  | s => rest s

/-- Discharges the complete libm field of FunctionContracts with the named specifications. -/
theorem contracts {img : Image KernelData} {symbols : Sym → BitVec 64} (look : Lookups img symbols) (rest : Sym → PureSpec) :
    ∀ f ∈ ["sqrtf", "__sindf", "__cosdf", "expf", "floor", "roundf", "scalbn",
      "__rem_pio2f", "sincosf", "powf"], (specs img symbols rest f).holds img f := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sqrtf_within look.sqrt
  · exact Sindf.within look.trig.sindf
  · exact Cosdf.within look.trig.cosdf
  · exact Expf.within look.exp
  · exact Floor.within look.floor
  · exact Roundf.within look.round
  · exact Scalbn.within look.scale
  · exact RemPio2f.within look.trig.rem
  · exact Sincosf.within look.trig
  · exact Powf.within look.pow

end ProvableZdr.Llama2c.Musl.Libm
