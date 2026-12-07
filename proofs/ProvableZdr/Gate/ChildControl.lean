import ProvableZdr.Gate.ChildPath
import ProvableZdr.Gate.Img.Fn.f_4011a0
import ProvableZdr.Gate.Img.Link

namespace ProvableZdr.Gate.ChildControl
open X86Proofs X86Proofs.CFG X86Proofs.VM
namespace Phase
export Img.Fn.f_4011a0 (block_0x404444 block_0x405db1)
end Phase

noncomputable def atBlock (b : Nat) : Option Transfer := do
  transfer (← (Img.Fn.f_4011a0.ir Img.place_f_4011a0).blocks b)

end ProvableZdr.Gate.ChildControl
