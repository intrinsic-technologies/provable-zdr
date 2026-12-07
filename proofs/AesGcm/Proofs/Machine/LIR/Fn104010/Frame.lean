import AesGcm.Proofs.Machine.Instructions.Memory16
import AesGcm.Proofs.Machine.Instructions.HighByteStore
import AesGcm.Proofs.Machine.LIR.Program
import AesGcm.Proofs.CFG.Refine.Contract
import AesGcm.Proofs.CFG.Refine.Lemma.SysVEntry

namespace AesGcm.Proofs.Machine.LIR

open AesGcm.Proofs.Machine.Instructions
open X86 X86.Machine X86.UserProcess _root_.AesGcm.CFG AesGcm.CFG.CFG AesGcm.CFG.Lift _root_.X86Proofs

namespace Fn104010

def frameInfo : Refine.FrameInfo where
  entry := 0x30004010
  frameBytes := 0x8
  stackBytes := some 0x90
  slots := []
  preserved := [3, 5, 12, 13, 14, 15]
  fpPreserved := [39, 50, 51]
  clobbers := [1, 6, 9, 10]
  callSlots := [(0x31001210, 0x30003880), (0x31001230, 0x30001230)]

section Contract

variable {UOp : Nat → Type} {ULabel UValue UStore : Type} {usig : ULabel → Nat} {results : Nat}
  {P : Program UOp ULabel usig results} {D : Dialect UOp UValue UStore} {Ctx : Type}

end Contract

end Fn104010

end AesGcm.Proofs.Machine.LIR
