import AesGcm.Proofs.Machine.Fixslice16.Representation
import Standards.NIST.AES.Transformations
import Init.Data.UInt.Bitwise

namespace AesGcm.Proofs.Machine.Fixslice16

def fromStandard (x : Standards.NIST.AES.Block) : Block := fun j ↦ x[j.val].toBitVec

def encodeStandard (x : Standards.NIST.AES.Block) : Planes16 := encode (fromStandard x)

def xorPlanes (x y : Planes16) : Planes16 := fun p ↦ x p ^^^ y p

end AesGcm.Proofs.Machine.Fixslice16
