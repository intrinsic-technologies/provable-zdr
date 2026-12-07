import ProvableZdr.Llama2c.Musl.Fmt.Scan.File

namespace ProvableZdr.Llama2c.ChatLoop.Decode
open X86 X86Proofs LinuxUser LinuxUserProofs
open Musl.Fmt.Scan (Piece)

/-- An aligned eight-byte load stays on the page containing its first byte.
    Permissions in the Linux model are properties of that whole page. -/
theorem alignedWord {m : KernelData} {p : BitVec 64} (byte : Readable m p 1) (aligned : Memchr.aligned p) :
    Readable m p 8 := by
  have lowBits : ∀ b : BitVec 8, b &&& 7=0 → b.toNat%8=0 := by decide +kernel
  have low := lowBits (p.setWidth 8) aligned
  rw [BitVec.toNat_setWidth] at low
  have cap := byte.1
  change p.toNat+1≤2^47 at cap
  constructor
  · change p.toNat+8≤2^47; omega
  · intro i hi
    obtain ⟨mapping,atZero,allows⟩ := byte.2 0 (by decide)
    refine ⟨mapping,?_,allows⟩
    change (Memory.space m).mapping? ((p.toNat+i)/4096)=some mapping
    change (Memory.space m).mapping? ((p.toNat+0)/4096)=some mapping at atZero
    rwa [show (p.toNat+i)/4096=(p.toNat+0)/4096 by omega]

/-- B2's string-read contract follows from a nonnull C string; B2 derives the aligned word reads
    past the terminating NUL from page-granular readability (`Musl.Fmt.readable_word`). -/
theorem scanPiece {m : KernelData} {p : BitVec 64} {bytes : List UInt8} (positive : 0<p.toNat)
    (str : CString m p bytes) : Piece m p bytes :=
  ⟨positive,str⟩

end ProvableZdr.Llama2c.ChatLoop.Decode
