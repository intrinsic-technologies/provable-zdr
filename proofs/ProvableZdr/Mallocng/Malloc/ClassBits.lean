import ProvableZdr.Mallocng.Malloc.ClassEntry
import ProvableZdr.Mallocng.AllocSlot.Tables

namespace ProvableZdr.Mallocng.Malloc
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word StepsLe)
set_option maxRecDepth 16000

def classPrefix (u : Nat) : BitVec 32 :=
  let n := (BitVec.ofNat 64 u + 1).setWidth 32
  let a := n >>> 2 ||| n >>> 1
  a ||| a >>> 2

def classHash (a b : BitVec 32) : BitVec 64 :=
  let p := a ||| b
  let q := p ||| p >>> 8
  (((~~~q &&& (q.setWidth 64 + 1).setWidth 32) * 124511785) >>> 27).setWidth 64

/-- The frozen de Bruijn table returns the logarithm of the size in units.
The quotient and remainder split the finite check into shallow loops. -/
theorem classHash_value (u : Nat) (small : u < 8191) :
    let p := classPrefix u
    let i := classHash p (p >>> 4)
    i.toNat < 32 ∧ ((BitVec.ofNat 8 (debruijn32.getD i.toNat 0)).signExtend 32).setWidth 64 =
      BitVec.ofNat 64 (u+1).log2 := by
  have table : ∀ hi, hi < 128 → ∀ lo, lo < 64 →
      let k := 64 * hi + lo
      let p := classPrefix k
      let i := classHash p (p >>> 4)
      i.toNat < 32 ∧ ((BitVec.ofNat 8 (debruijn32.getD i.toNat 0)).signExtend 32).setWidth 64 =
        BitVec.ofNat 64 (k+1).log2 := by decide +kernel
  exact (show 64 * (u/64) + u%64 = u by omega) ▸ table (u/64) (by omega) (u%64) (by omega)

end ProvableZdr.Mallocng.Malloc
