import ProvableZdr.Gate.Frames

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate

/-- The two unsigned range tests index the release's read-only handler tables. -/
def lengthHandler (tag : UInt8) : Nat :=
  if 1 ≤ tag.toNat ∧ tag.toNat ≤ 6 then rodataWord (0x407000 + 8 * (tag.toNat - 1))
  else if 0x81 ≤ tag.toNat ∧ tag.toNat ≤ 0x85 then rodataWord (0x407030 + 8 * (tag.toNat - 0x81))
  else 0x4009a6

private def handlerFor : UInt8 → Nat
  | 1 => 0x400bde
  | 2 => 0x400c2e
  | 3 => 0x400c41
  | 4 => 0x400c6c
  | 6 => 0x400c1b
  | 0x81 => 0x400c09
  | 0x82 => 0x400c7b
  | 0x84 => 0x400c99
  | 0x85 => 0x400c8a
  | _ => 0x4009a6

theorem length_handler : ∀ tag : UInt8, lengthHandler tag = handlerFor tag := by decide +kernel

/-- The immediate in each fixed-size test is an unswapped little-endian
load of four network-order bytes. For DOC and WEIGHTS the register has
already been swapped. -/
private def fixed (pc : Nat) : Nat :=
  Hpke.fromBE (octets (gateText.toListFrom (pc - 0x400000) 4))

def handlerAccepts (pc : Nat) (phase : Phase) (n : Nat) : Bool :=
  match pc with
  | 0x400bde => n == fixed 0x400be2
  | 0x400c2e => n == fixed 0x400c32
  | 0x400c6c => n == fixed 0x400c70
  | 0x400c1b => n == fixed 0x400c1f
  | 0x400c7b => n == fixed 0x400c7f
  | 0x400c8a => n == fixed 0x400c8e
  | 0x400c99 => n == 0
  | 0x400c09 => n < gateText.readLE 0xc0c 4
  | 0x400c41 =>
    match phase with
    | .weights _ _ j =>
      n == (if j == gateText.readLE 0xc50 4 then gateText.readLE 0xc5a 4 else gateText.readLE 0xc55 4)
    | _ => n == fixed 0x400ca9 || n == fixed 0x400cb3
  | _ => false

private theorem immediates :
    fixed 0x400be2 = 32 ∧ fixed 0x400c32 = 1048 ∧ fixed 0x400c70 = 97 ∧
    fixed 0x400c1f = 27 ∧ fixed 0x400c7f = 13881 ∧ fixed 0x400c8e = 21 ∧
    fixed 0x400ca9 = 672016 ∧ fixed 0x400cb3 = 1048592 ∧
    gateText.readLE 0xc0c 4 = 12289 ∧ gateText.readLE 0xc50 4 = 6828 ∧
    gateText.readLE 0xc5a 4 = 672016 ∧ gateText.readLE 0xc55 4 = 1048592 := by decide +kernel

/-- Agreement on every header type and every length. This includes undefined
tags, zero-length FAIL and the shorter last WEIGHTS chunk. -/
theorem header_length (p : Phase) (tag : UInt8) (n : Nat) :
    handlerAccepts (lengthHandler tag) p n = lengthOk p tag n := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := immediates
  rw [length_handler]
  unfold handlerFor lengthOk
  split <;> simp only [handlerAccepts, a,b,c,d,e,f,g,h,i,j,k,l, frameSize]
  · cases p <;> simp [chunkSize, chunkCount, Bool.or_comm,
        show ∀ m : Nat, (m+1 == 6829) = (m == 6828) from fun m => by simp] <;> split <;> rfl
  · exact Bool.eq_iff_iff.mpr (by simp; omega)
  · rfl

end ProvableZdr.Gate.Contracts.Wire
