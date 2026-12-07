import ProvableZdr.Llama2c.Musl.Fmt.Print.DigitLast

namespace ProvableZdr.Llama2c.Musl.Fmt.Print
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Scan Stdio.Formats

/-- The decimal loop writes an empty span for zero. Padding supplies its byte. -/
def digits (n : Nat) : List UInt8 := if n=0 then [] else ascii (toString n)

theorem digitsLarge {n : Nat} (large : 10≤n) : digits n = digits (n/10) ++ [digit (n%10)] := by
  simp only [digits,ite_eq_right (by omega : n≠0),ite_eq_right (by omega : n/10≠0)]
  exact asciiQuotRem large

/-- Memory after prepending digit bytes in least-significant-first order. -/
def prependDigits (m : KernelData) (p : BitVec 64) : List UInt8 → KernelData
  | [] => m
  | b::rest => prependDigits (memStore m (p-1#64) b.toBitVec) (p-1#64) rest

def DigitRoom (m : KernelData) (p : BitVec 64) (l : Nat) : Prop :=
  ∀ j, 0<j → j≤l → Writable code m (p-u64 j) 1

private theorem roomBelow {m p l} (room : DigitRoom m p (l+1)) (val : BitVec 8) :
    DigitRoom (memStore m (p-1#64) val) (p-1#64) l := by
  intro j pos le
  have wr := room (j+1) (by omega) (by omega)
  have addr : p-1#64-u64 j = p-u64 (j+1) := by unfold u64; rw [BitVec.ofNat_add]; bv_omega
  rw [addr]; exact (KeptBytes.store ..).writable wr

/-- Blocks 145 through 148 render every signed-int magnitude. RCX holds the
current quotient, RSI the reciprocal, and R14 the end of the remaining space. -/
theorem digitLoop (n : Nat) {v m p} (fits : n≤2^31) (src : v[1].get 64=u64 n)
    (mul : v[6].get 64=reciprocal) (ptr : v[14].get 64=p) (room : DigitRoom m p (digits n).length) :
    Walk (48+32*(digits n).length) (block 146 Fn.printf_core.b146 v m) 149 Fn.printf_core.b149
      (fun w m' => DigitRegs v w ∧ w[14].get 64=p-u64 (digits n).length ∧
        m'=prependDigits m p (digits n).reverse) := by
  by_cases small : n<10
  · by_cases z : n=0
    · subst n
      obtain ⟨w,k,go,kept,h,end_⟩ := digitZero (m:=m) src
      subst k
      refine ⟨w,m,go.mono (by change 32≤48; decide),kept,?_,rfl⟩
      rw [end_,ptr]; simp [digits,u64]
    · have repr : digits n=[digit n] := by rw [digits,ite_eq_right z,asciiDigit small]
      rw [repr] at room ⊢
      obtain ⟨w,_,go,kept,end_,rfl⟩ := digitLast small (by omega) src ptr (room 1 (by decide) (by change 1≤1; decide))
      exact ⟨w,_,go.mono (by change 48≤80; decide),kept,end_,rfl⟩
  · have large : 10≤n := by omega
    have repr := digitsLarge large
    have len : (digits n).length=(digits (n/10)).length+1 := by simp only [repr,List.length_append,List.length_singleton]
    rw [len] at room
    obtain ⟨a,_,go,k₁,q,p₁,rfl⟩ := digitStep fits large src mul ptr (room 1 (by decide) (by omega))
    obtain ⟨w,m',tail,k₂,end_,stores⟩ := digitLoop (n/10) (by omega) q (k₁.reciprocal ▸ mul) p₁ (roomBelow room _)
    refine ⟨w,m',(go.trans tail).mono (by rw [len]; omega),k₁.trans k₂,?_,?_⟩
    · rw [end_,len]; unfold u64; rw [BitVec.ofNat_add]; bv_omega
    · rw [repr,List.reverse_append,List.reverse_singleton]; exact stores
termination_by n

end ProvableZdr.Llama2c.Musl.Fmt.Print
