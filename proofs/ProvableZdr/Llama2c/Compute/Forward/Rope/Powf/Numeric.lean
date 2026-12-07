import ProvableZdr.Llama2c.Compute.Forward.Rope.Exponents
import ProvableZdr.Llama2c.Musl.Libm.Powf

namespace ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM

/-- Load polynomial coefficients from the frozen, fixed-address ELF. -/
def rom (a : BitVec 64) (width : Nat) : BitVec width :=
  BitVec.ofNat width (elfBytes.readLE (a.toNat-0x400000) (width/8))

/-- Live numerical registers at the entry to powf block 2. -/
structure State2 where
  rax : BitVec 64
  rdi : BitVec 64
  xmm3 : BitVec 128

/-- Live numerical registers at the entry to powf block 3. -/
structure State3 where
  rax : BitVec 64
  rcx : BitVec 64
  rsi : BitVec 64
  rdi : BitVec 64
  xmm0 : BitVec 128
  xmm2 : BitVec 128
  xmm3 : BitVec 128
  xmm4 : BitVec 128
  xmm5 : BitVec 128

/-- Live numerical registers at the entry to powf block 4. -/
structure State4 where
  rdi : BitVec 64
  xmm0 : BitVec 128
  xmm1 : BitVec 128
  xmm2 : BitVec 128
  xmm3 : BitVec 128
  xmm4 : BitVec 128
  xmm5 : BitVec 128
  xmm6 : BitVec 128

/-- Live numerical registers at the entry to powf block 5. -/
structure State5 where
  rdi : BitVec 64
  xmm1 : BitVec 128
  xmm5 : BitVec 128

/-- Live numerical registers at the entry to powf block 6. -/
structure State6 where
  rax : BitVec 64
  rcx : BitVec 64
  rdx : BitVec 64
  xmm0 : BitVec 128
  xmm1 : BitVec 128
  xmm2 : BitVec 128
  xmm5 : BitVec 128

def prepareLog (s : State2) : State3 :=
  let fp₁ := cvtss2sdSpec 0x1f80 s.xmm3 (BitVec.setWidth 32 s.xmm3)
  let fp₄ := cvtsi2sSpec 32 64 0x1f80 0 ((BitVec.setWidth 32 (s.rax - 1060306944) &&& 4286578688).sshiftRight 23)
  ⟨BitVec.setWidth 64 (BitVec.setWidth 32 s.rax - (BitVec.setWidth 32 (s.rax - 1060306944) &&& 4286578688)),
   BitVec.setWidth 64 (BitVec.setWidth 32 (s.rax - 1060306944) >>> 19 &&& 15),
   0x413980,
   s.rdi,
   movsLoadSpec 64 (rom 0x413aa0 64),
   0,
   fp₁,
   fp₄,
   movsLoadSpec 64 (rom 0x4137b8 64)⟩

def logProducts (s : State3) : State4 :=
  let fp₃ := cvtss2sdSpec 0x1f80 s.xmm2 (BitVec.setWidth 32 (movdSpec 32 128 (BitVec.setWidth 32 s.rax)))
  let fp₈ := mulsSpec 64 0x1f80 fp₃ (rom (s.rcx <<< 4 + s.rsi) 64)
  let fp₁₁ := subsSpec 64 0x1f80 fp₈ (BitVec.setWidth 64 s.xmm5)
  let fp₁₆ := addsSpec 64 0x1f80 s.xmm4 (rom (s.rcx <<< 4 + s.rsi + 8) 64)
  let fp₁₇ := mulsSpec 64 0x1f80 s.xmm0 (BitVec.setWidth 64 fp₁₁)
  let fp₂₀ := mulsSpec 64 0x1f80 fp₁₁ (BitVec.setWidth 64 fp₁₁)
  let fp₂₁ := mulsSpec 64 0x1f80 fp₂₀ (BitVec.setWidth 64 fp₂₀)
  let fp₂₂ := addsSpec 64 0x1f80 fp₁₆ (BitVec.setWidth 64 fp₁₇)
  ⟨s.rdi,
   movsLoadSpec 64 (rom 0x413a80 64),
   fp₂₁,
   fp₁₁,
   s.xmm3,
   fp₂₂,
   s.xmm5,
   fp₂₀⟩

def logResult (s : State4) : State5 × Bool :=
  let fp₃ := mulsSpec 64 0x1f80 s.xmm0 (BitVec.setWidth 64 s.xmm2)
  let fp₈ := addsSpec 64 0x1f80 fp₃ (rom 0x413a88 64)
  let fp₁₁ := mulsSpec 64 0x1f80 s.xmm2 (rom 0x413a90 64)
  let fp₁₄ := addsSpec 64 0x1f80 (movsLoadSpec 64 (rom 0x413a98 64)) (BitVec.setWidth 64 fp₁₁)
  let fp₁₇ := mulsSpec 64 0x1f80 fp₁₄ (BitVec.setWidth 64 s.xmm6)
  let fp₂₀ := addsSpec 64 0x1f80 fp₁₇ (BitVec.setWidth 64 s.xmm4)
  let fp₂₁ := mulsSpec 64 0x1f80 fp₈ (BitVec.setWidth 64 s.xmm1)
  let fp₂₄ := addsSpec 64 0x1f80 fp₂₀ (BitVec.setWidth 64 fp₂₁)
  let fp₂₅ := mulsSpec 64 0x1f80 fp₂₄ (BitVec.setWidth 64 s.xmm3)
  (⟨s.rdi,
    fp₂₅,
    s.xmm5⟩,
    (!((cmpSpec (BitVec.setWidth 16 (movdSpec 64 64 fp₂₅ >>> 47)) 32958).CF || (cmpSpec (BitVec.setWidth 16 (movdSpec 64 64 fp₂₅ >>> 47)) 32958).ZF)))

def prepareExp (s : State5) : State6 :=
  let fp₃ := addsSpec 64 0x1f80 s.xmm1 (BitVec.setWidth 64 (movsLoadSpec 64 (rom 0x414800 64)))
  let fp₆ := subsSpec 64 0x1f80 fp₃ (BitVec.setWidth 64 (movsLoadSpec 64 (rom 0x414800 64)))
  let fp₇ := subsSpec 64 0x1f80 s.xmm1 (BitVec.setWidth 64 fp₆)
  ⟨(movdSpec 64 64 fp₃ + s.rdi) <<< 47,
   BitVec.setWidth 64 (BitVec.setWidth 32 (movdSpec 64 64 fp₃) &&& 31),
   0x414700,
   movsLoadSpec 64 (rom 0x414808 64),
   fp₇,
   movsLoadSpec 64 (rom 0x414818 64),
   s.xmm5⟩

def result (s : State6) : BitVec 128 :=
  let fp₇ := mulsSpec 64 0x1f80 s.xmm0 (BitVec.setWidth 64 s.xmm1)
  let fp₁₀ := mulsSpec 64 0x1f80 s.xmm2 (BitVec.setWidth 64 s.xmm1)
  let fp₁₃ := addsSpec 64 0x1f80 fp₇ (rom 0x414810 64)
  let fp₁₄ := mulsSpec 64 0x1f80 s.xmm1 (BitVec.setWidth 64 s.xmm1)
  let fp₁₇ := mulsSpec 64 0x1f80 fp₁₃ (BitVec.setWidth 64 fp₁₄)
  let fp₁₈ := addsSpec 64 0x1f80 fp₁₀ (BitVec.setWidth 64 s.xmm5)
  let fp₂₁ := addsSpec 64 0x1f80 fp₁₇ (BitVec.setWidth 64 fp₁₈)
  let fp₂₄ := mulsSpec 64 0x1f80 fp₂₁ (BitVec.setWidth 64 (movdSpec 64 128 (s.rax + rom (s.rdx + s.rcx <<< 3) 64)))
  let fp₂₅ := cvtsd2ssSpec 0x1f80 fp₂₄ (BitVec.setWidth 64 fp₂₄)
  fp₂₅

/-- Numerical projection of blocks 2–6 on a nonzero rotary exponent. The Bool is the
large-exponent branch test at the end of block 4. -/
def normalPath (j : Nat) : BitVec 32 × Bool :=
  let start : State2 := ⟨0x461c4000,0,movsLoadSpec 32 (exponentBits j)⟩
  let log := logResult (logProducts (prepareLog start))
  (movdSpec 32 32 (result (prepareExp log.1)), log.2)

end ProvableZdr.Llama2c.Compute.Forward.Rope.Powf
