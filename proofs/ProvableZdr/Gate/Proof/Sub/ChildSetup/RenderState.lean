import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderPrefix
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderHistory

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs

abbrev word (n : Nat) := BitVec.ofNat 64 n
abbrev lengthAt (req : ByteArray) (off : Nat) := (promptField req off).size
abbrev rotated (req : ByteArray) (off : Nat) := (rawFieldLength req off).rotateLeft 8
abbrev byteWord (b : UInt8) := b.toBitVec.setWidth 64
abbrev afterLF (b : UInt8) := if b == 10 then (32 : UInt8) else b
abbrev zero (s : KernelState) := (StatusFlags.ofRFLAGS s.RFLAGS).ZF
abbrev carry (s : KernelState) := (StatusFlags.ofRFLAGS s.RFLAGS).CF

inductive Fact where
  | reg (r : Syntax.Reg) (v : BitVec 64)
  | zf (flag : Bool)
  | cf (flag : Bool)

def satisfies (s : KernelState) : List Fact → Prop
  | [] => True
  | .reg r v :: t => s.regValue r = v ∧ satisfies s t
  | .zf f :: t => zero s = f ∧ satisfies s t
  | .cf f :: t => carry s = f ∧ satisfies s t

structure Point where
  count : Nat
  guard : Prop
  facts : List Fact

/-- The loop index counts the bytes already copied at the loop head. Inside the unrolled
body the second byte is at j+1. Count refers to bytes already stored at the source PC. -/
def point (pc : Nat) (req : ByteArray) (j : Nat) : Point :=
  let a := lengthAt req 0
  let b := lengthAt req 512
  let start := a+1
  let ax := Fact.reg .rax
  let cx := Fact.reg .rcx
  let dx := Fact.reg .rdx
  let si := Fact.reg .rsi
  let di := Fact.reg .rdi
  let r8 := Fact.reg .r8
  let r9 := Fact.reg .r9
  let r10 := Fact.reg .r10
  let r13 := Fact.reg .r13
  let raw := (rawFieldLength req 0).setWidth 64
  let rot := (rotated req 0).setWidth 64
  let cf := Fact.cf (decide ((rotated req 0).toNat < 510))
  let first := [ax 510,dx 0x4510ca,si (word (0x4510ca+a)),di 32,cx (word j)]
  let c0 := req[2+j]!
  let c1 := req[2+(j+1)]!
  let at0 := r8 (word (0x4510ca+j))
  let at1 := r8 (word (0x4510ca+(j+1)))
  let main := [ax 510,r13 (word a)]
  let secondBase := r13 (word start)
  let rawB := (rawFieldLength req 512).setWidth 64
  let rotB := (rotated req 512).setWidth 64
  let smallB := Fact.cf (decide ((rotated req 512).toNat < 510))
  let second := [ax (word b),dx 32,cx (word j),r13 (word (start+j))]
  let c := req[514+j]!
  match pc with
  | 0x402c68 => ⟨0,True,[]⟩
  | 0x402c6f => ⟨0,True,[dx raw]⟩
  | 0x402c71 => ⟨0,True,[dx raw,si raw]⟩
  | 0x402c75 => ⟨0,True,[dx raw,si rot]⟩
  | 0x402c78 => ⟨0,True,[dx raw,si rot,ax rot]⟩
  | 0x402c7d => ⟨0,True,[dx raw,si rot,cf]⟩
  | 0x402c82 => ⟨0,True,[dx raw,si rot,ax 510,cf]⟩
  | 0x402c87 => ⟨0,True,[dx raw,si rot,ax 510,cx 510,cf]⟩
  | 0x402c8a => ⟨0,True,[dx raw,ax 510,cx (word a)]⟩
  | 0x402c8d => ⟨0,True,[ax 510,cx (word a),.zf (a == 0)]⟩
  | 0x402c93 | 0x402c96 => ⟨0,0 < a,[ax 510,cx (word a)]⟩
  | 0x402c9d => ⟨0,0 < a,[ax 510,cx (word a),dx 0x4510ca]⟩
  | 0x402ca1 => ⟨0,0 < a,[ax 510,dx 0x4510ca,si (word (0x44e040+a))]⟩
  | 0x402ca8 => ⟨0,0 < a,[ax 510,dx 0x4510ca,si (word (0x4510ca+a))]⟩
  | 0x402caa => ⟨0,0 < a,[ax 510,dx 0x4510ca,si (word (0x4510ca+a)),cx 0]⟩
  | 0x402caf => ⟨0,0 < a,[ax 510,dx 0x4510ca,si (word (0x4510ca+a)),di 32,cx 0]⟩
  | 0x402cb0 | 0x402cb7 | 0x402cbd => ⟨j,j < a,first⟩
  | 0x402cc1 => ⟨j,j < a,at0 :: first⟩
  | 0x402cc5 => ⟨j,j < a,r9 (byteWord c0) :: at0 :: first⟩
  | 0x402cc8 => ⟨j,j < a,r10 (byteWord c0) :: r9 (byteWord c0) :: at0 :: first⟩
  | 0x402ccc => ⟨j,j < a,.zf (c0 == 10) :: r10 (byteWord c0) :: r9 (byteWord c0) :: at0 :: first⟩
  | 0x402cd0 => ⟨j,j < a,r10 (byteWord c0) :: r9 (byteWord (afterLF c0)) :: at0 :: first⟩
  | 0x402cd3 => ⟨j,j < a,.zf (c0 == 0) :: r9 (byteWord (afterLF c0)) :: at0 :: first⟩
  | 0x402cd7 => ⟨j,j < a,r9 (byteWord (formatByte c0)) :: at0 :: first⟩
  | 0x402cdf => ⟨j+1,j < a,at0 :: first⟩
  | 0x402ce2 => ⟨j+1,j < a,at1 :: first⟩
  | 0x402ce5 => ⟨j+1,j < a,.zf (j+1 == a) :: at1 :: first⟩
  | 0x402ceb => ⟨j+1,j+1 < a,at1 :: first⟩
  | 0x402cef => ⟨j+1,j+1 < a,r9 (byteWord c1) :: at1 :: first⟩
  | 0x402cf2 => ⟨j+1,j+1 < a,r10 (byteWord c1) :: r9 (byteWord c1) :: at1 :: first⟩
  | 0x402cf6 => ⟨j+1,j+1 < a,.zf (c1 == 10) :: r10 (byteWord c1) :: r9 (byteWord c1) :: at1 :: first⟩
  | 0x402cfa => ⟨j+1,j+1 < a,r10 (byteWord c1) :: r9 (byteWord (afterLF c1)) :: at1 :: first⟩
  | 0x402cfd => ⟨j+1,j+1 < a,.zf (c1 == 0) :: r9 (byteWord (afterLF c1)) :: at1 :: first⟩
  | 0x402d01 => ⟨j+1,j+1 < a,r9 (byteWord (formatByte c1)) :: at1 :: first⟩
  | 0x402d09 => ⟨j+2,j+1 < a,at1 :: first⟩
  | 0x402d0d => ⟨j+2,j+1 < a,at1 :: [ax 510,dx 0x4510ca,si (word (0x4510ca+a)),di 32,cx (word (j+2))]⟩
  | 0x402d10 => ⟨j,j ≤ a,at0 :: first⟩
  | 0x402d13 => ⟨j,j ≤ a,.zf (j == a) :: first⟩
  | 0x402d15 => ⟨a,True,[ax 510,cx (word a)]⟩
  | 0x402d18 | 0x402d1b | 0x4032cb | 0x4032d2 | 0x4032d8 => ⟨a,True,main⟩
  | 0x4032c7 => ⟨j+1,j+1=a,[ax 510,cx (word j)]⟩
  | 0x4032e1 => ⟨start,True,main⟩
  | 0x4032e4 => ⟨start,True,[ax 510,secondBase]⟩
  | 0x4032eb => ⟨start,True,[ax 510,secondBase,cx rawB]⟩
  | 0x4032ed => ⟨start,True,[ax 510,secondBase,cx rawB,dx rawB]⟩
  | 0x4032f1 => ⟨start,True,[ax 510,secondBase,cx rawB,dx rotB]⟩
  | 0x4032f4 => ⟨start,True,[ax 510,secondBase,cx rawB,dx rotB,si rotB]⟩
  | 0x4032fa => ⟨start,True,[ax 510,secondBase,cx rawB,dx rotB,smallB]⟩
  | 0x4032fd => ⟨start,True,[ax (word b),secondBase,cx rawB]⟩
  | 0x403300 => ⟨start,True,[ax (word b),secondBase,.zf (b == 0)]⟩
  | 0x403302 | 0x403305 => ⟨start,0 < b,[ax (word b),secondBase]⟩
  | 0x403307 => ⟨start,0 < b,[ax (word b),secondBase,cx 0]⟩
  | 0x40330c => ⟨start,0 < b,[ax (word b),secondBase,cx 0,dx 32]⟩
  | 0x403310 | 0x403317 | 0x40331d => ⟨start+j,j < b,second⟩
  | 0x403325 => ⟨start+j,j < b,si (byteWord c) :: second⟩
  | 0x403327 => ⟨start+j,j < b,di (byteWord c) :: si (byteWord c) :: second⟩
  | 0x40332b => ⟨start+j,j < b,.zf (c == 10) :: di (byteWord c) :: si (byteWord c) :: second⟩
  | 0x40332e => ⟨start+j,j < b,di (byteWord c) :: si (byteWord (afterLF c)) :: second⟩
  | 0x403331 => ⟨start+j,j < b,.zf (c == 0) :: si (byteWord (afterLF c)) :: second⟩
  | 0x403334 => ⟨start+j,j < b,si (byteWord (formatByte c)) :: second⟩
  | 0x40333c => ⟨start+j+1,j < b,second⟩
  | 0x40333f => ⟨start+j+1,j < b,[ax (word b),dx 32,cx (word j),r13 (word (start+j+1))]⟩
  | 0x403342 => ⟨start+j,j ≤ b,second⟩
  | 0x403345 => ⟨start+j,j ≤ b,.zf (b == j) :: second⟩
  | 0x403347 | 0x40334e | 0x403354 => ⟨start+b,True,[r13 (word (start+b))]⟩
  | 0x40335d => ⟨start+b+1,True,[r13 (word (start+b))]⟩
  | _ => ⟨0,True,[]⟩

structure Holds (pc : Nat) (req : ByteArray) (j : Nat) (s : KernelState) : Prop where
  input : RequestBytes s req
  output : Written s req (point pc req j).count
  guard : (point pc req j).guard
  cpu : satisfies s (point pc req j).facts

def Advance (pc : Nat) : Prop :=
  ∀ {h s w i u es req j}, Invariant installed h s w → SourceFacts h s → Control.selected s →
    s.RIP = word pc → Engine.step P s (.run i) = .next u es → req.size = 1024 →
    Holds pc req j s → ∃ k, Holds u.RIP.toNat req k u

theorem Holds.move {pc dst req j k s u} (old : Holds pc req j s)
    (same : ∀ a, Control.gateByte u a = Control.gateByte s a)
    (count : (point dst req k).count = (point pc req j).count)
    (guard : (point dst req k).guard) (cpu : satisfies u (point dst req k).facts) : Holds dst req k u :=
  ⟨fun _ lt => (same _).trans (old.input _ lt),
   fun _ lt => (same _).trans (old.output _ (count ▸ lt)),guard,cpu⟩

theorem lengthBound {req : ByteArray} {off} (full : req.size = 1024) (site : off = 0 ∨ off = 512) :
    lengthAt req off ≤ 510 := by
  rw [lengthAt,promptFieldLength (by omega)]
  exact Nat.min_le_left _ _

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
