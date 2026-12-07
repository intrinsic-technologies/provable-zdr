import ProvableZdr.Spec.Gate.Hpke
import ProvableZdr.Spec.Llama2c.Basic

namespace ProvableZdr.Spec.Gate
open Hpke

def octets (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
def frameSize := 9 + Llama2c.outMax
def info := "zdr-gate/v1".toUTF8
def reqAAD := "zdr-gate/v1 req".toUTF8
def repAAD := "zdr-gate/v1 rep".toUTF8
def readyAAD := "zdr-gate/v1 ready".toUTF8
def endAAD := "zdr-gate/v1 end".toUTF8
def readyNonce : ByteArray := ⟨Array.replicate 12 255⟩
def nonce (domain i : Nat) := be 4 domain ++ be 8 i

structure Frame where
  kind : UInt8
  body : ByteArray := .empty
  deriving BEq, Inhabited

def Frame.encode (f : Frame) :=
  "ZG1".toUTF8.push f.kind ++ be 4 f.body.size ++ f.body

def fail : Frame := ⟨0x84, .empty⟩

inductive Ending
  | notStarted
  | exited (code : UInt8)
  | signaled (signal : Nat)
  deriving BEq, Inhabited

def Ending.byte : Ending → UInt8
  | .notStarted => 78
  | .exited 0 => 48
  | .exited 1 => 49
  | .exited _ => 69
  | .signaled 9 => 75
  | .signaled .. => 83

def frameOf (ending : Ending) (output : ByteArray) : ByteArray :=
  let output := if ending == .notStarted then .empty else output
  let n := min output.size Llama2c.outMax
  "ZR3".toUTF8.push ending.byte ++ be 1 (if output.size > n then 1 else 0) ++
    be 4 n ++ output.extract 0 n ++ zeros (Llama2c.outMax - n)

def promptField (b : ByteArray) (offset : Nat) : ByteArray :=
  let n := min Llama2c.promptCap (fromBE (b.extract offset (offset + 2)))
  ⟨(b.extract (offset + 2) (offset + 2 + n)).data.map fun c => if c == 0 || c == 10 then 32 else c⟩

def lines (req : ByteArray) : ByteArray :=
  (promptField req 0).push 10 ++ (promptField req 512).push 10

def attestation (challenge pk : ByteArray) :=
  octets [0xa1, 0x6b] ++ "Attestation".toUTF8 ++ octets [0xa3, 0x69] ++ "user_data".toUTF8 ++
  octets [0xf6, 0x65] ++ "nonce".toUTF8 ++ octets [0x58, 32] ++ challenge ++
  octets [0x6a] ++ "public_key".toUTF8 ++ octets [0x58, 65] ++ pk

private def cborHead (b : ByteArray) (pos major : Nat) : Option (Nat × Nat) := do
  let h := (← b.data[pos]?).toNat
  guard (h / 32 == major)
  let ai := h % 32
  if ai < 24 then return (ai, pos + 1)
  guard (ai ≤ 27)
  let next := pos + 1 + 2 ^ (ai - 24)
  guard (next ≤ b.size)
  return (fromBE (b.extract (pos + 1) next), next)

private def singleKey (b : ByteArray) (pos : Nat) (name : String) : Option Nat := do
  let (count, p) ← cborHead b pos 5
  guard (count == 1)
  let (n, q) ← cborHead b p 3
  guard (n == name.toUTF8.size && b.extract q (q+n) == name.toUTF8)
  return q+n

/-- Definite-length CBOR as accepted by nsm-cbor Dec.new. Consume the whole raw reply. -/
def document (raw : ByteArray) : Option ByteArray := do
  guard (raw.size ≤ 12288)
  let next ← singleKey raw 0 "Attestation"
  let pos ← singleKey raw next "document"
  let (n, start) ← cborHead raw pos 2
  guard (start + n == raw.size)
  return raw.extract start raw.size

structure Keys where
  req : ByteArray
  rep : ByteArray

def openLoad (sk body : ByteArray) : Option (ByteArray × Keys) := do
  guard (body.size == 97)
  let ctx ← setupBaseR (body.extract 0 65) sk info
  let (kw, _) ← ctx.openMessage .empty (body.extract 65 97)
  guard (kw.size == 16)
  return (kw, ⟨← ctx.exportSecret reqAAD 16, ← ctx.exportSecret repAAD 16⟩)

def chunkCount := 6829
def chunkSize (j : Nat) := if j + 1 == chunkCount then 672000 else 1048576

def openChunk (kw : ByteArray) (j : Nat) (body : ByteArray) : Option ByteArray := do
  guard (j < chunkCount && body.size == chunkSize j + 16)
  let pt ← gcmOpen kw (nonce 0 j) "zdr-w/v1".toUTF8 body
  guard (j != 0 || pt.extract 0 Llama2c.hdrLen == octets Llama2c.header)
  return pt

def openReq (keys : Keys) (i : Nat) (f : Frame) : Option ByteArray := do
  guard (i < 2^64 && f.kind == 2 && f.body.size == 1048 && f.body.extract 0 8 == be 8 i)
  gcmOpen keys.req (nonce 0 i) reqAAD (f.body.extract 8 f.body.size)

def sealRep (keys : Keys) (i : Nat) (m : ByteArray) : Option Frame := do
  guard (i < 2^64 && m.size == frameSize)
  return ⟨0x82, be 8 i ++ (← gcmSeal keys.rep (nonce 0 i) repAAD m)⟩

def sealReady (keys : Keys) : Option Frame := do
  return ⟨0x85, ← gcmSeal keys.rep readyNonce readyAAD "READY".toUTF8⟩

def validEnd (keys : Keys) (i : Nat) (f : Frame) : Bool :=
  i < 2^64 && f.kind == 6 && f.body.size == 27 && f.body.extract 0 8 == be 8 i &&
    gcmOpen keys.req (nonce 1 i) endAAD (f.body.extract 8 27) == some "END".toUTF8

end ProvableZdr.Spec.Gate
