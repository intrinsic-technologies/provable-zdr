import ProvableZdr.Gate.Proof.Sub.Kept.Check

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs CallSetup Census Census.Prov Sub.Kept

/-- The five dispatcher invocations in emission order. -/
inductive EncodeField where
  | userData | nonceName | nonce | keyName | key
  deriving DecidableEq

def EncodeField.call : EncodeField → BitVec 64
  | .userData => 0x402df9 | .nonceName => 0x402e47 | .nonce => 0x402e68
  | .keyName => 0x402e89 | .key => 0x402eab

def EncodeField.entry : EncodeField → BitVec 64
  | .nonce | .key => 0x406520 | _ => 0x4063b0

def EncodeField.copy (p : EncodeField) : BitVec 64 := p.entry + 0x40

def EncodeField.previous : EncodeField → Option EncodeField
  | .userData => none | .nonceName => some .userData | .nonce => some .nonceName
  | .keyName => some .nonce | .key => some .keyName

def EncodeField.body (p : EncodeField) (whole : Bool) : List Span :=
  [⟨p.entry.toNat,p.entry.toNat+(if whole then 0x57 else 0x40),[p.call.toNat]⟩,
   ⟨0x406410,0x406516,[p.entry.toNat+0x16,p.call.toNat]⟩] ++
  (if whole then [⟨0x4067f0,0x40681e,[p.copy.toNat,p.call.toNat]⟩] else [])

inductive EncodeCut where
  | outer (p : EncodeField) | inner (p : EncodeField)

def EncodeCut.start : EncodeCut → BitVec 64
  | .outer p => (p.previous.map EncodeField.call).getD 0x402d7e
  | .inner p => p.call

def EncodeCut.stop : EncodeCut → BitVec 64
  | .outer p => p.call | .inner p => p.copy

def EncodeCut.dest : EncodeCut → BitVec 64
  | .outer p => p.entry | .inner _ => 0x4067f0

def EncodeCut.length : EncodeCut → Nat
  | .outer _ => 5 | .inner _ => 6

def EncodeCut.row (cut : EncodeCut) : Row where
  anchors := [Span.at cut.start.toNat]
  live := match cut with
    | .inner p => p.body false
    | .outer p => match p.previous with
      | none => [⟨0x402d83,p.call.toNat,[]⟩,⟨0x4066d0,0x406714,[0x402d90]⟩]
      | some q => ⟨q.call.toNat+5,p.call.toNat,[]⟩ :: q.body true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem EncodeCut.checked (cut : EncodeCut) : cut.row.closed = true ∧
    (cut.row.live ++ cut.row.anchors).all (fun p =>
      !(p.has cut.dest.toNat) || (p.chain.head?.isSome && p.chain.head? != some cut.stop.toNat)) = true := by
  cases cut with | outer p | inner p => cases p <;> decide +kernel

def EncodeCut.context : EncodeCut → List Nat
  | .outer _ => [] | .inner p => [p.call.toNat]

end ProvableZdr.Gate.Proof.Pid1Prov
