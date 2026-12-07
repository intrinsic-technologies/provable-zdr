import ProvableZdr.Gate.Proof.Crypto.History

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser

inductive ValidatorSite where
  | scalar | peer

def ValidatorSite.caller : ValidatorSite → BitVec 64
  | .scalar => 0x401547 | .peer => 0x401efb

def ValidatorSite.continuation : ValidatorSite → Nat
  | .scalar => 0x40154c | .peer => 0x401f00

def ValidatorSite.entry : ValidatorSite → Nat
  | .scalar => Crypto.secretOp.entry | .peer => Crypto.sec1Op.entry

def ValidatorSite.size : ValidatorSite → Nat
  | .scalar => 32 | .peer => 65

/-- The bytes at the current address came from the output of this successful validator return. -/
def ValidatorSite.Copied (k : ValidatorSite) (h : List Edge) (s : KernelState) (addr : Nat) : Prop :=
  ∃ pre call body first tail, h = (pre ++ call :: body) ++ first :: tail ∧
    call.before.RIP = k.caller ∧ CryptoCall .p256 call k.continuation ∧ call.after.RIP.toNat = k.entry ∧
    (∀ e ∈ body, ¬ (ParentUser e.before ∧ e.before.RIP.toNat = k.continuation ∧
      reg e.before .rsp = reg call.before .rsp)) ∧
    (ParentUser first.before ∧ first.before.RIP.toNat = k.continuation ∧ reg first.before .rsp = reg call.before .rsp) ∧
    success first.before ∧
    ∀ b : ByteArray, b.size = k.size → bytesAt first.before (reg call.after .rcx+8) b → bytesAt s addr b

theorem ValidatorSite.Copied.append {k : ValidatorSite} {h s addr} (origin : k.Copied h s addr) (suffix : List Edge)
    {u dst} (keep : ∀ b : ByteArray, b.size = k.size → bytesAt s addr b → bytesAt u dst b) :
    k.Copied (h ++ suffix) u dst := by
  obtain ⟨pre,call,body,first,tail,split,site,issued,entry,inside,returned,ok,data⟩ := origin
  exact ⟨pre,call,body,first,tail ++ suffix,by simp [split,List.append_assoc],site,issued,entry,
    inside,returned,ok,fun b len bytes => keep b len (data b len bytes)⟩

end ProvableZdr.Gate.Proof.CallSetup
