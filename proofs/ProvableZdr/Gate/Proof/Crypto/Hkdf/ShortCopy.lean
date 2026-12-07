import Hkdf.Proofs.Key.Short
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyEntry
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import ProvableZdr.Gate.Proof.Crypto.Hkdf.MemcpyPhases

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge Hkdf.Spec.Program Spec.Gate
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs Hkdf.Proofs.Common.Machine
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

/-- The memcpy reached by the key helper's indirect CALL. Both the destination
and the later output-copy state refer to this same invocation. -/
structure ShortCopy (root : RamState) (b : ReturnBoundary) (key : ByteArray) (depth : Nat)
    (base : BitVec 64) where
  helper : RamState
  copy : RamState
  returned : RamState
  output : RamState
  entered : Advances b depth root copy
  pre : CalleePre copy b 0x2000dd60 key.size key.size 0
  length : copy.regValue .rdx = BitVec.ofNat 64 key.size
  dest : copy.regValue .rdi = base
  localBlock : copy.regValue .rdi = Key.blockAddress helper
  elapsed : Advances b (Common.Memory.memcpySteps copy key.size) copy returned
  finished : CalleeResult copy returned b key.size 0
  continuation : returned.RIP = 0x20016389
  finalJump : Advances b 1 returned output
  ctx : Key.Context helper b key
  ready : Key.Ready helper b key output

theorem shortCopySource {root initial b key prior} (called : Advances b prior root initial)
    (ctx : Key.Context initial b key) (fits : key.size ≤ 64) :
    ∃ c : ShortCopy root b key (prior + 19) (Key.blockAddress initial), c.helper = initial ∧ c.copy.regValue .rsi = initial.regValue .rsi := by
  obtain ⟨s,prologue,prepared,branch,_⟩ := keyEntryTrace ctx
  have pc : s.RIP = 0x20016380 := branch.elim And.right (fun h => (Nat.not_lt_of_ge fits h.1).elim)
  obtain ⟨_,v,w,t,move,_,_,_,_,call,pre,len,dst,src,elapsed,result,ret,jump,ready⟩ :=
    Key.Short.run_nested ctx prepared pc fits
  exact ⟨⟨initial,v,w,t,called.trans ((prologue.trans move).trans call),pre,len,dst,dst,elapsed,result,ret,jump,ctx,ready⟩,rfl,src⟩

theorem shortCopyFrom {root initial b key prior} (called : Advances b prior root initial)
    (ctx : Key.Context initial b key) (fits : key.size ≤ 64) :
    ∃ c : ShortCopy root b key (prior + 19) (Key.blockAddress initial), c.helper = initial := by
  obtain ⟨c,same,_⟩ := shortCopySource called ctx fits
  exact ⟨c,same⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
