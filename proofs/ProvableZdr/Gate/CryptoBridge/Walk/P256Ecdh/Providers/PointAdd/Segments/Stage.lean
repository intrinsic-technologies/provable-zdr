import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.After
import P256.Proofs.Ecdh.PointAdd.Stage

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open P256.Proofs.Projective.Add
attribute [local instance] bodyBindings

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (enter : Advances (returnBoundary initial) before initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (inside : ∀ a, (registerRegion s .rdi 96).Contains a ∨ (Stack.region s 920).Contains a → p256Owned w e a)
    (left : v.Covers (registerRegion s .rdi 96)) (right : v.Covers (registerRegion s .rsi 96))


include rc ep call machine valid fp src enter pre inside left right in
theorem stageBinary {tick pc origin entry reserve op len}
    (provider : Sec1.BinaryFieldRows entry reserve (fun _ => True) op) (site : Call.BinaryCallSite entry reserve)
    (block : WorkSegment len pc (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset))
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) entry
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (past : before ≤ tick) (path : Advances (returnBoundary initial) tick initial origin) :
    Call.BinarySegment op s origin (returnBoundary initial)
      (fun n addr => P256At image v (tick+n) addr (fun _ => False)) pc len site := by
  intro n t lead frame bx r14 base
  intro x y u steps atCall rip si dx di hx hy
  obtain ⟨k,z,run,arrived,result⟩ := segmentBinaryAfter image v rc ep call machine valid fp src enter pre inside left right
    provider site block row (by omega) (path.trans lead) base frame bx r14 u steps atCall rip si dx di hx hy
  exact ⟨k,z,run,by simpa only [Nat.add_assoc] using arrived,result⟩

include rc ep call machine valid fp src enter pre inside left right in
theorem stageDouble {tick pc origin len}
    (site : Call.UnaryCallSite 0x1137f0 16)
    (block : WorkSegment len pc (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset))
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) 0x1137f0
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (past : before ≤ tick) (path : Advances (returnBoundary initial) tick initial origin) :
    Call.DoubleSegment s origin (returnBoundary initial)
      (fun n addr => P256At image v (tick+n) addr (fun _ => False)) pc len site := by
  intro n t lead frame bx r14 base
  intro x u steps atCall rip si di hx
  obtain ⟨k,z,run,arrived,result⟩ := segmentDoubleAfter image v rc ep call machine valid fp src enter pre inside left right
    site block row (by omega) (path.trans lead) base frame bx r14 u steps atCall rip si di hx
  exact ⟨k,z,run,by simpa only [Nat.add_assoc] using arrived,result⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
