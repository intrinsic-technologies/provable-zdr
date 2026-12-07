import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.FieldCall
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Segments.Steps
import P256.Proofs.Ecdh.PointAdd.After
import P256.Proofs.Ecdh.PointAdd.DoubleAfter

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


private theorem workOriginsOfPath {tick pc origin}
    (path : Advances (returnBoundary initial) tick initial origin)
    (frame : FrameState s origin 96 920 632) (bx : origin.regValue .rbx = s.regValue .rdi)
    (r14 : needsRight pc → origin.regValue .r14 = s.regValue .rsi) : WorkOrigins image v s tick pc := by
  constructor
  intro r p k here
  have eq : r = origin := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
  subst r
  exact ⟨frame.rsp,bx,r14⟩

include rc ep call machine valid fp src enter pre inside left right in
theorem segmentBinaryAfter {tick pc origin entry reserve op len live}
    (provider : Sec1.BinaryFieldRows entry reserve (fun _ => True) op) (site : Call.BinaryCallSite entry reserve)
    (block : WorkSegment len pc (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset))
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) entry
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (past : before ≤ tick) (path : Advances (returnBoundary initial) tick initial origin)
    (base : P256At image v tick pc live) (frame : FrameState s origin 96 920 632)
    (bx : origin.regValue .rbx = s.regValue .rdi) (r14 : needsRight pc → origin.regValue .r14 = s.regValue .rsi) :
    Call.BinaryAfter op s origin (returnBoundary initial) len site
      (fun n _ => P256At image v (tick+n) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False)) := by
  have orig := workOriginsOfPath image v path frame bx r14
  obtain ⟨atCall,_⟩ := workSegment image v rc ep call machine valid fp src enter pre inside left right block past base orig
  intro x y t lead st rip si dx di hx hy
  obtain ⟨n,u,run,after,result⟩ := binaryFieldCall image v rc ep call machine valid fp src enter pre
    (fun a h => inside a (.inr h)) provider site (by omega) (path.trans lead) st atCall row rip si dx di hx hy
  exact ⟨n,u,run,by simpa only [Nat.add_assoc] using after,result⟩

include rc ep call machine valid fp src enter pre inside left right in
theorem segmentDoubleAfter {tick pc origin len live}
    (site : Call.UnaryCallSite 0x1137f0 16)
    (block : WorkSegment len pc (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset))
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset) 0x1137f0
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (past : before ≤ tick) (path : Advances (returnBoundary initial) tick initial origin)
    (base : P256At image v tick pc live) (frame : FrameState s origin 96 920 632)
    (bx : origin.regValue .rbx = s.regValue .rdi) (r14 : needsRight pc → origin.regValue .r14 = s.regValue .rsi) :
    Call.DoubleAfter s origin (returnBoundary initial) len site
      (fun n _ => P256At image v (tick+n) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False)) := by
  have orig := workOriginsOfPath image v path frame bx r14
  obtain ⟨atCall,_⟩ := workSegment image v rc ep call machine valid fp src enter pre inside left right block past base orig
  intro x t lead st rip si di hx
  obtain ⟨n,u,run,after,result⟩ := doubleFieldCall image v rc ep call machine valid fp src enter pre
    (fun a h => inside a (.inr h)) site (by omega) (path.trans lead) st atCall row rip si di hx
  exact ⟨n,u,run,by simpa only [Nat.add_assoc] using after,result⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
