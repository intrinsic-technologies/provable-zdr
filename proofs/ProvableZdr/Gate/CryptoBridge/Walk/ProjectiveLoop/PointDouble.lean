import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Double
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Call
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Rows
import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Add

set_option autoImplicit false
set_option maxRecDepth 32768
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk

open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply.Machine.Loop
attribute [local instance] bodyBindings

abbrev DoubleRows : Prop := ∀ point : Projective,
  NestedRows 0x105d80 96 1016 (fun s => [registerRegion s .rdi 96])
    (fun s b => CalleePre s b 0x105d80 0 96 1016 .rdi ∧ ProjectiveAt s (s.regValue .rdi) point)
    (fun s t => ProjectiveAt t (s.regValue .rdi) point.double)

/-- Pair any of the four in-place point doublings with its return to the round. -/
theorem pointDouble {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Pre s (returnBoundary initial)) (frame : FrameState s t 96 1400 376)
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (provider : DoubleRows) (site : CallSite 0x105d80) (sites : site = firstDouble ∨ ∃ i, site = nextDouble i)
    (atCall : P256At image v tick (Extracted.textAddress + BitVec.ofNat 64 site.offset) (fun _ => False))
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.offset)
    (dst : t.regValue .rdi = stackPtr s-336) {point : Projective}
    (input : ProjectiveAt t (stackPtr s-336) point) :
    ∃ count u, Advances (returnBoundary initial) count t u ∧
      PointCallResult s t u (returnBoundary initial) site.returnRip 336 point.double ∧
      P256At image v (tick+count) site.returnRip (fun _ => False) := by
  have registered : StackPush.Registered table (Extracted.textAddress + BitVec.ofNat 64 site.offset)
      0x105d80 (.imm site.returnRip) := by
    rcases sites with rfl | ⟨⟨i,hi⟩,rfl⟩
    · exact StackPush.register rfl rfl rfl
    · have cases : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases cases with rfl | rfl | rfl <;> exact StackPush.register rfl rfl rfl
  have entered := pushCall image v rc ep call machine valid fp cursor entry past path pre frame inside site registered atCall
  obtain ⟨c,one,ready,effect⟩ := call_site pre frame site (inProgram_of_textOffset 0x5d80 (by decide)) rip
  have child := frame.after_call pre.toCalleePre (by decide) (by decide) ready effect
  have di : c.regValue .rdi = stackPtr s-336 := (effect.agrees.read (n := 64) (r := 7) (by simp)).trans dst
  have cp := CalleePre.of_stack (childInputRegister := .rdi) pre.toCalleePre doubleLayout child.bindingsSupported
    child.machine child.directionFlag child.loaded child.allocated effect.rip child.rsp di di (call_return_program site effect)
  have value : ProjectiveAt c (c.regValue .rdi) point := di ▸ input.of_bytes_eq (fun i hi =>
    scalar_call_byte (by decide) frame effect (by decide) (by decide) hi)
  have inDst := fun a (hit : (registerRegion c .rdi 96).Contains a) =>
    inside a (nestedRegisterRegion pre.stack di (by decide) (by decide) hit)
  obtain ⟨n,u,run,result,value,atRet⟩ := provider point w image args v rc ep call machine valid fp cursor
    (path.trans one) entered ⟨cp,value⟩ (by
      intro reg mem
      simp only [List.mem_singleton] at mem
      subst reg
      exact ownedRegisterCovers w v rc ep call fp cursor cp.outputBounded inDst)
    (fun a hit => hit.elim (inDst a) (fun h => inside a (nestedSubframe pre.stack child.rsp (by decide) h)))
  have retEq : (returnBoundary c).rip = site.returnRip := (callEffect_stack effect).1
  exact ⟨1+n,u,one.trans run,finish_call pre frame one ready effect di (by decide) (by decide) (by decide)
    result value,by simpa only [Nat.add_assoc,retEq] using atRet⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
