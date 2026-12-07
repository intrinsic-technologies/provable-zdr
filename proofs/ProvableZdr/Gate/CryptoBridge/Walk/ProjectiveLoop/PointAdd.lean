import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Call
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Rows
import P256.Proofs.Projective.Multiply.Machine.Loop.Call.Add

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk

open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply.Machine.Loop
attribute [local instance] bodyBindings

/-- Both addition sites pass two 96-byte buffers in the loop stack frame. The nested
addition returns the sum in the first buffer and restores the loop's saved registers. -/
theorem pointAdd {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Pre s (returnBoundary initial)) (frame : FrameState s t 96 1400 376)
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (multiply : Sec1.FieldMultiplyRows) (site : CallSite 0x1051f0) (sites : site = initialAdd ∨ site = roundAdd)
    (atCall : P256At image v tick (Extracted.textAddress + BitVec.ofNat 64 site.offset) (fun _ => False))
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.offset)
    (dst : t.regValue .rdi = stackPtr s - 144) (src : t.regValue .rsi = stackPtr s - 240)
    {left right : Projective} (lhs : ProjectiveAt t (stackPtr s - 144) left)
    (rhs : ProjectiveAt t (stackPtr s - 240) right) :
    ∃ count u, Advances (returnBoundary initial) count t u ∧
      PointCallResult s t u (returnBoundary initial) site.returnRip 144 (left.add right) ∧
      P256At image v (tick+count) site.returnRip (fun _ => False) := by
  have registered : StackPush.Registered table (Extracted.textAddress + BitVec.ofNat 64 site.offset)
      0x1051f0 (.imm site.returnRip) := by
    rcases sites with rfl | rfl <;> exact StackPush.register rfl rfl rfl
  have entered := pushCall image v rc ep call machine valid fp cursor entry past path pre frame inside site registered atCall
  obtain ⟨c,one,ready,effect⟩ := call_site pre frame site (inProgram_of_textOffset 0x51f0 (by decide)) rip
  have child := frame.after_call pre.toCalleePre (by decide) (by decide) ready effect
  have di : c.regValue .rdi = stackPtr s - 144 := (effect.agrees.read (n := 64) (r := 7) (by simp)).trans dst
  have si : c.regValue .rsi = stackPtr s - 240 := (effect.agrees.read (n := 64) (r := 6) (by simp)).trans src
  have cp := CalleePre.of_stack pre.toCalleePre addLayout child.bindingsSupported child.machine child.directionFlag
    child.loaded child.allocated effect.rip child.rsp si di (call_return_program site effect)
  have lhsC : ProjectiveAt c (c.regValue .rdi) left := di ▸ lhs.of_bytes_eq (fun i hi =>
    scalar_call_byte (by decide) frame effect (by decide) (by decide) hi)
  have rhsC : ProjectiveAt c (c.regValue .rsi) right := si ▸ rhs.of_bytes_eq (fun i hi =>
    scalar_call_byte (by decide) frame effect (by decide) (by decide) hi)
  have inDst : ∀ a, (registerRegion c .rdi 96).Contains a → p256Owned w e a :=
    fun a hit => inside a (nestedRegisterRegion pre.stack di (by decide) (by decide) hit)
  have inSrc : ∀ a, (registerRegion c .rsi 96).Contains a → p256Owned w e a :=
    fun a hit => inside a (nestedRegisterRegion pre.stack si (by decide) (by decide) hit)
  obtain ⟨size,u,run,result,value,atRet⟩ := ecdhPointAddRowsOf multiply left right w image args v rc ep call machine
    valid fp cursor (path.trans one) entered ⟨cp,lhsC,rhsC⟩ (fun region member => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact ownedRegisterCovers w v rc ep call fp cursor cp.outputBounded inDst
      · exact ownedRegisterCovers w v rc ep call fp cursor cp.inputBounded inSrc)
    (fun a hit => hit.elim (inDst a) (fun h => inside a (nestedSubframe pre.stack child.rsp (by decide) h)))
  have retEq : (returnBoundary c).rip = site.returnRip := (callEffect_stack effect).1
  exact ⟨1+size,u,one.trans run,finish_call pre frame one ready effect di (by decide) (by decide) (by decide)
    result value,by simpa only [Nat.add_assoc,retEq] using atRet⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
