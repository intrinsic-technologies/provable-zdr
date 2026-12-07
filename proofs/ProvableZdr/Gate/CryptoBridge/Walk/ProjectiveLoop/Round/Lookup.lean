import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.LookupCall
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.LookupCall

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply P256.Proofs.Projective.Multiply.Machine Loop Loop.Round
attribute [local instance] bodyBindings

theorem roundLookup {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Loop.Pre s (returnBoundary initial)) (frame : FrameState s t 96 1400 376)
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (covered : v.Covers (registerRegion s .rsi 768)) (base : P256At image v tick 0x10339d (fun _ => False))
    (provider : LookupRows) {points : Fin 8 → Projective} {digit : BitVec 8}
    (rip : t.RIP = 0x10339d) (dst : t.regValue .rdi = stackPtr s-240) (src : t.regValue .rsi = s.regValue .rsi)
    (input : Lookup.TableAt s (s.regValue .rsi) points) (digitAt : (t.regValue .rdx).setWidth 8 = digit) :
    ∃ n u, Advances (returnBoundary initial) n t u ∧ P256At image v (tick+n) 0x1033a2 (fun _ => False) ∧
      PointCallResult s t u (returnBoundary initial) 0x1033a2 240 (ProjectiveLookup.signedLookup points digit) := by
  have registered : StackPush.Registered table 0x10339d 0x1044a0 (.imm 0x1033a2) := StackPush.register rfl rfl rfl
  have entered := pushCall image v rc ep call machine valid fp cursor entry past path pre frame inside lookupSite registered base
  obtain ⟨c, run, ready, effect⟩ := call_site pre frame lookupSite
    (inProgram_of_textOffset 0x44a0 (by decide)) rip
  have stateV := frame.after_call pre.toCalleePre (by decide) (by decide) ready effect
  have dstV : c.regValue .rdi = stackPtr s - 240 :=
    (effect.agrees.read (n := 64) (r := 7) (by simp)).trans dst
  have srcV : c.regValue .rsi = s.regValue .rsi :=
    (effect.agrees.read (n := 64) (r := 6) (by simp)).trans src
  have cp := CalleePre.of_input_and_stack pre.toCalleePre lookupLayout
    stateV.bindingsSupported stateV.machine stateV.directionFlag stateV.loaded stateV.allocated
    effect.rip stateV.rsp srcV dstV (call_return_program lookupSite effect)
  have tableV : Lookup.TableAt c (c.regValue .rsi) points := by
    rw [srcV]
    exact table_at pre.toCalleePre stateV input
  have digitV : (c.regValue .rdx).setWidth 8 = digit := by
    have dx : c.regValue .rdx = t.regValue .rdx := effect.agrees.read (n := 64) (r := 2) (by simp)
    rw [dx]
    exact digitAt
  obtain ⟨k,u,steps,result,value,returned⟩ := lookupCall image v rc ep call machine valid fp cursor pre inside covered
    (path.trans run) entered stateV cp (pc := 0x1033a2) (callEffect_stack effect).1 dstV srcV provider tableV digitV
  exact ⟨1+k,u,run.trans steps,by simpa only [Nat.add_assoc] using returned,
    finish_call pre frame run ready effect dstV (by decide) (by decide) (by decide) result value⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
