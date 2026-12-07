import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.InitialExit

import P256.Proofs.Projective.Multiply.Machine.Loop.Round.Stage
import P256.Proofs.Projective.Multiply.Machine.Loop.Round.LookupArguments

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame
open P256.Proofs P256.Proofs.Projective.Multiply.Machine.Loop Round Sec1
open scoped StackBlock
attribute [local instance] bodyBindings

private abbrev slot : ScalarLoad := ⟨0x10338e,5,.sib 4 none 0 (.d8 8),64,0⟩
private abbrev digit : ScalarLoad := ⟨0x103393,4,.sib 0 (some 3) 0 .none,8,2⟩

private theorem arguments : RegisterEffect.Sequence table 2 0x103397 (fun _ => False) 0x10339d (fun _ => False) := by
  repeat' apply RegisterEffect.Sequence.cons (action := .keep) (by check_register_row) (fun _ hf => hf)
  exact .stop

theorem readDigit {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Pre s (returnBoundary initial)) {round : Nat} {point : Projective} (st : RoundState s t round 0x10338e 144 point)
    (inside : ∀ a, (Stack.region s 1400).Contains a → p256Owned w e a)
    (digits : v.Covers (registerRegion s .rcx 65)) (base : P256At image v tick 0x10338e (fun _ => False)) :
    P256At image v (tick+4) 0x10339d (fun _ => False) := by
  let key := p256Key image
  have p1 := RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp cursor entry past pre.stack inside slot
    (forWrapper image (fun b => slot.Registered b) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) base
    (offset := 368) (fun here => by
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      exact scalar_stack_address (frameOffset := 376) st.rsp (by decide) (show 8 ≤ 376 by decide)) (by decide) (by decide)
  obtain ⟨u,one,_,effect⟩ := (mov_r64_m64_effect_step 0x10338e 0x48 (by simp [RexWPrefix]) 0
    (.sib 4 none 0 (.d8 8)) (by decide +kernel) rfl rfl).advances (readyToStep st.machine st.bindingsSupported)
    (programText_slice (programLoaded_codeIn st.loaded) 0x338e [0x48,0x8b,0x44,0x24,0x08] (by decide) (by decide +kernel))
    ⟨st.rip,stack_readable pre.toCalleePre st.toFrameState (by decide) (by decide)⟩
    (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x3393 (by decide)))
  change (movR64M64Effect 0x10338e 0 (.sib 4 none 0 (.d8 8)) t).Holds t u at effect
  have ax : u.regValue .rax = (Operand.mem (stackPtr t+8) : Operand 64).read t := effect.writes
  have bx : u.regValue .rbx = 0 := (effect.agrees.read (n := 64) (r := 3) (by simp)).trans st.rbx
  have pos : u.regValue .rax = s.regValue .rcx + BitVec.ofNat 64 (63-round) :=
    ax.trans ((congrArg (fun a => (Operand.mem a : Operand 64).read t)
      (scalar_stack_address (frameOffset := 376) st.rsp (by decide) (show 8 ≤ 376 by decide))).trans st.cursor)
  have p2 : P256At image v (tick+2) 0x103397 (fun _ => False) := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp cursor digit
      (forWrapper image (fun b => digit.Registered b) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) p1
    intro r p k here
    have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one)))
    have addr : digit.addr r = s.regValue .rcx + BitVec.ofNat 64 (63-round) := by
      change r.regValue .rax + (r.regValue .rbx <<< 0) + 0 = _
      rw [same,bx,pos]
      simp
    rw [addr]
    exact here.regionOperand entry (by omega) pre.digitsBounded pre.digitsAllocated digits (by change 63-round+1 ≤ 65; omega)
  have next := RegisterEffect.Sequence.run key v rc ep call machine valid fp cursor (forWrapper image
    (fun b => RegisterEffect.Sequence b 2 0x103397 (fun _ => False) 0x10339d (fun _ => False)) arguments) p2
  exact next

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.RoundWalk
