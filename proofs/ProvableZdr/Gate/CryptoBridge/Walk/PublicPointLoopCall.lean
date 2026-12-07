import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointFrame
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import P256.Proofs.PublicPoint.Loop

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine
attribute [local instance] bodyBindings

/-- Pair the public-point caller's direct call at 0x10e94e. The loop provider
receives the selected table and digit bytes and returns to the measured continuation. -/
theorem publicPointLoopCall (loopRows : ProjectiveLoopRows)
    {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t d}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entry : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (atCall : P256At image v tick 0x10e94e (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (stateT : Basepoint.Ready s t (returnBoundary initial) d)
    (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ j u, Advances (returnBoundary initial) j t u ∧ PublicPoint.Multiplied s u (returnBoundary initial) d ∧
      P256At image v (tick+j) 0x10e953 (fun _ => False) := by
  let key := p256Key image
  obtain ⟨c,push⟩ := PublicPoint.enter_loop pre stateT
  have pages : (Stack.region s 3352).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)
  have slot {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) : stackPtr r = stackPtr s-1944 := by
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
    rw [eq]
    exact stateT.rsp
  obtain ⟨entered,_⟩ := StackPush.pushWithin key v rc ep call machine valid fp src entry pre.stack pages inside
    atCall (depth := 1944) (@slot)
    (forWrapper image (fun b => StackPush.Registered b 0x10e94e 0x103250 (.imm 0x10e953))
      (StackPush.register rfl rfl rfl)) past (by decide) (by decide)
  have tableInput := ownedRegisterCovers w v rc ep call fp src push.valid.inputBounded
    (fun a hit => inside a (nestedRegisterRegion pre.stack push.source (by decide) (by decide) hit))
  have digitInput := ownedRegisterCovers w v rc ep call fp src push.valid.digitsBounded
    (fun a hit => inside a (nestedRegisterRegion pre.stack push.digits (by decide) (by decide) hit))
  obtain ⟨count,u,run,result,point,returned⟩ := loopRows (Projective.table Basepoint.basePoint) w image args
    v rc ep call machine valid fp src (path.trans push.run) entered ⟨push.valid,push.table⟩
    (fun region member => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact tableInput
      · exact digitInput)
    (fun a hit => inside a (by
      rcases hit with out | stack
      · exact nestedRegisterRegion pre.stack push.destination (by decide) (by decide) out
      · exact nestedSubframe pre.stack push.frame.rsp (by decide) stack))
  rw [push.returnWord] at returned
  exact ⟨1+count,u,push.run.trans run,PublicPoint.after_loop pre stateT push result point,
    by simpa only [Nat.add_assoc] using returned⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
