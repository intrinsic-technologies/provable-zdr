import P256.Proofs.Projective.Multiply.Machine.Basepoint.Table.Tracking
import ProvableZdr.Gate.CryptoBridge.Walk.PublicPointFrame
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Rows
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.Radix
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineEquation
import P256.Proofs.Projective.Multiply.Machine.Basepoint.TableSteps.Add
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish.Radix

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open P256.Proofs.Projective.Multiply.Machine.Basepoint.Table
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Projective.Multiply
open P256.Proofs.Projective.Multiply.Machine P256.Proofs.Projective.Multiply.Machine.Basepoint
open TableSteps
attribute [local instance] bodyBindings

private theorem additionPush {site} (member : site ∈ publicAdditionSites) :
    StackPush.Registered table (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 site.offset)
      0x1051f0 (.imm site.returnRip) := by
  simp only [publicAdditionSites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact StackPush.register rfl rfl rfl

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
  {h e ret state initial f g n m start tick s t}
  (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
  (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
  (path : Advances (returnBoundary initial) tick initial t)
  (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
  (frame : FrameState s t 65 3352 1944)
  (inside : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a)

include rc ep call machine valid fp src outer past path pre frame inside in
private theorem publicTablePush {pc target retPC : BitVec 64}
    (site : StackPush.Registered table pc target (.imm retPC))
    (startRow : P256At image v tick pc (fun _ => False)) :
    P256At image v (tick+1) target (fun _ => False) := by
  have pages : (Stack.region s 3352).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)
  have slot {r p k} (here : KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e)
      (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick r p k) : stackPtr r = stackPtr s-1944 := by
    have same := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
    rw [same]
    exact frame.rsp
  exact (StackPush.pushWithin (p256Key image) v rc ep call machine valid fp src outer pre.stack pages inside
    startRow (depth := 1944) (@slot) (forWrapper image (fun b => StackPush.Registered b pc target (.imm retPC)) site)
    past (by decide) (by decide)).1

include image valid fp in
private theorem generatorCovered {c : RamState} (addr : c.regValue .rsi = 0x202ac8) :
    v.Covers (registerRegion c .rsi 96) := by
  have loaded : P256.Spec.Program.Routines.ProgramLoaded initial := by
    have saved := keyLoadedAtEntry valid
    cases w <;> first | exact saved | contradiction
  have region : registerRegion c .rsi 96 = MemoryRegion.mk 0x202ac8 96 := by
    simp only [registerRegion, addr]; rfl
  rw [region]
  intro j
  have short : j.val < 96 := j.isLt
  let a := BitVec.ofNat 64 (0x202ac8+j.val)
  have small : a.toNat = 0x202ac8+j.val := Nat.mod_eq_of_lt (by omega)
  obtain ⟨val,measured⟩ := generator_byte_inProgram short
  change v.watch a
  apply fp.ram a (by rw [small]; omega) (Or.inr (by rw [small]; omega))
  have fetch : initial.external[a]? = some val := by
    have h := loaded _ _ measured
    have ha : a = BitVec.ofNat 64 0x202ac8 + BitVec.ofNat 64 j.val := BitVec.ofNat_add _ _
    rw [ha]
    exact h
  rw [fetch]
  rfl

include rc ep call machine valid fp src outer past path pre frame inside in
/-- Pair each of the seven direct additions with the shared point-add provider. The
first addition reads the measured generator. The six following additions read the
point held 144 bytes below the basepoint routine's entry stack pointer. -/
theorem publicAdditionCall {site : Loop.CallSite 0x1051f0} {offset : Nat} {source : BitVec 64}
    {c : RamState} {left right : Projective} (member : site ∈ publicAdditionSites)
    (multiply : Sec1.FieldMultiplyRows)
    (atCall : P256At image v tick (P256.Spec.Program.Extracted.textAddress + BitVec.ofNat 64 site.offset) (fun _ => False))
    (child : AddEntered s t c (returnBoundary initial) site offset source left right)
    (destinationLow : 144 ≤ offset) (destinationHigh : offset ≤ 1944)
    (operand : source = 0x202ac8 ∨ source = stackPtr s - 144) :
    ∃ fuel u, Advances (returnBoundary initial) fuel t u ∧
      PointCallResult s t u (returnBoundary initial) site.returnRip offset (left.add right) ∧
      P256At image v (tick+fuel) site.returnRip (fun _ => False) := by
  have atTarget := publicTablePush image v rc ep call machine valid fp src outer past path pre frame inside
    (additionPush member) atCall
  have dst := ownedRegisterCovers w v rc ep call fp src child.valid.outputBounded
    (fun a hit => inside a (nestedRegisterRegion pre.stack child.dst (by omega) (by omega) hit))
  have input : v.Covers (registerRegion c .rsi 96) := by
    rcases operand with measured | stacked
    · exact generatorCovered image v valid fp (child.src.trans measured)
    · exact ownedRegisterCovers w v rc ep call fp src child.valid.inputBounded
        (fun a hit => inside a (nestedRegisterRegion pre.stack (child.src.trans stacked) (by decide) (by decide) hit))
  obtain ⟨count,u,run,callee,result,atReturn⟩ := ecdhPointAddRowsOf multiply left right w image args v rc ep call machine
    valid fp src (path.trans child.step) atTarget ⟨child.valid,child.leftAt,child.rightAt⟩
    (fun region mem => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact dst
      · exact input)
    (fun a hit => inside a (by
      rcases hit with out | stack
      · exact nestedRegisterRegion pre.stack child.dst (by omega) (by omega) out
      · exact nestedSubframe pre.stack child.rsp (by decide) stack))
  have returned : (returnBoundary c).rip = site.returnRip := (callEffect_stack child.effect).1
  exact ⟨1+count,u,child.step.trans run,finish_call pre frame child.step child.ready child.effect child.dst
    destinationHigh destinationLow (by decide) callee result,
    by simpa only [returned,Nat.add_assoc] using atReturn⟩

include rc ep call machine valid fp src outer past path pre frame inside in
/-- The public-point scalar is converted to 65 signed radix digits in its
nested stack buffer. The physical provider is shared with ECDH. -/
theorem publicRadixCall {d : Nat} (atCall : P256At image v tick 0x10e915 (fun _ => False))
    (pc : t.RIP = 0x10e915) (si : t.regValue .rsi = s.regValue .rsi)
    (di : t.regValue .rdi = stackPtr s-1784)
    (scalar : SecretKeyFromBytes.Scalar.Nat256At t (s.regValue .rsi) d)
    (cover : v.Covers (registerRegion s .rsi 32)) :
    ∃ fuel u, Advances (returnBoundary initial) fuel t u ∧ P256At image v (tick+fuel) 0x10e91a (fun _ => False) ∧
      FrameState s u 65 3352 1944 ∧ u.RIP = 0x10e91a ∧
      Bytes u.external (stackPtr s-1784) 65 (fun i => UInt8.ofBitVec (ProjectiveRadix.digitByte d i)) ∧
      (∀ r ∈ [Syntax.Reg.rbx,.rbp,.r12,.r13,.r14,.r15], u.regValue r = t.regValue r) ∧
      (∀ i < 768, u.external[stackPtr s-1680+BitVec.ofNat 64 i]? = t.external[stackPtr s-1680+BitVec.ofNat 64 i]?) := by
  have atTarget := publicTablePush image v rc ep call machine valid fp src outer past path pre frame inside
    (pc := 0x10e915) (target := 0x10b720) (retPC := 0x10e91a) (StackPush.register rfl rfl rfl) atCall
  apply Finish.radix_call_tracked (atStep := fun fuel _ => P256At image v (tick+fuel) 0x10e91a (fun _ => False))
    pre frame pc si di scalar
  intro c one retWord sp input output validC scalarC
  have watched : v.Covers (registerRegion c .rsi 32) := by simpa only [registerRegion,input] using cover
  obtain ⟨count,u,run,callee,digits,returned⟩ := ecdhRadixRows d w image args v rc ep call machine valid fp src
    (path.trans one) atTarget ⟨validC,scalarC⟩ (by simpa using watched)
    (fun a hit => inside a (by
      rcases hit with out | stack
      · exact nestedRegisterRegion pre.stack output (by decide) (by decide) out
      · exact nestedSubframe pre.stack sp (by decide) stack))
  exact ⟨count,u,run,callee,digits,by simpa only [retWord,Nat.add_assoc] using returned⟩
end

end ProvableZdr.Gate.CryptoBridge.P256Body
