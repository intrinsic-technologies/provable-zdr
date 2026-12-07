import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.P256Nested
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import P256.Proofs.PublicPoint.Normalize.OutputSelect.Pre

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

/-- The field selector used by SEC1 and the public point routine. -/
abbrev PublicSelectRows : Prop :=
  ∀ (flag : Bool) (x y : Nat), NestedRows 0x114380 32 128
    (fun c => [registerRegion c .rsi 32, registerRegion c .rdx 32])
    (fun c b => BinaryFieldPre c b 0x114380 128 ∧
      (c.regValue .rcx).setWidth 8 = (if flag then 1 else 0) ∧
      MontgomeryAt c (c.regValue .rsi) x ∧ MontgomeryAt c (c.regValue .rdx) y)
    (fun c u => MontgomeryAt u (c.regValue .rdi) (if flag then y else x))

inductive NormalizeFieldSite where
  | selectInverse | multiplyX | multiplyY | selectX | selectY

namespace NormalizeFieldSite

inductive Destination where
  | stack (offset : Nat)
  | output (offset : Nat)

structure Layout where
  pc : BitVec 64
  entry : BitVec 64
  reserve : Nat
  left : Nat
  right : Nat
  dest : Destination

def layout : NormalizeFieldSite → Layout
  | .selectInverse => ⟨0x10e9a8,0x114380,128,1944,1784,.stack 1712⟩
  | .multiplyX => ⟨0x10e9f7,0x113890,280,1680,1712,.stack 912⟩
  | .multiplyY => ⟨0x10ea40,0x113890,280,1680,1712,.stack 1912⟩
  | .selectX => ⟨0x10eac1,0x114380,128,912,1680,.output 0⟩
  | .selectY => ⟨0x10eadc,0x114380,128,880,1648,.output 32⟩

def Destination.address (s : RamState) : Destination → BitVec 64
  | .stack off => stackPtr s - BitVec.ofNat 64 off
  | .output off => s.regValue .rdi + BitVec.ofNat 64 off

private theorem registered (site : NormalizeFieldSite) :
    StackPush.Registered table site.layout.pc site.layout.entry (.imm (site.layout.pc+5)) := by
  cases site <;> exact StackPush.register rfl rfl rfl

private theorem fits (site : NormalizeFieldSite) :
    site.layout.left ≤ 3352 ∧ 32 ≤ site.layout.left+8 ∧
    site.layout.right ≤ 3352 ∧ 32 ≤ site.layout.right+8 ∧ 1952+site.layout.reserve ≤ 3352 ∧
    (match site.layout.dest with
     | .stack off => off ≤ 3352 ∧ 32 ≤ off+8
     | .output off => off+32 ≤ 65) := by cases site <;> simp (config := {decide := true}) [layout]

/-- The same paired CALL serves the two coordinate products, the inverse
selection, and both selections into the 65-byte affine result. The callee
argument is a specialization of the field provider at its two input values. -/
theorem run (site : NormalizeFieldSite) {control : BitVec 64 → Prop} {x y result : Nat}
    (field : NestedRows site.layout.entry 32 site.layout.reserve
      (fun c => [registerRegion c .rsi 32, registerRegion c .rdx 32])
      (fun c b => BinaryFieldPre c b site.layout.entry site.layout.reserve ∧ control (c.regValue .rcx) ∧
        MontgomeryAt c (c.regValue .rsi) x ∧ MontgomeryAt c (c.regValue .rdx) y)
      (fun c u => MontgomeryAt u (c.regValue .rdi) result))
    {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m start tick s t c}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (atCaller : Advances (returnBoundary initial) tick initial t)
    (atSite : P256At image v tick site.layout.pc (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (atSP : stackPtr t = stackPtr s-1944)
    (push : Advances (returnBoundary initial) 1 t c)
    (nested : BinaryFieldPre c (returnBoundary initial) site.layout.entry site.layout.reserve)
    (choice : control (c.regValue .rcx))
    (left : MontgomeryAt c (c.regValue .rsi) x) (right : MontgomeryAt c (c.regValue .rdx) y)
    (sp : stackPtr c = stackPtr s-1952) (retWord : (returnBoundary c).rip = site.layout.pc+5)
    (rsi : c.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.left)
    (rdx : c.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.layout.right)
    (rdi : c.regValue .rdi = site.layout.dest.address s)
    (inside : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ count u, Advances (returnBoundary initial) count c u ∧
      CalleeResult c u (returnBoundary initial) 32 site.layout.reserve ∧
      MontgomeryAt u (c.regValue .rdi) result ∧
      P256At image v ((tick+1)+count) (site.layout.pc+5) (fun _ => False) := by
  let key := p256Key image
  have stack := fun a (hit : (Stack.region s 3352).Contains a) => inside a (.inr hit)
  have pages : (Stack.region s 3352).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)
  obtain ⟨entered,_⟩ := StackPush.pushWithin key v rc ep call machine valid fp src outer pre.stack pages stack
    atSite (depth := 1944) (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans atCaller))
      rwa [eq]) (forWrapper image
        (fun body => StackPush.Registered body site.layout.pc site.layout.entry (.imm (site.layout.pc+5)))
        site.registered) past (by decide) (by decide)
  obtain ⟨lb,le,rb,re,sb,db⟩ := site.fits
  have l := ownedRegisterCovers w v rc ep call fp src nested.inputBounded
    (fun a hit => stack a (nestedRegisterRegion pre.stack rsi lb le hit))
  have r := ownedRegisterCovers w v rc ep call fp src nested.rightBounded
    (fun a hit => stack a (nestedRegisterRegion pre.stack rdx rb re hit))
  obtain ⟨count,u,run,frame,value,arrived⟩ := field w image args v rc ep call machine valid fp src (atCaller.trans push)
    entered ⟨nested,choice,left,right⟩
    (fun region mem => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact l
      · exact r)
    (fun a hit => by
      rcases hit with out | calleeStack
      · cases cut : site.layout.dest with
        | stack off =>
          rw [cut] at rdi db
          exact stack a (nestedRegisterRegion pre.stack rdi db.1 db.2 out)
        | output off =>
          rw [cut] at rdi db
          exact inside a (.inl (P256.Proofs.PublicPoint.Normalize.OutputSelect.output_sub pre rdi db a out))
      · exact stack a (nestedSubframe pre.stack sp sb calleeStack))
  exact ⟨count,u,run,frame,value,retWord ▸ arrived⟩

end NormalizeFieldSite
end ProvableZdr.Gate.CryptoBridge.P256Body
