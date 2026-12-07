import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Steps
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.LookupCall
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRanges
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.FieldSelect

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Field P256.Proofs.Projective.Multiply.Machine.Lookup
open Scanning
attribute [local instance] bodyBindings

abbrev atRow {w : Wrapper} (image : (operation w).2.image = .p256) {e : Edge} {initial}
    (v : EntryView e.after initial) (tick off : Nat) : Prop :=
  P256At image v tick (Extracted.textAddress + BitVec.ofNat 64 off) (fun _ => False)

private theorem selectPush {off : Nat} (member : off ∈ selectSites) :
    StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) 0x114380
      (.imm (Extracted.textAddress+BitVec.ofNat 64 off+5)) := by
  simp only [selectSites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact StackPush.register rfl rfl rfl

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first s} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1044a0 768 96 496)
    (inside : ∀ a, (Stack.region s 496).Contains a → p256Owned w e a)
    (covered : v.Covers (registerRegion s .rsi 768))

include rc ep call machine valid fp src entered pre inside in
theorem pushAt {tick t target off}
    (path : Advances (returnBoundary initial) tick s t) (frame : FrameState s t)
    (row : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 off) target
      (.imm (Extracted.textAddress+BitVec.ofNat 64 off+5)))
    (atCall : atRow image v (first+tick) off) : P256At image v (first+tick+1) target (fun _ => False) := by
  let key := p256Key image
  apply (StackPush.pushWithin key v rc ep call machine valid fp src entered pre.stack
    (fun a ha hp => pre.avoids _ (by simp) a ha (.inr hp)) inside atCall (depth := 360) ?_
    (forWrapper image (fun tbl => StackPush.Registered tbl _ target _) row) (by omega) (by decide) (by decide)).1
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans path))
  exact frame.rsp

include rc ep call machine valid fp src pre inside in
theorem selectChild {tick c x y retPC} {take : Bool}
    (site : StackCallSite 0x114380 32 128)
    (path : Advances (returnBoundary initial) tick initial c)
    (pushed : P256At image v tick 0x114380 (fun _ => False)) (sp : stackPtr c = stackPtr s-368)
    (retEq : (returnBoundary c).rip = retPC)
    (si : c.regValue .rsi = stackPtr s-BitVec.ofNat 64 site.layout.inputOffset)
    (di : c.regValue .rdi = stackPtr s-BitVec.ofNat 64 site.layout.outputOffset)
    (cp : BinaryFieldPre c (returnBoundary initial) 0x114380 128)
    (choice : c.regValue .rcx = if take then 1 else 0)
    (leftVal : MontgomeryAt c (c.regValue .rsi) x) (rightVal : MontgomeryAt c (c.regValue .rdx) y)
    (rightRead : v.Covers (registerRegion c .rdx 32)) :
    ∃ n u, Advances (returnBoundary initial) n c u ∧ CalleeResult c u (returnBoundary initial) 32 128 ∧
      MontgomeryAt u (c.regValue .rdi) (if take then y else x) ∧ P256At image v (tick+n) retPC (fun _ => False) := by
  have leftBound := site.layout.inputAbove
  have destBound := site.layout.outputAbove
  rw [site.stack] at leftBound destBound
  have ownsL := fun a (hit : (registerRegion c .rsi 32).Contains a) =>
    inside a (nestedRegisterRegion pre.stack si (by omega) site.layout.inputEnd hit)
  have ownsD := fun a (hit : (registerRegion c .rdi 32).Contains a) =>
    inside a (nestedRegisterRegion pre.stack di (by omega) site.layout.outputEnd hit)
  obtain ⟨count,u,run,result,value,arrived⟩ := Sec1.fieldSelectRows take x y w image args v rc ep call machine valid fp src
    path pushed ⟨cp,by rw [choice]; cases take <;> rfl,leftVal,rightVal⟩
    (by
      intro region mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact ownedRegisterCovers w v rc ep call fp src cp.inputBounded ownsL
      · exact rightRead)
    (fun a hit => hit.elim (ownsD a) (fun h => inside a (nestedSubframe pre.stack sp (by decide) h)))
  refine ⟨count,u,run,result,value,?_⟩
  simpa only [retEq] using arrived

include rc ep call machine valid fp src entered pre inside covered in
theorem selectExternal {tick t}
    {x y : Nat} {select : Bool}
    (frame : FrameState s t)
    (site : StackCallSite 0x114380 32 128)
    (member : site.codeOffset ∈ selectSites) (path : Advances (returnBoundary initial) tick s t)
    (atSite : atRow image v (first+tick) site.codeOffset) (rightOffset : Nat) (rightBound : rightOffset + 32 ≤ 768)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = s.regValue .rsi + BitVec.ofNat 64 rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt s (s.regValue .rsi + BitVec.ofNat 64 rightOffset) y)
    (choice : t.regValue .rcx = if select then 1 else 0) :
    ∃ fuel u, Advances (returnBoundary initial) fuel t u ∧ atRow image v (first+(tick+fuel)) (site.codeOffset+5) ∧ FrameState s u ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset + (5 : BitVec 64) ∧
      MontgomeryAt u (stackPtr s - BitVec.ofNat 64 site.layout.outputOffset) (if select then y else x) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 360 → len ≤ offset + 8 →
        (offset + 32 ≤ site.layout.outputOffset ∨ site.layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) := by
  have pushed := pushAt image v rc ep call machine valid fp src entered pre inside path frame (selectPush member) atSite
  apply external_binary_call_tracked (op := fun x y => if select then y else x)
    (fun n => atRow image v (first+(tick+n)) (site.codeOffset+5)) pre frame site rightOffset rightBound
    ?_ rip input right output hx hy
  intro c one child retEq si dx di cp control leftVal rightVal
  have tableRead : v.Covers (registerRegion c .rdx 32) := by
    have low : (s.regValue .rsi).toNat+768 < 2^32 := pre.inputBounded
    intro i
    have short : i.val < 32 := i.isLt
    have h := covered ⟨rightOffset+i.val,by change rightOffset+i.val < 768; omega⟩
    change v.watch (BitVec.ofNat 64 ((c.regValue .rdx).toNat+i.val))
    rw [dx,toNat_add_ofNat _ _ (by omega),Nat.add_assoc]
    exact h
  obtain ⟨n,u,run,result,value,returned⟩ := selectChild image v rc ep call machine valid fp src pre inside site
    ((entered.trans path).trans one) pushed child.rsp retEq si di cp (control.trans choice) leftVal rightVal tableRead
  refine ⟨n,u,run,result,value,?_⟩
  have stopEq : Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5 =
      Extracted.textAddress+BitVec.ofNat 64 (site.codeOffset+5) := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [stopEq] at returned
  simpa only [atRow,Nat.add_assoc] using returned

end
end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk.LookupWalk
