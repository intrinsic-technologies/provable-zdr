import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineBinary
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import P256.Proofs.Ecdh.PointAdd.Binary
import P256.Proofs.Ecdh.PointAdd.DoubleAfter
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd.Double

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Proofs.Program P256.Proofs.Program.ScalarFrame P256.Proofs.Field
open P256.Proofs.Projective.Add
attribute [local instance] bodyBindings

private theorem fieldDest {s child : RamState} {off reserve}
    (stack : Stack.Valid s 920) (addr : child.regValue .rdi = stackPtr s - BitVec.ofNat 64 off)
    (sp : stackPtr child = stackPtr s-640) (cap : 640+reserve ≤ 920)
    (fit : off ≤ 920) (extent : 32 ≤ off+8) {a : Nat}
    (hit : (registerRegion child .rdi 32).Contains a ∨ (Stack.region child reserve).Contains a) :
    (Stack.region s 920).Contains a := by
  rcases hit with out | frame
  · apply stack_buffer_contains stack fit extent
    simpa only [registerRegion,addr] using out
  · have bound := (stack_bounds stack).1
    have pos : (stackPtr s - 640).toNat = (stackPtr s).toNat - 640 := stack_sub_toNat stack (offset := 640) (by decide)
    have lower := frame.1
    have upper := frame.2
    rw [stack_region_end] at upper
    change (stackPtr child).toNat - reserve ≤ a at lower
    rw [sp,pos] at upper lower
    constructor
    · change (stackPtr s).toNat - 920 ≤ a
      omega
    · rw [stack_region_end]
      omega

section
variable {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m before s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (enter : Advances (returnBoundary initial) before initial s)
    (pre : CalleePre s (returnBoundary initial) 0x1051f0 96 96 920)
    (stack : ∀ a, (Stack.region s 920).Contains a → p256Owned w e a)

include rc ep call fp src pre stack in
private theorem fieldRead {child : RamState} {reg off}
    (addr : child.regValue reg = stackPtr s-BitVec.ofNat 64 off)
    (fit : off ≤ 920) (extent : 32 ≤ off+8) : v.Covers (registerRegion child reg 32) := by
  have limit := stack_bounds pre.stack
  have ss := stack_sub_toNat pre.stack (offset := off) fit
  intro i
  have short : i.val < 32 := i.isLt
  change v.watch (BitVec.ofNat 64 ((child.regValue reg).toNat + i.val))
  rw [addr,ss]
  apply ScalarStore.watchFootprint fp src (keyResidentAtEntry w v rc ep call fp)
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    apply stack
    constructor
    · change (stackPtr s).toNat-920 ≤ (stackPtr s).toNat-off+i.val
      omega
    · rw [stack_region_end]
      omega

include rc ep call machine valid fp src enter pre stack in
/-- Pair the pushed return address, both stack operands, the output and the entire
nested frame for any binary field call in projective addition. -/
theorem binaryFieldCall {tick t entry reserve op x y live} (provider : Sec1.BinaryFieldRows entry reserve (fun _ => True) op)
    (site : Call.BinaryCallSite entry reserve) (past : before ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t) (frame : FrameState s t 96 920 632)
    (atCall : P256At image v tick (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset) live)
    (row : StackPush.Registered table (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset) entry
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (right : t.regValue .rdx = stackPtr s - BitVec.ofNat 64 site.rightOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x)
    (hy : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.rightOffset) y) :
    ∃ n u, Advances (returnBoundary initial) n t u ∧
      P256At image v (tick+n) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False) ∧
      Call.BinaryResult op s t u site x y := by
  let key := p256Key image
  have pushed := StackPush.pushWithin key v rc ep call machine valid fp src enter pre.stack
    (fun a hit bad => pre.avoids _ (by simp) a hit (.inr bad)) stack atCall (depth := 632)
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact frame.rsp)
    (forWrapper image (fun b => StackPush.Registered b _ _ _) row) past (by decide) (by decide)
  apply Call.binaryTracked (atStep := fun n _ => P256At image v (tick+n)
    (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False)) pre frame site _ rip input right output hx hy
  intro a one effect sp si dx di child leftArg rightArg
  have lhs := site.layout.inputAbove
  have rhs := site.rightAbove
  have out := site.layout.outputAbove
  have cap := site.layout.capacity
  rw [site.stack] at lhs out cap
  have leftRead := fieldRead (w := w) v rc ep call fp src pre stack si (by omega) site.layout.inputEnd
  have rightRead := fieldRead (w := w) v rc ep call fp src pre stack dx (by omega) site.rightEnd
  obtain ⟨n,u,run,result,value,after⟩ := provider x y w image args v rc ep call machine valid fp src
    (path.trans one) (nestedEntry pushed.1) ⟨child,trivial,leftArg,rightArg⟩ (by
      intro region member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact leftRead
      · exact rightRead) (fun a hit => stack _ (fieldDest pre.stack di sp cap (by omega) site.layout.outputEnd hit))
  have retWord : (returnBoundary a).rip = Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5 := (callEffect_stack effect).1
  exact ⟨n,u,run,result,value,by simpa only [retWord,Nat.add_assoc] using after⟩

include rc ep call machine valid fp src enter pre stack in
/-- Pair the pushed return address, the doubling operand, output and nested frame in projective addition. -/
theorem doubleFieldCall {tick t x live}
    (site : Call.UnaryCallSite 0x1137f0 16) (past : before ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t) (frame : FrameState s t 96 920 632)
    (atCall : P256At image v tick (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset) live)
    (row : StackPush.Registered table (Extracted.textAddress + BitVec.ofNat 64 site.codeOffset) 0x1137f0
      (.imm (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5)))
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 site.layout.inputOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 site.layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 site.layout.inputOffset) x) :
    ∃ n u, Advances (returnBoundary initial) n t u ∧
      P256At image v (tick+n) (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False) ∧
      Call.DoubleResult s t u site x := by
  let key := p256Key image
  have pushed := StackPush.pushWithin key v rc ep call machine valid fp src enter pre.stack
    (fun a hit bad => pre.avoids _ (by simp) a hit (.inr bad)) stack atCall (depth := 632)
    (fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact frame.rsp)
    (forWrapper image (fun b => StackPush.Registered b _ _ _) row) past (by decide) (by decide)
  apply Call.unaryTracked (resultAt := fun u a => MontgomeryAt u a ((x+x)%P256.Spec.Operations.domain.p)) (atStep := fun n _ => P256At image v (tick+n)
    (Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5) (fun _ => False)) pre frame site.layout site.stack site.outputSaved site.codeOffset site.disp site.codeBound site.bytes site.target site.entryLow site.entryProgram _ rip input output hx
  intro a one effect sp si di child leftArg
  have lhs := site.layout.inputAbove
  have out := site.layout.outputAbove
  have cap := site.layout.capacity
  rw [site.stack] at lhs out cap
  have leftRead := fieldRead (w := w) v rc ep call fp src pre stack si (by omega) site.layout.inputEnd
  obtain ⟨n,u,run,result,value,after⟩ := fieldDoubleRows x w image args v rc ep call machine valid fp src
    (path.trans one) (nestedEntry pushed.1) ⟨child,leftArg⟩ (by
      intro region member
      have eq : region = registerRegion a .rsi 32 := by simpa using member
      exact eq ▸ leftRead) (fun a hit => stack _ (fieldDest pre.stack di sp cap (by omega) site.layout.outputEnd hit))
  have retWord : (returnBoundary a).rip = Extracted.textAddress+BitVec.ofNat 64 site.codeOffset+5 := (callEffect_stack effect).1
  exact ⟨n,u,run,result,value,by simpa only [retWord,Nat.add_assoc] using after⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
