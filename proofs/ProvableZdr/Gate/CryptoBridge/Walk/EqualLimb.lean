import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import P256.Proofs.SecretKeyFromBytes.Scalar.Equal.Loop
import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.StackRegisterBlock
import ProvableZdr.Gate.CryptoBridge.Walk.StackLoad
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.SecretKeyFromBytes.Scalar
attribute [local instance] bodyBindings

private abbrev loadLimb (pc : BitVec 64) (base : BitVec 4) (dst : BitVec 5) : ScalarLoad :=
  ⟨pc,4,.sib base (some 8) 3 .none,64,dst⟩

private theorem limbAddress (s : RamState) (base : BitVec 4) (next : BitVec 64) :
    (AddrMode.sib base (some 8) 3 .none).addr s next = Equal.loopAddress s (base.setWidth 5) := by
  change (_ + _) + 0 = _ + (_ + 0)
  exact BitVec.add_assoc _ _ _

private theorem rightAfterFirst {callee t boundary j} (pre : Equal.Pre callee boundary)
    (st : Equal.LoopState callee t boundary j) (inside : j < 4) :
    ∃ q, Advances boundary 1 t q ∧ Equal.loopAddress q 2 = Equal.loopAddress t 2 := by
  have read := (P256.Proofs.Common.Memory.memReadable_sub pre.left (8*j) 8 (by omega)).of_external_eq st.memory
  obtain ⟨q,one,_,eff⟩ := (mov_r64_m64_effect_step 0x119290 0x4e (by simp [RexWPrefix])
    9 (.sib 7 (some 8) 3 .none) (by decide +kernel) rfl rfl).advances st.ready
    (programText_slice (programLoaded_codeIn (st.loaded pre.loaded)) 0x19290 _ (by decide) (by decide +kernel))
    ⟨by simpa [inside] using st.rip, by
      rw [limbAddress]
      change MemReadable t (Equal.loopAddress t 7) 8
      rw [(st.address inside).1]
      exact read⟩
    (boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x19294 (by decide)))
  have frame : AgreesExcept [.reg 9,.rip] t q := eff.agrees
  refine ⟨q,one,?_⟩
  change q.regValue .rdx + ((q.regValue .r8 <<< 3) + 0) = t.regValue .rdx + ((t.regValue .r8 <<< 3) + 0)
  have dx : q.regValue .rdx = t.regValue .rdx := frame.read (n:=64) (r:=2) (by simp)
  have idx : q.regValue .r8 = t.regValue .r8 := frame.read (n:=64) (r:=8) (by simp)
  rw [dx,idx]
  rfl

private theorem equalLimbAfterLoads {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial callee t j tick f g n m }
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial t)
    (pre : Equal.Pre callee (returnBoundary initial)) (st : Equal.LoopState callee t (returnBoundary initial) j)
    (inside : j < 4) (atMove : P256At image v (tick+3) 0x11929b (fun _ => False)) :
    ∃ u, Advances (returnBoundary initial) 8 t u ∧ Equal.LoopState callee u (returnBoundary initial) (j+1) ∧
      P256At image v (tick+8) (if j+1 < 4 then 0x119290 else 0x1192aa) := by
  let key := p256Key image
  have cleared : P256At image v (tick+4) 0x11929e (fun _ => False) := atMove.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.keep)) (by check_register_row)) (fun _ h => h)
  have test : P256At image v (tick+5) 0x1192a1 := cleared.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row)) (fun _ h => h)
  have moved : P256At image v (tick+6) 0x1192a5 := test.guard key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.cmov64 5 0 1))
      (GuardOp.register rfl (by unfold GuardOp.CheckedOperands; decide) rfl rfl)) (fun _ => rfl)
  have cmp : P256At image v (tick+7) 0x1192a8 := moved.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write (fun _ => True))) (by check_register_row)) (fun _ _ => trivial)
  obtain ⟨u,eight,after⟩ := Equal.loop_iteration_exact pre st inside
  exact ⟨u,eight,after,cmp.guardTo key v rc ep call machine valid fp src
    (forWrapper image (fun body => GuardOp.Registered body _ (.branch (.conditional 5) 2 ((0xe6 : BitVec 8).signExtend 64)))
      (GuardOp.register rfl ⟨by decide,by decide⟩ rfl rfl)) ⟨u,path.trans eight,after.rip⟩⟩

/-- Pair both indexed stack loads and the equality test of a single limb.
Its conditional back edge agrees on all three machines. -/
theorem equalLimbRows {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial callee t j tick f g n m depth leftDepth rightDepth}
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : P256At image v tick 0x119290) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Equal.Pre callee (returnBoundary initial)) (st : Equal.LoopState callee t (returnBoundary initial) j)
    (sp : stackPtr callee = stackPtr initial - BitVec.ofNat 64 depth) (di : callee.regValue .rdi = stackPtr initial - BitVec.ofNat 64 leftDepth)
    (dx : callee.regValue .rdx = stackPtr initial - BitVec.ofNat 64 rightDepth) (leftBound : 24 ≤ leftDepth ∧ leftDepth ≤ w.stackBudget)
    (rightBound : 24 ≤ rightDepth ∧ rightDepth ≤ w.stackBudget) (inside : j < 4) :
    ∃ u, Advances (returnBoundary initial) 8 t u ∧ Equal.LoopState callee u (returnBoundary initial) (j+1) ∧
      P256At image v (tick+8) (if j+1 < 4 then 0x119290 else 0x1192aa) := by
  let key := p256Key image
  have offset (off : Nat) (bound : 8*j ≤ off) :
      stackPtr initial - BitVec.ofNat 64 off + BitVec.ofNat 64 (8*j) =
        stackPtr initial - BitVec.ofNat 64 (off-8*j) := by
    calc
      _ = stackPtr initial - BitVec.ofNat 64 ((off-8*j)+8*j) + BitVec.ofNat 64 (8*j) :=
        congrArg (fun n => stackPtr initial - BitVec.ofNat 64 n + BitVec.ofNat 64 (8*j)) (by omega)
      _ = _ := by rw [BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_add_cancel]
  have leftAddress : (loadLimb 0x119290 7 9).addr t = stackPtr initial - BitVec.ofNat 64 (leftDepth-8*j) := by
    rw [ScalarLoad.addr,limbAddress]
    change Equal.loopAddress t 7 = _
    rw [(st.address inside).1,di]
    exact offset leftDepth (by omega)
  obtain ⟨q,one,rightBase⟩ := rightAfterFirst pre st inside
  have rightAddress : (loadLimb 0x119294 2 10).addr q = stackPtr initial - BitVec.ofNat 64 (rightDepth-8*j) := by
    rw [ScalarLoad.addr,limbAddress]
    change Equal.loopAddress q 2 = _
    rw [rightBase,(st.address inside).2,dx]
    exact offset rightDepth (by omega)
  have left := RegisterEffect.AtPC.stackLoad key v rc ep call machine valid fp src (loadLimb 0x119290 7 9)
    base (forWrapper image (fun body => (loadLimb 0x119290 7 9).Registered body)
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) ⟨t,path,leftAddress⟩
    (by change leftDepth-8*j ≤ w.stackBudget; omega) (by change 8 ≤ _+8; omega)
  have right := RegisterEffect.AtPC.stackLoad key v rc ep call machine valid fp src (loadLimb 0x119294 2 10)
    left (forWrapper image (fun body => (loadLimb 0x119294 2 10).Registered body)
      (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) ⟨q,path.trans one,rightAddress⟩
    (by change rightDepth-8*j ≤ w.stackBudget; omega) (by change 8 ≤ _+8; omega)
  have started : StackPush.Located (keyBodyTable w key) (p256Owned w e) _ _ _ _ _ tick GuardOp.live 0x119290 depth :=
    ⟨base.paired,fun here => by
      have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
      rw [eq]
      exact ⟨by simpa [inside] using st.rip,st.rsp.trans sp⟩⟩
  have l := left.withStack src started (forWrapper image (fun body => RegisterEffect.PreservesStack body 0x119290)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  have r := right.withStack src l (forWrapper image (fun body => RegisterEffect.PreservesStack body 0x119294)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩)
  have inc : RegisterEffect.DeadRow table 0x119298 0x11929b := RegisterEffect.deadRow rfl rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl
  have incremented := RegisterEffect.DeadRow.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.DeadRow body 0x119298 0x11929b) inc) r
  have atMove : P256At image v (tick+3) 0x11929b (fun _ => False) :=
    ⟨incremented.paired,fun here => (incremented.position here).1⟩
  exact equalLimbAfterLoads image v rc ep call machine valid fp src path pre st inside atMove

theorem equalMemoryLimbRows {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial callee t j tick f g n m }
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : P256At image v tick 0x119290) (path : Advances (returnBoundary initial) tick initial t)
    (pre : Equal.Pre callee (returnBoundary initial)) (st : Equal.LoopState callee t (returnBoundary initial) j)
    {first s outerPC} (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ tick)
    (outer : CalleePre s (returnBoundary initial) outerPC 32 32 32)
    (left : v.Covers (registerRegion s .rdi 32)) (right : v.Covers (registerRegion s .rsi 32))
    (di : callee.regValue .rdi = s.regValue .rdi) (dx : callee.regValue .rdx = s.regValue .rsi)
    (inside : j < 4) :
    ∃ u, Advances (returnBoundary initial) 8 t u ∧ Equal.LoopState callee u (returnBoundary initial) (j+1) ∧
      P256At image v (tick+8) (if j+1 < 4 then 0x119290 else 0x1192aa) := by
  let key := p256Key image
  have firstLoad := RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src (loadLimb 0x119290 7 9)
    (forWrapper image (fun body => (loadLimb 0x119290 7 9).Registered body) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) base (by
      intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans path)
      simp only [loadLimb,ScalarLoad.addr,limbAddress]
      change MemReadable t (Equal.loopAddress t 7) 8 ∧ ∀ i < 8, v.watch (Equal.loopAddress t 7+BitVec.ofNat 64 i)
      rw [(st.address inside).1,di]
      exact here.regionOperand entered past outer.outputBounded outer.outputAllocated left (by omega : 8*j+8 ≤ 32))
  obtain ⟨q,one,addr⟩ := rightAfterFirst pre st inside
  have secondLoad := RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src (loadLimb 0x119294 2 10)
    (forWrapper image (fun body => (loadLimb 0x119294 2 10).Registered body) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl)) firstLoad (by
      intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans (path.trans one))
      simp only [loadLimb,ScalarLoad.addr,limbAddress]
      change MemReadable q (Equal.loopAddress q 2) 8 ∧ ∀ i < 8, v.watch (Equal.loopAddress q 2+BitVec.ofNat 64 i)
      rw [addr,(st.address inside).2,dx]
      exact here.regionOperand entered (by omega) outer.inputBounded outer.inputAllocated right (by omega : 8*j+8 ≤ 32))
  have atMove : P256At image v (tick+3) 0x11929b (fun _ => False) :=
    RegisterEffect.DeadRow.atPC key v rc ep call machine valid fp src
      (forWrapper image (fun b => RegisterEffect.DeadRow b 0x119298 0x11929b)
        (RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl)) secondLoad
  exact equalLimbAfterLoads image v rc ep call machine valid fp src path pre st inside atMove

end ProvableZdr.Gate.CryptoBridge.P256Body
