import ProvableZdr.Gate.CryptoBridge.Walk.PublicOutputSelect
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import P256.Proofs.PublicPoint.Normalize.Finish.TailExact
import P256.Proofs.Program.ScalarFrame.Output
import P256.Proofs.Common.Instructions.CrossPageStore.Range

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.PublicPoint.Normalize
attribute [local instance] bodyBindings

private abbrev tagLoad : ScalarLoad := ⟨0x10eae4,8,.sib 4 none 0 (.d32 328),8,0⟩
private abbrev tagStore : ScalarStore := ⟨0x10eaf3,3,.base 3 (.d8 0x40),8,.move (.reg 0)⟩

/-- Pair the public-point routine from its selected coordinates through the
tag byte, the epilogue and its RET. The raw result is the one that
`finish_selected` describes, after exactly fifteen instructions. -/
theorem publicPointTail {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m start tick s t point}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (outer : Advances (returnBoundary initial) start initial s) (past : start ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t)
    (base : P256At image v tick 0x10eae1 (fun _ => False))
    (pre : CalleePre s (returnBoundary initial) 0x10e6f0 32 65 3352)
    (selected : Finish.Selected s t (returnBoundary initial) point)
    (inside : ∀ a, (registerRegion s .rdi 65).Contains a ∨ (Stack.region s 3352).Contains a → p256Owned w e a) :
    ∃ u, Advances (returnBoundary initial) 15 t u ∧ CalleeResult s u (returnBoundary initial) 65 3352 ∧
      P256.Proofs.Sec1.AffineAt u (s.regValue .rdi) point.toAffine ∧
      P256At image v (tick+15) (returnBoundary s).rip (fun _ => False) := by
  let key := p256Key image
  obtain ⟨_,⟨q,toQ,_,spQ⟩,⟨z,toZ,_,_,topZ⟩,u,toU,result,affine⟩ := Finish.tail_exact pre selected
  have contained : ∀ a, (Stack.region s 3352).Contains a → p256Owned w e a := fun a hit => inside a (.inr hit)
  have at0 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick r p k) : r = t :=
    RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
  -- neg bpl
  have s1 : P256At image v (tick+1) 0x10eae4 (fun _ => False) := base.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row))
    (fun _ h => h.elim)
  have sp1 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+1) r p k) : stackPtr r = stackPtr s - 1944 :=
    RegisterEffect.AtPC.keepRegister (reg := 4) src base s1 (fun prev => by rw [at0 prev]; exact selected.rsp)
      (forWrapper image (fun body => ∃ row, body.lookup 0x10eae1 = some row ∧
        ∀ k, Component.reg 4 ∉ (row.effect k).components) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
  have bx1 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+1) r p k) : r.regValue .rbx = s.regValue .rdi :=
    RegisterEffect.AtPC.keepRegister (reg := 3) src base s1 (fun prev => by rw [at0 prev]; exact selected.output)
      (forWrapper image (fun body => ∃ row, body.lookup 0x10eae1 = some row ∧
        ∀ k, Component.reg 3 ∉ (row.effect k).components) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
  -- movzx eax, byte [rsp+328]
  have s2 : P256At image v (tick+2) 0x10eaec (fun _ => False) :=
    RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src outer (by omega) pre.stack contained
      tagLoad (forWrapper image (fun body => tagLoad.Registered body) (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl))
      s1 (offset := 1616) (fun {r p k} here => by
        have addr : tagLoad.addr r = stackPtr r + BitVec.ofNat 64 328 := rfl
        rw [addr, sp1 here]
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl) (by decide) (by decide)
  have bx2 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+2) r p k) : r.regValue .rbx = s.regValue .rdi :=
    RegisterEffect.AtPC.keepRegister (reg := 3) src s1 s2 bx1
      (forWrapper image (fun body => ∃ row, body.lookup 0x10eae4 = some row ∧
        ∀ k, Component.reg 3 ∉ (row.effect k).components) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
  -- xor al, 1; and al, bpl; xor al, 1
  have s3 : P256At image v (tick+3) 0x10eaee (fun _ => False) := s2.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row))
    (fun _ h => h.elim)
  have bx3 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+3) r p k) : r.regValue .rbx = s.regValue .rdi :=
    RegisterEffect.AtPC.keepRegister (reg := 3) src s2 s3 bx2
      (forWrapper image (fun body => ∃ row, body.lookup 0x10eaec = some row ∧
        ∀ k, Component.reg 3 ∉ (row.effect k).components) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
  have s4 : P256At image v (tick+4) 0x10eaf1 (fun _ => False) := s3.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row))
    (fun _ h => h.elim)
  have bx4 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+4) r p k) : r.regValue .rbx = s.regValue .rdi :=
    RegisterEffect.AtPC.keepRegister (reg := 3) src s3 s4 bx3
      (forWrapper image (fun body => ∃ row, body.lookup 0x10eaee = some row ∧
        ∀ k, Component.reg 3 ∉ (row.effect k).components) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
  have s5 : P256At image v (tick+5) 0x10eaf3 (fun _ => False) := s4.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row))
    (fun _ h => h.elim)
  have bx5 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+5) r p k) : r.regValue .rbx = s.regValue .rdi :=
    RegisterEffect.AtPC.keepRegister (reg := 3) src s4 s5 bx4
      (forWrapper image (fun body => ∃ row, body.lookup 0x10eaf1 = some row ∧
        ∀ k, Component.reg 3 ∉ (row.effect k).components) ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩) here
  -- mov byte [rbx+64], al
  have s6 : P256At image v (tick+6) 0x10eaf6 (fun _ => False) := by
    have row := forWrapper (key := key) image (fun b => tagStore.Registered b)
      (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl)
    apply s5.advance src
    intro r p k here i
    have loc : tagStore.addr r = s.regValue .rdi + BitVec.ofNat 64 64 := by
      have addr : tagStore.addr r = r.regValue .rbx + BitVec.ofNat 64 64 := rfl
      rw [addr, bx5 here]
    have byte := (ScalarFrame.output_writable pre (by decide) (here.backedSince outer (by omega))).add 64
      (len := 1) (by decide)
    have wr : DataWritable r (tagStore.addr r) (tagStore.bits/8) := by
      rw [loc]
      exact ⟨byte.low,byte.mem,byte.tables⟩
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have ready := s5.paired.2 here
    have rd : KeyReady (ScalarStore.Incoming tagStore.op (fun _ => False)) r p k :=
      ⟨ready.ram,ready.shadow,ready.kernel,fun f h => ready.flags f h.1,fun f h => ready.shadowFlags f h.1⟩
    obtain ⟨t',q',u',owned,after,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
      (cur.fullCPU.rip.symm.trans (s5.rip here)) rd (by simp [ScalarStore.FlagInputEq,ScalarStore.flagInput])
      (by simp [ScalarStore.FlagInputEq,ScalarStore.flagInput]) (by simp [ScalarStore.Live]) wr
      (fun a hit => by
        obtain ⟨j,hj,rfl⟩ := hit
        have small : j = 0 := by change j < 1 at hj; omega
        subst small
        apply inside
        left
        rw [loc, BitVec.add_zero]
        exact memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) (show 64 < 65 by decide)) i
    exact ⟨t',q',u',owned,after,held.rip⟩
  -- mov rax, rbx; add rsp, 1896
  have s7 : P256At image v (tick+7) 0x10eaf9 (fun _ => False) := s6.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ .keep) (by check_register_row))
    (fun _ h => h)
  have s8 : P256At image v (tick+8) 0x10eb00 (fun _ => False) := s7.step key v rc ep call machine valid fp src
    (forWrapper image (fun body => RegisterEffect.Registered body _ _ (.write GuardOp.live)) (by check_register_row))
    (fun _ h => h.elim)
  have sp8 {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after (tick+8) r p k) : stackPtr r = stackPtr s - 48 := by
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans toQ)))
    rw [eq, spQ]
  -- six restores and RET
  obtain ⟨p9,sp9⟩ := RegisterEffect.AtPC.popWithin (tick := tick+8) (depth := 40)
    key v rc ep call machine valid fp src outer (by omega) pre.stack contained s8
    (forWrapper image (fun body => StackPop.Registered body 0x10eb00 1 3) (StackRow.register rfl rfl rfl))
    sp8 (by decide)
  obtain ⟨p10,sp10⟩ := RegisterEffect.AtPC.popWithin (tick := tick+9) (depth := 32)
    key v rc ep call machine valid fp src outer (by omega) pre.stack contained p9
    (forWrapper image (fun body => StackPop.Registered body 0x10eb01 2 12) (StackRow.register rfl rfl rfl))
    sp9 (by decide)
  obtain ⟨p11,sp11⟩ := RegisterEffect.AtPC.popWithin (tick := tick+10) (depth := 24)
    key v rc ep call machine valid fp src outer (by omega) pre.stack contained p10
    (forWrapper image (fun body => StackPop.Registered body 0x10eb03 2 13) (StackRow.register rfl rfl rfl))
    sp10 (by decide)
  obtain ⟨p12,sp12⟩ := RegisterEffect.AtPC.popWithin (tick := tick+11) (depth := 16)
    key v rc ep call machine valid fp src outer (by omega) pre.stack contained p11
    (forWrapper image (fun body => StackPop.Registered body 0x10eb05 2 14) (StackRow.register rfl rfl rfl))
    sp11 (by decide)
  obtain ⟨p13,sp13⟩ := RegisterEffect.AtPC.popWithin (tick := tick+12) (depth := 8)
    key v rc ep call machine valid fp src outer (by omega) pre.stack contained p12
    (forWrapper image (fun body => StackPop.Registered body 0x10eb07 2 15) (StackRow.register rfl rfl rfl))
    sp12 (by decide)
  obtain ⟨p14,sp14⟩ := RegisterEffect.AtPC.popWithin (tick := tick+13) (depth := 0)
    key v rc ep call machine valid fp src outer (by omega) pre.stack contained p13
    (forWrapper image (fun body => StackPop.Registered body 0x10eb09 1 5) (StackRow.register rfl rfl rfl))
    sp13 (by decide)
  refine ⟨u,toU,result,affine,?_⟩
  apply RegisterEffect.AtPC.returnWithin (depth := 0) key v rc ep call machine valid fp src outer (by omega)
    pre.stack contained p14 (forWrapper image (fun body => ∃ row, body.lookup 0x10eb0a = some row ∧
      row.bytes = [0xc3]) ⟨_,rfl,rfl⟩) _ (by decide) (inProgram_low pre.returnInProgram)
  intro r p k here
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans (path.trans toZ)))
  exact ⟨sp14 here, eq ▸ topZ⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
