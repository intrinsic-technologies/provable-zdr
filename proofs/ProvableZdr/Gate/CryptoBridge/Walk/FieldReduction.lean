import ProvableZdr.Gate.CryptoBridge.Walk.ReductionEntry
import ProvableZdr.Gate.CryptoBridge.Walk.ReductionArithmeticRows
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Field.Montgomery.Reduction.Return

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Montgomery.Reduction
attribute [local instance] bodyBindings

private theorem checkedBlock {w : Wrapper} (image : (operation w).2.image = .p256) {sb ob fromPtrs toPtrs count ip stop}
    (rows : Block table sb ob fromPtrs toPtrs count ip stop) :
    Block (keyBodyTable w (p256Key image)) sb ob fromPtrs toPtrs count ip stop :=
  forWrapper image (fun tbl => Block tbl sb ob fromPtrs toPtrs count ip stop) rows

theorem fieldReduction {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s) (pre : BinaryFieldPre s (returnBoundary initial) 0x113c10 56)
    (left : v.Covers (registerRegion s .rsi 32)) (right : v.Covers (registerRegion s .rdx 32))
    (stack : ∀ a, (Stack.region s 56).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi 32).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x113c10 (fun _ => False)) :
    P256At image v (tick+153) (returnBoundary s).rip (fun _ => False) := by
  let key := p256Key image
  obtain ⟨t,entry⟩ := entry_correct pre
  obtain ⟨atBody,loc⟩ := reductionEntry image v rc ep call machine valid fp src entered pre entry left stack base
  have memory := calleeMemory v rc ep call fp src pre.toCalleePre entry.rsp pre.rightBounded pre.rightAllocated
    (sb := 8) (by decide) (by decide) (by decide) left right stack output
  obtain ⟨u,bodyRun,ready,rip,frame,_⟩ := body_correct_exact pre.outerBoundary entry.ready (programLoaded_codeIn entry.loaded)
    (body_pre pre entry.agrees entry.rip entry.rsp)
  obtain ⟨⟨p,atPop,spP⟩,⟨r,atRet,spR,word⟩,_⟩ := finish_body_marked pre entry bodyRun ready rip frame
  have inputs := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image reductionInputs)
    (by omega) atBody loc
  have middle := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image reductionMiddle)
    (by omega) inputs.1 inputs.2
  have fourth := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image reductionFourth)
    (by omega) middle.1 middle.2
  have lo := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image reductionBorrowLow)
    (by omega) fourth.1 fourth.2
  have hi := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image reductionBorrowHigh)
    (by omega) lo.1 lo.2
  have stored := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image reductionCorrection)
    (by omega) hi.1 hi.2
  have pop : P256At image v (tick+146) 0x113dfd (fun _ => False) := stored.1.step key v rc ep call machine valid fp src
    (action := .write (fun _ => False)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ h => h)
  have a := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack pop (depth := 40)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x113dfd 1 3) (StackRow.register rfl rfl rfl))
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans atPop)); exact spP) (by decide)
  have b := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack a.1 (depth := 32)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x113dfe 2 12) (StackRow.register rfl rfl rfl))
    a.2 (by decide)
  have c := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack b.1 (depth := 24)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x113e00 2 13) (StackRow.register rfl rfl rfl))
    b.2 (by decide)
  have d := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack c.1 (depth := 16)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x113e02 2 14) (StackRow.register rfl rfl rfl))
    c.2 (by decide)
  have e1 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack d.1 (depth := 8)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x113e04 2 15) (StackRow.register rfl rfl rfl))
    d.2 (by decide)
  have last := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack e1.1 (depth := 0)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x113e06 1 5) (StackRow.register rfl rfl rfl))
    e1.2 (by decide)
  exact RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack last.1
    (depth := 0) (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x113e07 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans atRet)); exact ⟨by simpa using spR,word⟩)
    (by decide) (inProgram_low pre.returnInProgram)

end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
