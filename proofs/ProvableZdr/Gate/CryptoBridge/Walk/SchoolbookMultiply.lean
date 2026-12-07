import ProvableZdr.Gate.CryptoBridge.Walk.SchoolbookMemory
import ProvableZdr.Gate.CryptoBridge.Walk.SchoolbookArithmeticRows
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import P256.Proofs.Field.Schoolbook.Positions

namespace ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Field.Schoolbook
attribute [local instance] bodyBindings

private theorem checkedBlock {w : Wrapper} (image : (operation w).2.image = .p256) {sb ob fromPtrs toPtrs count ip stop}
    (rows : Block table sb ob fromPtrs toPtrs count ip stop) :
    Block (keyBodyTable w (p256Key image)) sb ob fromPtrs toPtrs count ip stop :=
  forWrapper image (fun tbl => Block tbl sb ob fromPtrs toPtrs count ip stop) rows

theorem schoolbookMultiply {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) tick initial s) (pre : SchoolbookPre s (returnBoundary initial))
    (left : v.Covers (registerRegion s .rsi 32)) (right : v.Covers (registerRegion s .rcx 32))
    (stack : ∀ a, (Stack.region s 136).Contains a → p256Owned w e a)
    (output : ∀ a, (registerRegion s .rdi 64).Contains a → p256Owned w e a)
    (base : P256At image v tick 0x11c960 (fun _ => False)) :
    P256At image v (tick+155) (returnBoundary s).rip (fun _ => False) := by
  let key := p256Key image
  obtain ⟨t,ctx,beginning⟩ := schoolbookPrologue image v rc ep call machine valid fp src entered pre stack base
  have atBody : P256At image v (tick+11) 0x11c982 carry := by
    refine ⟨⟨beginning.paired.1,?_⟩,beginning.rip⟩
    intro r q k here
    have rd := beginning.paired.2 here
    have live : ∀ f, carry f → GuardOp.live f := by intro f hf; cases hf; unfold GuardOp.live; decide
    exact ⟨rd.ram,rd.shadow,rd.kernel,fun f h => rd.flags f (live f h),fun f h => rd.shadowFlags f (live f h)⟩
  have memory := schoolbookMemory v rc ep call fp src ctx left right stack output
  have loc := schoolbookLocations image v entered ctx
  obtain ⟨⟨mid,atMid,atLeft⟩,⟨p,atPop,spP⟩,⟨r,atRet,spR,word⟩⟩ := body_positions ctx
  have product := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image schoolbookProducts)
    (by omega) atBody loc
  have lower := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image schoolbookLower)
    (by omega) product.1 product.2
  have restored : Located image v (schoolbookAddress s) [(4,.scratch),(7,.output),(6,.left)] (tick+75) := by
    intro pair hp q o k here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact lower.2 _ (by decide) here
    · exact lower.2 _ (by decide) here
    · cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans atMid))
      exact atLeft
  have joined := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image schoolbookRestore)
    (by omega) lower.1 restored
  have upper := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image schoolbookUpperProducts)
    (by omega) joined.1 joined.2
  have sums := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image schoolbookUpperSums)
    (by omega) upper.1 upper.2
  have stored := Block.run image v rc ep call machine valid fp src entered memory (checkedBlock image schoolbookStores)
    (by omega) sums.1 sums.2
  have moved : P256At image v (tick+147) 0x11cb73 (fun _ => False) := stored.1.step key v rc ep call machine valid fp src
    (action := .keep) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row)) (fun _ h => h.elim)
  have pop : P256At image v (tick+148) 0x11cb77 (fun _ => False) := moved.step key v rc ep call machine valid fp src
    (action := .write (fun _ => False)) (forWrapper image (fun tbl => RegisterEffect.Registered tbl _ _ _) (by check_register_row))
    (fun _ h => h)
  have a := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack pop (depth := 40)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x11cb77 1 3) (StackRow.register rfl rfl rfl))
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans atPop)); exact spP) (by decide)
  have b := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack a.1 (depth := 32)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x11cb78 2 12) (StackRow.register rfl rfl rfl))
    a.2 (by decide)
  have c := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack b.1 (depth := 24)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x11cb7a 2 13) (StackRow.register rfl rfl rfl))
    b.2 (by decide)
  have d := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack c.1 (depth := 16)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x11cb7c 2 14) (StackRow.register rfl rfl rfl))
    c.2 (by decide)
  have e1 := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack d.1 (depth := 8)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x11cb7e 2 15) (StackRow.register rfl rfl rfl))
    d.2 (by decide)
  have last := RegisterEffect.AtPC.popWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack e1.1 (depth := 0)
    (forWrapper image (fun tbl => StackPop.Registered tbl 0x11cb80 1 5) (StackRow.register rfl rfl rfl))
    e1.2 (by decide)
  exact RegisterEffect.AtPC.returnWithin key v rc ep call machine valid fp src entered (by omega) pre.stack stack last.1
    (depth := 0) (forWrapper image (fun tbl => ∃ row, tbl.lookup 0x11cb81 = some row ∧ row.bytes = [0xc3]) ⟨_,rfl,rfl⟩)
    (fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans (entered.trans atRet)); exact ⟨by simpa using spR,word⟩)
    (by decide) (inProgram_low pre.returnInProgram)

end ProvableZdr.Gate.CryptoBridge.P256Body.FieldWalk
