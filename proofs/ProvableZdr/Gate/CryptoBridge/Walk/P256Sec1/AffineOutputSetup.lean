import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineFieldCall
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.EquationSegments
import P256.Proofs.Sec1.Affine.Uncompressed.Output

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Field
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Curve
attribute [local instance] bodyBindings

open P256.Proofs.Sec1.Affine.Uncompressed P256.Proofs.Sec1.Affine.Uncompressed.Output
open scoped StackBlock

private theorem resultCopies : StackBlock table 760 3360 16 0x110bfc 0x110c64 := by
  stack_load ⟨0x110bfc,8,.sib 4 none 0 (.d32 568),64,1⟩ at 568
  stack_store ⟨0x110c04,5,.sib 4 none 0 (.d8 72),64,.move (.reg 1)⟩ at 72
  stack_load ⟨0x110c09,8,.sib 4 none 0 (.d32 560),64,1⟩ at 560
  stack_store ⟨0x110c11,5,.sib 4 none 0 (.d8 64),64,.move (.reg 1)⟩ at 64
  stack_load ⟨0x110c16,8,.sib 4 none 0 (.d32 552),64,1⟩ at 552
  stack_store ⟨0x110c1e,5,.sib 4 none 0 (.d8 56),64,.move (.reg 1)⟩ at 56
  stack_load ⟨0x110c23,8,.sib 4 none 0 (.d32 544),64,1⟩ at 544
  stack_store ⟨0x110c2b,5,.sib 4 none 0 (.d8 48),64,.move (.reg 1)⟩ at 48
  stack_load ⟨0x110c30,8,.sib 4 none 0 (.d32 536),64,1⟩ at 536
  stack_store ⟨0x110c38,5,.sib 4 none 0 (.d8 40),64,.move (.reg 1)⟩ at 40
  stack_load ⟨0x110c3d,8,.sib 4 none 0 (.d32 528),64,1⟩ at 528
  stack_store ⟨0x110c45,5,.sib 4 none 0 (.d8 32),64,.move (.reg 1)⟩ at 32
  stack_load ⟨0x110c4a,8,.sib 4 none 0 (.d32 512),64,1⟩ at 512
  stack_load ⟨0x110c52,8,.sib 4 none 0 (.d32 520),64,2⟩ at 520
  stack_store ⟨0x110c5a,5,.sib 4 none 0 (.d8 24),64,.move (.reg 2)⟩ at 24
  stack_store ⟨0x110c5f,5,.sib 4 none 0 (.d8 16),64,.move (.reg 1)⟩ at 16
  exact .stop

private theorem constantSetup : StackBlock table 760 3360 10 0x110c64 0x110c92 := by
  stack_store ⟨0x110c64,5,.sib 4 none 0 (.d8 80),8,.move (.imm 0)⟩ at 80
  stack_store ⟨0x110c69,4,.sib 4 none 0 (.d8 88),8,.move (.reg 0)⟩ at 88
  stack_reg 0x110c70
  stack_reg 0x110c73
  stack_reg 0x110c76
  stack_reg 0x110c7b
  stack_reg 0x110c83
  stack_reg 0x110c88
  stack_reg 0x110c8b
  stack_reg 0x110c92
  exact .stop

private theorem chooseOutputX : StackBlock table 760 3360 4 0x110c95 0x110ca4 := by
  stack_reg 0x110c9a
  stack_reg 0x110c9f
  stack_reg 0x110ca2
  stack_reg 0x110ca4
  exact .stop

private theorem chooseOutputY : StackBlock table 760 3360 4 0x110ca9 0x110cbe := by
  stack_reg 0x110cb1
  stack_reg 0x110cb9
  stack_reg 0x110cbc
  stack_reg 0x110cbe
  exact .stop

/-- Prepare the affine result buffers and copy the 72-byte identity value
from the measured read-only data into the decoder's stack. -/
theorem affineOutputPrepared
    {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (stateT : Validated s t bytes) (base : BodyAt w key v j 0x110bfc live) :
    ∃ u, Advances (returnBoundary initial) 35 t u ∧ Prepared s u bytes ∧
      BodyAt w key v (j+35) 0x110c95 (fun _ => False) := by
  obtain ⟨a,sixteen,copied⟩ := copy_coordinates_exact pre stateT
  obtain ⟨⟨b,ten,ip,si,di,loop⟩,u,nineteen,prepared⟩ := prepare_exact pre copied
  have loc : StackAt (w := w) (key := key) v s j 0x110bfc live 760 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact stateT.rsp⟩
  have segment {k pc next n flags} (row : StackBlock table 760 3360 n pc next) (later : first ≤ k)
      (pos : StackAt (w := w) (key := key) v s k pc flags 760) :=
    StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside
      (pre.avoids _ (by simp)) (by decide) (by decide)
      (forWrapper image (fun tbl => StackBlock tbl 760 3360 n pc next) row) later pos
  have p16 := segment resultCopies past loc
  have p26 := segment constantSetup (by omega) p16
  have loaded : ProgramLoaded initial := by
    have h := keyLoadedAtEntry valid
    cases w <;> first | exact h | contradiction
  have repeatRow : CopyRepeat.CopyRepeatRow table .words 0x110c92 := ⟨_,rfl,rfl,rfl,rfl⟩
  have endAt : BodyAt w key v (j+35) 0x110c95 (fun _ => False) := by
    apply CopyRepeat.copyPhasePrefix key v rc ep call machine valid fp src .words (count := 9)
      (forWrapper image (fun tbl => CopyRepeat.CopyRepeatRow tbl .words 0x110c92) repeatRow)
      p26.atPC ((toT.trans sixteen).trans ten) ip loop.counter (fun _ => loop)
    · exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x10c92 (by decide))
    · exact boundary_ne_program pre.outerBoundary (inProgram_of_textOffset 0x10c95 (by decide))
    · intro i hi
      have short : i < 72 := hi
      change v.watch (b.regValue .rsi+BitVec.ofNat 64 i)
      rw [si]
      have idx : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
      have addr : ((0x202df8 : BitVec 64) + BitVec.ofNat 64 i).toNat = 0x202df8+i := by
        rw [BitVec.toNat_add_of_lt (by rw [idx]; change 0x202df8+i < 2^64; omega),idx]; rfl
      apply fp.ram
      · rw [addr]; omega
      · right; rw [addr]; omega
      · exact (identity_readable loaded).mem i short
    · intro i hi
      apply inside
      exact ScalarFrame.stack_contains pre.toCalleePre (offset := 592) (len := 72) (by decide) (by decide)
        ⟨i,hi,by change b.regValue .rdi+_ = _; rw [di]; rfl⟩
  exact ⟨u,sixteen.trans nineteen,prepared,endAt⟩

/-- Choose each coordinate using the same saved validity byte, then turn
its complement into the output infinity bit. -/
theorem affineOutputSelected (select : FieldSelectRows)
    {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (stateT : Prepared s t bytes) (base : BodyAt w key v j 0x110c95 live) :
    ∃ n u, Advances (returnBoundary initial) n t u ∧ Masked s u bytes ∧
      BodyAt w key v (j+n) 0x110cc7 (fun _ => False) := by
  have segment {k pc next n flags} (row : StackBlock table 760 3360 n pc next) (later : first ≤ k)
      (pos : StackAt (w := w) (key := key) v s k pc flags 760) :=
    StackBlock.runWithin key v rc ep call machine valid fp src entered pre.stack inside
      (pre.avoids _ (by simp)) (by decide) (by decide)
      (forWrapper image (fun tbl => StackBlock tbl 760 3360 n pc next) row) later pos
  have loc : StackAt (w := w) (key := key) v s j 0x110c95 live 760 :=
    ⟨base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact stateT.rsp⟩
  have atX := segment chooseOutputX past loc
  obtain ⟨a,four,sa,argsX,finishX⟩ := select_x_args pre stateT
  obtain ⟨nx,b,runX,sb,ipB,x,rx,bx,_,pairedB⟩ := affineBinary (select (P256.Proofs.Sec1.Affine.Uncompressed.valid bytes)) firstSite
    image key v rc ep call machine valid fp src entered (by omega) (toT.trans four) pre inside sa
    argsX.ip argsX.left argsX.right argsX.dest argsX.zero argsX.candidate argsX.choice atX.atPC
    (StackPush.register rfl rfl rfl)
  have chosenX := finishX b sb ipB x rx bx
  have toB := (toT.trans four).trans runX
  have locB : StackAt (w := w) (key := key) v s (j+4+nx) 0x110ca9 (fun _ => False) 760 :=
    ⟨pairedB,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toB); exact sb.rsp⟩
  have atY := segment chooseOutputY (by omega) locB
  obtain ⟨c,fourC,sc,argsY,finishY⟩ := select_y_args pre chosenX
  obtain ⟨ny,d,runY,sd,ipD,y,ry,byKeep,_,pairedD⟩ := affineBinary (select (P256.Proofs.Sec1.Affine.Uncompressed.valid bytes)) secondSite
    image key v rc ep call machine valid fp src entered (by omega) (toB.trans fourC) pre inside sc
    argsY.ip argsY.left argsY.right argsY.dest argsY.zero argsY.candidate argsY.choice atY.atPC
    (StackPush.register rfl rfl rfl)
  have chosenY := finishY d sd ipD y ry byKeep
  obtain ⟨u,one,endState⟩ := mask pre chosenY
  have row : RegisterEffect.DeadRow table 0x110cc3 0x110cc7 :=
    RegisterEffect.deadRow rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => of_decide_eq_true rfl) rfl
  have locD : StackAt (w := w) (key := key) v s (j+4+nx+4+ny) 0x110cc3 (fun _ => False) 760 :=
    ⟨pairedD,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans ((toB.trans fourC).trans runY)); exact sd.rsp⟩
  have tail := segment (.reg row .stop) (by omega) locD
  exact ⟨4+nx+4+ny+1,u,(((four.trans runX).trans fourC).trans runY).trans one,endState,
    by simpa only [Nat.add_assoc] using tail.atPC⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
