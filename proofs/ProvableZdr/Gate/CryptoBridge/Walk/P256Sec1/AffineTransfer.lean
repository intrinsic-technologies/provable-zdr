import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.AffineFieldCall
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.EquationSegments
import P256.Proofs.Sec1.Affine.Uncompressed.Output

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program P256.Proofs.Field
open P256.Proofs.Sec1 P256.Proofs.Sec1.Affine P256.Proofs.Sec1.Affine.Uncompressed.Curve
attribute [local instance] bodyBindings

open P256.Proofs.Sec1.Affine.Uncompressed P256.Proofs.Sec1.Affine.Uncompressed.Output
private abbrev OutputPosition {w : Wrapper} {key : (operation w).2.image ≠ .aesGcm} {e : Edge} {initial} (v : EntryView e.after initial)
    (s : RamState) (j : Nat) (pc : BitVec 64) : Prop :=
  StackAt (w := w) (key := key) v s j pc (fun _ => False) 760 ∧
  ∀ {r p k}, KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial) v.watch
    initial (runnerRAM v) e.after j r p k → r.regValue .rbx = s.regValue .rdi

private abbrev Keeps {text} (tbl : BodyTable text) (pc : BitVec 64) (reg : BitVec 5) : Prop :=
  ∃ row, tbl.lookup pc.toNat = some row ∧ ∀ k : KernelState, Component.reg reg ∉ (row.effect k).components

/-- Transfer the selected limbs, infinity bit and validity byte to the actual
80-byte callee destination. RBX and RSP survive each measured load and store. -/
theorem affineOutputTransfer
    {h e ret state initial f g n m first j s t bytes live}
    {w : Wrapper} {args : (operation w).1} (image : (operation w).2.image = .p256)
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ j)
    (toT : Advances (returnBoundary initial) j initial t) (pre : AffineDecodePre s (returnBoundary initial) bytes)
    (inside : ∀ a, (Stack.region s 3360).Contains a → outerFrame w e a)
    (destination : ∀ a, (registerRegion s .rdi 80).Contains a → outerFrame w e a)
    (size : bytes.size = 65) (tag : bytes.data[0]? = some 4)
    (stateT : Masked s t bytes) (base : BodyAt w key v j 0x110cc7 live) :
    ∃ u, Advances (returnBoundary initial) 18 t u ∧ Frame s u ∧ u.RIP = 0x110d22 ∧
      AffineResultAt u (s.regValue .rdi) (P256.Spec.Points.decodePoint bytes) ∧
      BodyAt w key v (j+18) 0x110d22 (fun _ => False) := by
  have start : OutputPosition (w := w) (key := key) v s j 0x110cc7 :=
    ⟨⟨nestedEntry base,fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact stateT.rsp⟩,
      fun here => by cases Option.some.inj (here.rawAdvances.1.symm.trans toT); exact stateT.output⟩
  have keep {k pc next} (pos : OutputPosition (w := w) (key := key) v s k pc)
      (after : BodyAt w key v (k+1) next (fun _ => False)) (sp : Keeps table pc 4) (rbx : Keeps table pc 3) :
      OutputPosition (w := w) (key := key) v s (k+1) next :=
    ⟨⟨after,RegisterEffect.AtPC.keepRegister src pos.1.atPC after pos.1.position
      (forWrapper image (fun tbl => Keeps tbl pc 4) sp)⟩,
      RegisterEffect.AtPC.keepRegister src pos.1.atPC after pos.2 (forWrapper image (fun tbl => Keeps tbl pc 3) rbx)⟩
  have load {k} (x : ScalarLoad) (disp : Nat) (pos : OutputPosition (w := w) (key := key) v s k x.pc)
      (row : x.Registered table) (address : ∀ a : RamState, x.addr a = stackPtr a+BitVec.ofNat 64 disp)
      (sp : Keeps table x.pc 4) (rbx : Keeps table x.pc 3) (pastK : first ≤ k)
      (off : disp ≤ 760) (fits : x.bits/8 ≤ 760-disp+8) :
      OutputPosition (w := w) (key := key) v s (k+1) (x.pc+BitVec.ofNat 64 x.length) := by
    apply keep pos _ sp rbx
    apply RegisterEffect.AtPC.loadCalleeSlot key v rc ep call machine valid fp src entered pastK pre.stack inside x
      (forWrapper image (fun tbl => x.Registered tbl) row) pos.1.atPC (offset := 760-disp) _ (by omega) fits
    intro r p q here
    rw [address]
    exact ScalarFrame.scalar_stack_address (pos.1.position here) (by decide) off
  have store {k} (x : ScalarStore) (off : Nat) (pos : OutputPosition (w := w) (key := key) v s k x.pc)
      {value : StoreSource x.bits} (row : x.Registered table) (move : x.op = .move value)
      (address : ∀ r : RamState, x.addr r = r.regValue .rbx+BitVec.ofNat 64 off)
      (sp : Keeps table x.pc 4) (rbx : Keeps table x.pc 3) (pastK : first ≤ k) (fits : off+x.bits/8 ≤ 80) :
      OutputPosition (w := w) (key := key) v s (k+1) (x.pc+BitVec.ofNat 64 x.length) := by
    apply keep pos _ sp rbx
    apply pos.1.atPC.advance src
    intro r p q here i
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have addr : x.addr r = s.regValue .rdi+BitVec.ofNat 64 off := (address r).trans (congrArg (· + _) (pos.2 here))
    have raw := (ScalarFrame.output_writable pre.toCalleePre (by decide) (here.backedSince entered pastK)).add off fits
    have write : DataWritable r (x.addr r) (x.bits/8) := addr ▸ ⟨raw.low,raw.mem,raw.tables⟩
    have rd := pos.1.atPC.paired.2 here
    have ready : KeyReady (ScalarStore.Incoming x.op (fun _ => False)) r p q :=
      ⟨rd.ram,rd.shadow,rd.kernel,fun f h => rd.flags f h.1,fun f h => rd.shadowFlags f h.1⟩
    obtain ⟨a,b,c,owned,endReady,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here
      (forWrapper image (fun tbl => x.Registered tbl) row) (cur.fullCPU.rip.symm.trans (pos.1.atPC.rip here)) ready
      (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
      (fun _ h => h.elim) write (fun a hit => destination _ (ScalarFrame.output_contains pre.toCalleePre fits (addr ▸ hit))) i
    exact ⟨a,b,c,owned,endReady,held.rip⟩
  have p1 := load ⟨0x110cc7,8,.sib 4 none 0 (.d32 152),64,0⟩ 152 start
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide) (by decide)
  have p2 := store ⟨0x110ccf,4,.base 3 (.d8 56),64,.move (.reg 0)⟩ 56 p1
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p3 := load ⟨0x110cd3,8,.sib 4 none 0 (.d32 144),64,0⟩ 144 p2
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide) (by decide)
  have p4 := store ⟨0x110cdb,4,.base 3 (.d8 48),64,.move (.reg 0)⟩ 48 p3
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p5 := load ⟨0x110cdf,8,.sib 4 none 0 (.d32 136),64,0⟩ 136 p4
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide) (by decide)
  have p6 := store ⟨0x110ce7,4,.base 3 (.d8 40),64,.move (.reg 0)⟩ 40 p5
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p7 := load ⟨0x110ceb,8,.sib 4 none 0 (.d32 128),64,0⟩ 128 p6
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide) (by decide)
  have p8 := store ⟨0x110cf3,4,.base 3 (.d8 32),64,.move (.reg 0)⟩ 32 p7
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p9 := load ⟨0x110cf7,5,.sib 4 none 0 (.d8 120),64,0⟩ 120 p8
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide) (by decide)
  have p10 := store ⟨0x110cfc,4,.base 3 (.d8 24),64,.move (.reg 0)⟩ 24 p9
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p11 := load ⟨0x110d00,5,.sib 4 none 0 (.d8 112),64,0⟩ 112 p10
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide) (by decide)
  have p12 := store ⟨0x110d05,4,.base 3 (.d8 16),64,.move (.reg 0)⟩ 16 p11
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p13 := load ⟨0x110d09,5,.sib 4 none 0 (.d8 96),64,0⟩ 96 p12
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide) (by decide)
  have p14 := load ⟨0x110d0e,5,.sib 4 none 0 (.d8 104),64,1⟩ 104 p13
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide) (by decide)
  have p15 := store ⟨0x110d13,4,.base 3 (.d8 8),64,.move (.reg 1)⟩ 8 p14
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p16 := store ⟨0x110d17,3,.base 3 .none,64,.move (.reg 0)⟩ 0 p15
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p17 := store ⟨0x110d1a,4,.base 3 (.d8 64),8,.move (.reg 15)⟩ 64 p16
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  have p18 := store ⟨0x110d1e,4,.base 3 (.d8 72),8,.move (.reg 5)⟩ 72 p17
    (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl (fun _ => rfl)
    ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ ⟨_,rfl,fun _ => of_decide_eq_true rfl⟩ (by omega) (by decide)
  obtain ⟨a,sixteen,transfer⟩ := transfer_coordinates_exact pre stateT
  obtain ⟨u,two,frame,ip,point⟩ := P256.Proofs.Sec1.Affine.Uncompressed.Output.finish_exact pre transfer size tag
  exact ⟨u,sixteen.trans two,frame,ip,point,p18.1.atPC⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
