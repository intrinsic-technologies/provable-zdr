import ProvableZdr.Gate.CryptoBridge.Walk.ArithmeticLoad
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import ProvableZdr.Gate.CryptoBridge.Walk.P256FieldEntry
import P256.Proofs.Field.Add.BodyPre

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

private def keepsInputs {text} (body : BodyTable text) (pc : BitVec 64) :=
  ∃ row, body.lookup pc.toNat = some row ∧ ∀ k, Component.reg 6 ∉ (row.effect k).components ∧
    Component.reg 2 ∉ (row.effect k).components

/-- The four-limb field addition reads both callee arguments at offsets
0, 8, 16 and 24. Each ADC uses the carry from the preceding limb. -/
theorem fieldAddSum {w : Wrapper} (image : (operation w).2.image = .p256)
    {args : (operation w).1} {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s)
    (pre : BinaryFieldPre s (returnBoundary initial) 0x113e10 16)
    (left : v.Covers (registerRegion s .rsi 32)) (right : v.Covers (registerRegion s .rdx 32)) :
    let key : (operation w).2.image ≠ .aesGcm := fun eq => by simp [image] at eq
    let inside := w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat
    let atPC := RegisterEffect.AtPC (keyBodyTable w key) inside (returnBoundary initial) v.watch initial (runnerRAM v) e.after
    atPC tick 0x113e10 (fun _ => False) → (∀ a, (Stack.region s 16).Contains a → inside a) →
    ∃ u t, Add.Entry s u (returnBoundary initial) ∧ Advances (returnBoundary initial) 8 u t ∧
      (Add.sumEffect u).Holds u t ∧ atPC (tick+10) 0x113e30 (fun _ => True) := by
  intro key inside atPC start contains
  obtain ⟨u,raw,p0⟩ := fieldAddEntry image v rc ep call machine valid fp src path pre start contains
  have toU := path.trans raw.execution
  have body := Add.body_pre pre raw.agrees raw.rip raw.rsp
  obtain ⟨t,eight,_,_,held,_⟩ := Add.sum_correct_checked (returnBoundary initial) pre.outerBoundary _
    (_root_.Crypto.BlockRow.ignore Add.sumRows).checked u raw.ready
    (programText_slice (programLoaded_codeIn raw.loaded) 0x13e12 Add.sumBytes (by decide) (by decide +kernel))
    ⟨body.rip,body.left,body.right⟩
  let origins (j : Nat) := ∀ {r p k}, KeyReach (keyBodyTable w key) inside (returnBoundary initial) v.watch
    initial (runnerRAM v) e.after (tick+j) r p k → r.regValue .rsi = s.regValue .rsi ∧ r.regValue .rdx = s.regValue .rdx
  have orig : origins 2 := by
    intro r p k here
    cases Option.some.inj (here.rawAdvances.1.symm.trans toU)
    exact ⟨raw.agrees.read (n := 64) (r := 6) (by simp [Add.prologueComponents]),
      raw.agrees.read (n := 64) (r := 2) (by simp [Add.prologueComponents])⟩
  have keep {j pc next a b} (first : atPC (tick+j) pc a) (last : atPC (tick+(j+1)) next b)
      (old : origins j) (kept : keepsInputs table pc) : origins (j+1) := by
    obtain ⟨row,lookup,away⟩ := forWrapper (key := key) image (fun body => keepsInputs body pc) kept
    intro r p k here
    exact ⟨RegisterEffect.AtPC.keepRegister (reg := 6) src first last (fun h => (old h).1)
        ⟨row,lookup, fun k => (away k).1⟩ here,
      RegisterEffect.AtPC.keepRegister (reg := 2) src first last (fun h => (old h).2)
        ⟨row,lookup,fun k => (away k).2⟩ here⟩
  have mov {j live off} (x : ScalarLoad) (row : x.Registered table) (bits : x.bits = 64)
      (addr : ∀ a : RamState, x.addr a = a.regValue .rdx + BitVec.ofNat 64 off) (fits : off+8 ≤ 32)
      (first : atPC (tick+j) x.pc live) (old : origins j) :
      atPC (tick+(j+1)) (x.pc + BitVec.ofNat 64 x.length) live := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x
      (forWrapper image (fun body => x.Registered body) row) first
    intro r p k here
    rw [addr,(old here).2,bits]
    exact here.regionOperand path (by omega) pre.rightBounded pre.rightAllocated right fits
  have alu {j live off} (x : ScalarLoad) (op : ArithmeticLoad) (row : ArithmeticLoad.Registered table x op)
      (addr : ∀ a : RamState, x.addr a = a.regValue .rsi + BitVec.ofNat 64 off) (fits : off+8 ≤ 32)
      (first : atPC (tick+j) x.pc live) (old : origins j) (carry : op.usesCarry = true → live .CF) :
      atPC (tick+(j+1)) (x.pc + BitVec.ofNat 64 x.length) (fun _ => True) := by
    apply ArithmeticLoad.step key v rc ep call machine valid fp src
      (forWrapper image (fun body => ArithmeticLoad.Registered body x op) row) carry first
    intro r p k here
    rw [addr,(old here).1]
    exact here.regionOperand path (by omega) pre.inputBounded pre.inputAllocated left fits
  have p1 := mov (j := 2) (off := 0) ⟨0x113e12,3,.base 2 .none,64,1⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p0 orig
  have o1 : origins 3 := keep p0 p1 orig ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩
  have p2 := alu (j := 3) (off := 0) ⟨0x113e15,3,.base 6 .none,64,1⟩ .add
    (ArithmeticLoad.register rfl rfl rfl rfl) (fun _ => rfl) (by decide) p1 o1 (by decide)
  have o2 : origins 4 := keep p1 p2 o1 ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩
  have p3 := mov (j := 4) (off := 8) ⟨0x113e18,4,.base 2 (.d8 8),64,8⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p2 o2
  have o3 : origins 5 := keep p2 p3 o2 ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩
  have p4 := alu (j := 5) (off := 8) ⟨0x113e1c,4,.base 6 (.d8 8),64,8⟩ .adc
    (ArithmeticLoad.register rfl rfl rfl rfl) (fun _ => rfl) (by decide) p3 o3 (fun _ => trivial)
  have o4 : origins 6 := keep p3 p4 o3 ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩
  have p5 := mov (j := 6) (off := 16) ⟨0x113e20,4,.base 2 (.d8 16),64,11⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p4 o4
  have o5 : origins 7 := keep p4 p5 o4 ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩
  have p6 := alu (j := 7) (off := 16) ⟨0x113e24,4,.base 6 (.d8 16),64,11⟩ .adc
    (ArithmeticLoad.register rfl rfl rfl rfl) (fun _ => rfl) (by decide) p5 o5 (fun _ => trivial)
  have o6 : origins 8 := keep p5 p6 o5 ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩
  have p7 := mov (j := 8) (off := 24) ⟨0x113e28,4,.base 2 (.d8 24),64,9⟩
    (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (fun _ => rfl) (by decide) p6 o6
  have o7 : origins 9 := keep p6 p7 o6 ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩
  have p8 := alu (j := 9) (off := 24) ⟨0x113e2c,4,.base 6 (.d8 24),64,9⟩ .adc
    (ArithmeticLoad.register rfl rfl rfl rfl) (fun _ => rfl) (by decide) p7 o7 (fun _ => trivial)
  exact ⟨u,t,raw,eight,held,p8⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
