import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.NestedStack
import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import P256.Proofs.Common.Instructions.CrossPageStore.Range

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Common.Instructions
attribute [local instance] bodyBindings

/-- The selector stages four words on the stack and copies the selected words back
to the output. Each copy keeps both addressing registers throughout. -/
inductive FieldCopy {text} (tbl : BodyTable text) (input output : BitVec 5) :
    Nat → BitVec 64 → BitVec 64 → Prop where
  | done {pc} : FieldCopy tbl input output 0 pc pc
  | load {n stop} (x : ScalarLoad) (off : Nat) (row : x.Registered tbl)
      (wide : x.bits = 64) (fit : off+8 ≤ 32)
      (address : ∀ r : RamState, x.addr r = BitVec.setWidth 64 r.GPR[gprIndex input] + BitVec.ofNat 64 off)
      (keep : ∃ row, tbl.lookup x.pc.toNat = some row ∧ ∀ k,
        Component.reg input ∉ (row.effect k).components ∧ Component.reg output ∉ (row.effect k).components)
      (tail : FieldCopy tbl input output n (x.pc+BitVec.ofNat 64 x.length) stop) :
      FieldCopy tbl input output (n+1) x.pc stop
  | store {n stop} (x : ScalarStore) (off : Nat) {value} (row : x.Registered tbl)
      (move : x.op = .move value) (wide : x.bits = 64) (fit : off+8 ≤ 32)
      (address : ∀ r : RamState, x.addr r = BitVec.setWidth 64 r.GPR[gprIndex output] + BitVec.ofNat 64 off)
      (keep : ∃ row, tbl.lookup x.pc.toNat = some row ∧ ∀ k,
        Component.reg input ∉ (row.effect k).components ∧ Component.reg output ∉ (row.effect k).components)
      (tail : FieldCopy tbl input output n (x.pc+BitVec.ofNat 64 x.length) stop) :
      FieldCopy tbl input output (n+1) x.pc stop

theorem FieldCopy.runKeeping {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first tick s count pc stop live input output}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ tick)
    (fromAddr toAddr : BitVec 64) (bounded : (MemoryRegion.mk fromAddr.toNat 32).Bounded)
    (allocated : (MemoryRegion.mk fromAddr.toNat 32).Allocated s.external)
    (cover : v.Covers (MemoryRegion.mk fromAddr.toNat 32))
    (writable : CrossPageStore.Writable s toAddr 32)
    (inside : ∀ i < 32, p256Owned w e (toAddr+BitVec.ofNat 64 i).toNat)
    (rows : FieldCopy (keyBodyTable w (p256Key image)) input output count pc stop)
    (base : P256At image v tick pc live)
    (pointers : ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after tick r p k →
      r.GPR[gprIndex input] = fromAddr ∧ r.GPR[gprIndex output] = toAddr) :
    P256At image v (tick+count) stop live ∧
    ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (tick+count) r p k →
      r.GPR[gprIndex input] = fromAddr ∧ r.GPR[gprIndex output] = toAddr := by
  let key := p256Key image
  have keep {j ip next} (a : P256At image v j ip live) (b : P256At image v (j+1) next live)
      (ptr : ∀ {r p k}, KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial)
        v.watch initial (runnerRAM v) e.after j r p k →
        r.GPR[gprIndex input] = fromAddr ∧ r.GPR[gprIndex output] = toAddr)
      (row : ∃ row, (keyBodyTable w key).lookup ip.toNat = some row ∧ ∀ k,
        Component.reg input ∉ (row.effect k).components ∧ Component.reg output ∉ (row.effect k).components)
      {r p k} (here : KeyReach (keyBodyTable w key) (p256Owned w e) (returnBoundary initial)
        v.watch initial (runnerRAM v) e.after (j+1) r p k) :
      r.GPR[gprIndex input] = fromAddr ∧ r.GPR[gprIndex output] = toAddr := by
    obtain ⟨row, found, regs⟩ := row
    exact ⟨RegisterEffect.AtPC.keepRegister (reg := input) src a b (fun h => (ptr h).1)
      ⟨row,found,fun k => (regs k).1⟩ here,
      RegisterEffect.AtPC.keepRegister (reg := output) src a b (fun h => (ptr h).2)
      ⟨row,found,fun k => (regs k).2⟩ here⟩
  induction rows generalizing tick with
  | done => exact ⟨base,@pointers⟩
  | load x off row wide fit address regs _ ih =>
    have next := RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x row base (by
      intro r p k here
      rw [address, (pointers here).1, wide]
      exact here.regionOperand entered past bounded allocated cover fit)
    simpa only [Nat.add_succ, Nat.succ_add] using ih (Nat.le_succ_of_le past) next (keep base next pointers regs) @keep
  | store x off row move wide fit address regs _ ih =>
    have next : P256At image v (tick+1) (x.pc+BitVec.ofNat 64 x.length) live := by
      apply base.advance src
      intro r p k here i
      have addr : x.addr r = toAddr + BitVec.ofNat 64 off := by rw [address, (pointers here).2]; rfl
      have word := writable.add off fit
      have read := readable_of_grow word.toMemReadable (here.backedSince entered past)
      have wr : DataWritable r (x.addr r) (x.bits/8) := by rw [wide, addr]; exact ⟨read.low,read.mem,word.tables⟩
      obtain ⟨_,_,_,_,cur⟩ := here.cursor src
      have rd := base.paired.2 here
      have ready : KeyReady (ScalarStore.Incoming x.op live) r p k :=
        ⟨rd.ram,rd.shadow,rd.kernel,fun f h => rd.flags f h.1,fun f h => rd.shadowFlags f h.1⟩
      obtain ⟨t,q,u,owned,after,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
        (cur.fullCPU.rip.symm.trans (base.rip here)) ready
        (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
        (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) wr (by
          intro a hit
          obtain ⟨j,hj,rfl⟩ := hit
          rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
          rw [wide] at hj
          exact inside _ (by omega)) i
      exact ⟨t,q,u,owned,after,held.rip⟩
    simpa only [Nat.add_succ, Nat.succ_add] using ih (Nat.le_succ_of_le past) next (keep base next pointers regs) @keep

theorem FieldCopy.run {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m first tick s count pc stop live input output}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (entered : Advances (returnBoundary initial) first initial s) (past : first ≤ tick)
    (fromAddr toAddr : BitVec 64) (bounded : (MemoryRegion.mk fromAddr.toNat 32).Bounded)
    (allocated : (MemoryRegion.mk fromAddr.toNat 32).Allocated s.external)
    (cover : v.Covers (MemoryRegion.mk fromAddr.toNat 32))
    (writable : CrossPageStore.Writable s toAddr 32)
    (inside : ∀ i < 32, p256Owned w e (toAddr+BitVec.ofNat 64 i).toNat)
    (rows : FieldCopy (keyBodyTable w (p256Key image)) input output count pc stop)
    (base : P256At image v tick pc live)
    (pointers : ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after tick r p k →
      r.GPR[gprIndex input] = fromAddr ∧ r.GPR[gprIndex output] = toAddr) :
    P256At image v (tick+count) stop live :=
  (FieldCopy.runKeeping image v rc ep call machine valid fp src entered past fromAddr toAddr bounded allocated
    cover writable inside rows base pointers).1

local macro "copy_load " x:term " at " off:term : tactic => `(tactic|
  apply FieldCopy.load $x $off (ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl) rfl (by decide)
    (fun _ => rfl) ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩)
local macro "copy_store " x:term " at " off:term : tactic => `(tactic|
  apply FieldCopy.store $x $off (ScalarStore.register rfl ⟨rfl,rfl,rfl,rfl⟩ (by decide) rfl) rfl rfl (by decide)
    (fun _ => rfl) ⟨_,rfl,fun _ => ⟨of_decide_eq_true rfl,of_decide_eq_true rfl⟩⟩)

theorem selectInputCopy : FieldCopy table 6 4 8 0x11438b 0x1143ad := by
  copy_load ⟨0x11438b,4,.base 6 (.d8 24),64,0⟩ at 24
  copy_store ⟨0x11438f,5,.sib 4 none 0 (.d8 24),64,.move (.reg 0)⟩ at 24
  copy_load ⟨0x114394,4,.base 6 (.d8 16),64,0⟩ at 16
  copy_store ⟨0x114398,5,.sib 4 none 0 (.d8 16),64,.move (.reg 0)⟩ at 16
  copy_load ⟨0x11439d,3,.base 6 .none,64,0⟩ at 0
  copy_load ⟨0x1143a0,4,.base 6 (.d8 8),64,1⟩ at 8
  copy_store ⟨0x1143a4,5,.sib 4 none 0 (.d8 8),64,.move (.reg 1)⟩ at 8
  copy_store ⟨0x1143a9,4,.sib 4 none 0 .none,64,.move (.reg 0)⟩ at 0
  exact .done

theorem selectOutputCopy : FieldCopy table 4 3 8 0x1143bf 0x1143e1 := by
  copy_load ⟨0x1143bf,5,.sib 4 none 0 (.d8 24),64,0⟩ at 24
  copy_store ⟨0x1143c4,4,.base 3 (.d8 24),64,.move (.reg 0)⟩ at 24
  copy_load ⟨0x1143c8,5,.sib 4 none 0 (.d8 16),64,0⟩ at 16
  copy_store ⟨0x1143cd,4,.base 3 (.d8 16),64,.move (.reg 0)⟩ at 16
  copy_load ⟨0x1143d1,4,.sib 4 none 0 .none,64,0⟩ at 0
  copy_load ⟨0x1143d5,5,.sib 4 none 0 (.d8 8),64,1⟩ at 8
  copy_store ⟨0x1143da,4,.base 3 (.d8 8),64,.move (.reg 1)⟩ at 8
  copy_store ⟨0x1143de,3,.base 3 .none,64,.move (.reg 0)⟩ at 0
  exact .done

theorem inverseOutputCopy : FieldCopy table 4 3 8 0x114204 0x114226 := by
  copy_load ⟨0x114204,5,.sib 4 none 0 (.d8 24),64,0⟩ at 24
  copy_store ⟨0x114209,4,.base 3 (.d8 24),64,.move (.reg 0)⟩ at 24
  copy_load ⟨0x11420d,5,.sib 4 none 0 (.d8 16),64,0⟩ at 16
  copy_store ⟨0x114212,4,.base 3 (.d8 16),64,.move (.reg 0)⟩ at 16
  copy_load ⟨0x114216,4,.sib 4 none 0 .none,64,0⟩ at 0
  copy_load ⟨0x11421a,5,.sib 4 none 0 (.d8 8),64,1⟩ at 8
  copy_store ⟨0x11421f,4,.base 3 (.d8 8),64,.move (.reg 1)⟩ at 8
  copy_store ⟨0x114223,3,.base 3 .none,64,.move (.reg 0)⟩ at 0
  exact .done

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
