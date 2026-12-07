import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.InputLoad
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open LinuxUserProofs.Bridge RegisterEffect
attribute [local instance] bodyBindings

abbrev Carry (f : StatusFlag) : Prop := f = .CF

/-- ADC and SETB use the same incoming carry bit on all three machines.
Every other input to these register instructions is a GPR. -/
structure CarryRow {text} (tbl : BodyTable text) (pc next : BitVec 64) (action : FlagResult) : Prop where
  row : ∃ row, tbl.lookup pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = (fun r => r.RIP = pc) ∧ row.guard = (fun k => k.RIP = pc) ∧
    (∀ r, (row.ramEffect r).rip = next) ∧
    (∃ compute : Bool → RamState → Effect,
      (∀ r, row.ramEffect r = compute (StatusFlags.ofRFLAGS r.RFLAGS).CF (registers r)) ∧
      (∀ k, row.effect k = compute (StatusFlags.ofRFLAGS k.RFLAGS).CF (registers k))) ∧
    (∀ r, action.checked (row.ramEffect r)) ∧ (∀ r, (row.ramEffect r).writes.all fullRegister = true) ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem CarryRow.register {text} {tbl : BodyTable text} {row pc next action}
    (compute : Bool → RamState → Effect) (found : tbl.lookup pc.toNat = some row)
    (guards : (row.ramGuard,row.guard) = (fun r => r.RIP = pc,fun k => k.RIP = pc))
    (ip : ∀ r, (row.ramEffect r).rip = next)
    (ram : ∀ r, row.ramEffect r = compute (StatusFlags.ofRFLAGS r.RFLAGS).CF (registers r))
    (kernel : ∀ k, row.effect k = compute (StatusFlags.ofRFLAGS k.RFLAGS).CF (registers k))
    (flags : ∀ r, FlagResult.checked action (row.ramEffect r))
    (full : ∀ r, (row.ramEffect r).writes.all fullRegister = true)
    (site : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    CarryRow tbl pc next action := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at site
  obtain ⟨⟨tag,free⟩,size⟩ := site
  refine ⟨row,found,?_,(Prod.mk.inj guards).1,(Prod.mk.inj guards).2,ip,⟨compute,ram,kernel⟩,flags,full,free,size⟩
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
  (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
  (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include key v rc ep call machine valid fp src in
theorem CarryRow.step {j pc next action} (checked : CarryRow (keyBodyTable w key) pc next action)
    (base : BodyAt w key v j pc Carry) (use : action.supplies Carry Carry) : BodyAt w key v (j+1) next Carry := by
  obtain ⟨row,found,rules,rg,kg,ip,⟨compute,ram,kernel⟩,flags,allReg,free,size⟩ := checked.row
  apply base.advance src
  intro r p k here i
  have rd := base.paired.2 here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have pos : k.RIP = pc := cur.fullCPU.rip.symm.trans (base.rip here)
  have eq {a : RamState} (regs : Ascon.AtCPU v.watch a k) (cf : SameFlags Carry a k) :
      row.ramEffect a = row.effect (attemptState k i.bits) := by
    rw [ram,kernel]
    have same : a.GPR = (attemptState k i.bits).GPR := regs.regs
    have flag : (StatusFlags.ofRFLAGS a.RFLAGS).CF = (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS).CF := cf .CF rfl
    simp only [registers,same,flag]
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (pos ▸ found)
    rules free size rd.ram rd.shadow rd.kernel i (rg ▸ base.rip here) (rg ▸ cur.smallCPU.rip.trans pos) (kg ▸ pos)
    (RegisterEffect.project rd.flags i (eq cur.fullCPU rd.flags) (flags r) use)
    (RegisterEffect.project rd.shadowFlags i (eq cur.smallCPU rd.shadowFlags) (flags p) use)
    (fun wr h => (writesOfRegisters (allReg r) wr h).1) (fun wr h a hit => ((writesOfRegisters (allReg r) wr h).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,left.ramHeld.rip.trans (ip r)⟩

abbrev KeepsLimbPointer {text} (tbl : BodyTable text) (pc : BitVec 64) : Prop :=
  ∃ row, tbl.lookup pc.toNat = some row ∧ ∀ k : KernelState, Component.reg 14 ∉ (row.effect k).components

/-- A register-only interval while converting SEC1 coordinates. Carry is the
only live input to ADC or SETB between the watched limb loads. -/
inductive CarryBlock {text} (tbl : BodyTable text) : Nat → BitVec 64 → BitVec 64 → Prop where
  | stop {pc} : CarryBlock tbl 0 pc pc
  | registers {pc next stop n action} : Registered tbl pc next action → action.supplies Carry Carry → KeepsLimbPointer tbl pc →
      CarryBlock tbl n next stop → CarryBlock tbl (n+1) pc stop
  | carry {pc next stop n action} : CarryRow tbl pc next action → action.supplies Carry Carry → KeepsLimbPointer tbl pc →
      CarryBlock tbl n next stop → CarryBlock tbl (n+1) pc stop

include key v rc ep call machine valid fp src in
theorem CarryBlock.run {j pc next count pointer} (rows : CarryBlock (keyBodyTable w key) count pc next)
    (base : InputAt w key v j pc Carry 14 pointer) : InputAt w key v (j+count) next Carry 14 pointer := by
  induction rows generalizing j with
  | stop => exact base
  | @registers pc next stop n action row use keep tail ih =>
    have next := base.base.step key v rc ep call machine valid fp src row use
    have done := ih ⟨next,RegisterEffect.AtPC.keepRegister (reg := 14) src base.base next base.source keep⟩
    rwa [show j+(n+1) = j+1+n by omega]
  | @carry pc next stop n action row use keep tail ih =>
    have next := row.step key v rc ep call machine valid fp src base.base use
    have done := ih ⟨next,RegisterEffect.AtPC.keepRegister (reg := 14) src base.base next base.source keep⟩
    rwa [show j+(n+1) = j+1+n by omega]

end
end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
