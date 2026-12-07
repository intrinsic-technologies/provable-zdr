import ProvableZdr.Gate.CryptoBridge.Walk.StackPreservation

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- A straight-line row that reads only registers for its writes and RIP. Its
output flags are dead, so even a preserved incoming carry may differ. -/
structure DeadRow {text} (table : BodyTable text) (pc next : BitVec 64) : Prop where
  row : ∃ row, table.lookup pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = (fun r => r.RIP = pc) ∧ row.guard = (fun k => k.RIP = pc) ∧
    (∀ r, (row.ramEffect r).rip = next) ∧ (∀ k, (row.effect k).rip = next) ∧
    (∀ r, (row.ramEffect r).writes = (row.ramEffect (registers r)).writes) ∧
    (∀ k, (row.effect k).writes = (row.ramEffect (registers k)).writes) ∧
    (∀ r, (row.ramEffect r).writes.all fullRegister = true) ∧
    (∀ k, Component.reg 4 ∉ (row.effect k).components) ∧ refusalFree row.bytes = true ∧
    0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem deadRow {text} {table : BodyTable text} {pc next row} (found : table.lookup pc.toNat = some row)
    (guards : (row.ramGuard,row.guard) = (fun r => r.RIP = pc,fun k => k.RIP = pc))
    (ip : ∀ r, (row.ramEffect r).rip = next) (ipK : ∀ k, (row.effect k).rip = next)
    (writes : ∀ r, (row.ramEffect r).writes = (row.ramEffect (registers r)).writes)
    (writesK : ∀ k, (row.effect k).writes = (row.ramEffect (registers k)).writes)
    (full : ∀ r, (row.ramEffect r).writes.all fullRegister = true)
    (keep : ∀ k, Component.reg 4 ∉ (row.effect k).components)
    (encoding : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    DeadRow table pc next := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at encoding
  obtain ⟨⟨tag,free⟩,len⟩ := encoding
  refine ⟨row,found,?_,(Prod.mk.inj guards).1,(Prod.mk.inj guards).2,ip,ipK,writes,writesK,full,keep,free,len⟩
  unfold ScalarStore.ordinaryTag at tag
  cases eq : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
  | repeated _ _ _ _ _ _ => simp [eq] at tag

/-- A nonempty register block with fixed stack depth and dead output flags. -/
inductive DeadBlock {text} (table : BodyTable text) : Nat → BitVec 64 → BitVec 64 → Prop where
  | last {pc next} (row : DeadRow table pc next) : DeadBlock table 1 pc next
  | cons {pc next stop len} (row : DeadRow table pc next) (tail : DeadBlock table len next stop) :
      DeadBlock table (len+1) pc stop

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include key v rc ep call machine valid fp src in
theorem DeadRow.atPC {tick pc next live}
    (rule : DeadRow (keyBodyTable w key) pc next)
    (start : AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc live) :
    AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) next (fun _ => False) := by
  obtain ⟨row,lookup,rules,rg,kg,ip,ipK,raw,kernel,full,keep,encoding,len⟩ := rule.row
  apply start.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have rd := start.paired.2 here
  have pos : k.RIP = pc := cur.fullCPU.rip.symm.trans (start.rip here)
  have agree {a : RamState} (cpu : Ascon.AtCPU v.watch a k) :
      ProjectedEffects (fun _ => False) a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    refine ⟨(ip a).trans (ipK _).symm,?_,fun _ hf => hf.elim⟩
    have gpr : a.GPR = (attemptState k i.bits).GPR := cpu.regs
    rw [raw a,kernel]
    simp only [registers,gpr]
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (pos ▸ lookup)
    rules encoding len rd.ram rd.shadow rd.kernel i (rg ▸ cur.fullCPU.rip.trans pos) (rg ▸ cur.smallCPU.rip.trans pos)
    (kg ▸ pos) (agree cur.fullCPU) (agree cur.smallCPU) (fun wr mem => (writesOfRegisters (full r) wr mem).1)
    (fun wr mem a hit => ((writesOfRegisters (full r) wr mem).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,left.ramHeld.rip.trans (ip r)⟩

include key v rc ep call machine valid fp src in
theorem DeadRow.step {tick pc next depth live}
    (rule : DeadRow (keyBodyTable w key) pc next)
    (start : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live pc depth) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (fun _ => False) next depth := by
  obtain ⟨row,lookup,rules,rg,kg,ip,ipK,raw,kernel,full,keep,encoding,len⟩ := rule.row
  apply AtPC.withStack src start _ ⟨row,lookup,keep⟩
  exact rule.atPC key v rc ep call machine valid fp src ⟨start.paired,fun here => (start.position here).1⟩

include key v rc ep call machine valid fp src in
theorem DeadBlock.run {len tick pc stop depth live} (block : DeadBlock (keyBodyTable w key) len pc stop)
    (start : StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick live pc depth) :
    StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+len) (fun _ => False) stop depth := by
  induction block generalizing tick live with
  | last row => exact row.step key v rc ep call machine valid fp src start
  | @cons pc next stop len row rest ih =>
    have ended := ih (row.step key v rc ep call machine valid fp src start)
    rwa [show tick+(len+1) = tick+1+len by omega]

end
end ProvableZdr.Gate.CryptoBridge.RegisterEffect
