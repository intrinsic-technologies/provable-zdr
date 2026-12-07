import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Access

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

inductive Flags where | none | carry | zero | both | tested
  deriving DecidableEq

def Flags.live : Flags → StatusFlag → Prop
  | .none, _ => False
  | .carry, f => f = .CF
  | .zero, f => f = .ZF
  | .both, f => f = .CF ∨ f = .ZF
  | .tested, f => GuardOp.live f

/-- The measured raw and process rows share one instruction. The row checks
the operands, its memory window, and exactly the flags used past this PC. -/
structure ScalarRow {text} (table : BodyTable text) (pc : BitVec 64) (access : Window)
    (before after : Flags) (effect : RamState → Effect) : Prop where
  checked : ∃ row, table.lookup pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    refusalFree row.bytes = true ∧ (0 < row.bytes.length ∧ row.bytes.length ≤ 15) ∧
    row.ramEffect = effect ∧
    (∀ (r : RamState), r.RIP = pc → access.Raw r → row.ramGuard r) ∧
    (∀ (k : KernelState), k.RIP = pc → access.Kernel k → row.guard k) ∧
    (∀ (r : RamState) (k : KernelState), r.GPR = k.GPR → access.word r = access.word k →
      SameFlags before.live r k → ProjectedEffects after.live r k (effect r) (row.effect k)) ∧
    (∀ r, ∀ wr ∈ (effect r).writes, wr.Full ∧ ∀ a, wr.component.Covers a →
      access.kind = .write ∧ (Component.mem (access.addr.eval r) access.bytes).Covers a)

theorem ScalarRow.ofMatched {text} {table : BodyTable text} {pc} {acc : Window} {before after : Flags}
    {bare : RamState → Effect} {proc : KernelState → Effect} {raw kernel}
    (matched : StackRow.Matched table pc raw kernel bare proc)
    (rg : ∀ (r : RamState), r.RIP = pc → acc.Raw r → raw r)
    (kg : ∀ (k : KernelState), k.RIP = pc → acc.Kernel k → kernel k)
    (projection : ∀ (r : RamState) (k : KernelState), r.GPR = k.GPR → acc.word r = acc.word k →
      SameFlags before.live r k → ProjectedEffects after.live r k (bare r) (proc k))
    (writes : ∀ r, ∀ wr ∈ (bare r).writes, wr.Full ∧ ∀ a, wr.component.Covers a →
      acc.kind = .write ∧ (Component.mem (acc.addr.eval r) acc.bytes).Covers a) :
    ScalarRow table pc acc before after bare := by
  obtain ⟨row,found,rules,rGuard,kGuard,rEffect,kEffect,free,len⟩ := matched.row
  exact ⟨row,found,rules,free,len,rEffect,rGuard ▸ rg,kGuard ▸ kg,kEffect ▸ projection,writes⟩

theorem ScalarRow.run {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick r p k pc acc before after effect}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k)
    (checked : ScalarRow (keyBodyTable w (p256Key image)) pc acc before after effect)
    (ip : r.RIP = pc) (ready : KeyReady before.live r p k) (prep : acc.Prepared (w := w) v r) (i : StepInputs) :
    ∃ t q u, KeyOwned (keyBodyTable w (p256Key image)) (returnBoundary initial) v.watch (p256Owned w e)
      r p k i t q u ∧ KeyReady after.live t q u ∧ (effect r).Holds r t := by
  obtain ⟨row,found,rules,free,len,re,ram,kern,proj,writes⟩ := checked.checked
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have kp : k.RIP = pc := cur.fullCPU.rip.symm.trans ip
  obtain ⟨little,process,bigWord,smallWord⟩ := acc.backends v rc ep call fp src here prep i
  have square {a : RamState} (gpr : a.GPR = k.GPR) (word : acc.word a = acc.word (attemptState k i.bits))
      (flags : SameFlags before.live a k) :
      ProjectedEffects after.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [re]
    have sq := proj a (attemptState k i.bits) gpr word flags
    exact ⟨sq.rip,sq.writes,sq.flags⟩
  obtain ⟨t,q,u,own,left,right⟩ := here.ordinaryRow (p256Key image) v rc ep call machine valid fp src (kp ▸ found)
    rules free len ready.ram ready.shadow ready.kernel i (ram r ip prep.1) (ram p (cur.smallCPU.rip.trans kp) little)
    (kern _ kp process) (square cur.fullCPU.regs bigWord ready.flags)
    (square cur.smallCPU.regs smallWord ready.shadowFlags)
    (re ▸ fun wr hw => (writes _ wr hw).1) (re ▸ fun wr hw a hit => by
      obtain ⟨how,member⟩ := (writes r wr hw).2 a hit
      exact prep.2.2 how a member)
  exact ⟨t,q,u,own,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,re ▸ left.ramHeld⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
