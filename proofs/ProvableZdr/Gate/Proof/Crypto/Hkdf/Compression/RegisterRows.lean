import ProvableZdr.Gate.CryptoBridge.Walk.RegisterEffect
import X86Proofs.Lift.Lockstep
import ProvableZdr.Gate.Proof.Crypto.Hkdf.RowLink

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Spec Spec.Gate Hkdf.Proofs.Common.SHA256.Compression
attribute [local instance] bodyBindings

/-- The straight-line compression calculation consumes GPRs and memory.
Its flag results remain dead until the loop-control block. -/
abbrev deadFlags : StatusFlag → Prop := fun _ => False

private def data (e : X86Proofs.Effect) := (e.rip,e.writes)

/-- A measured arithmetic row whose data result depends only on the GPRs.
A rotate can preserve unspecified incoming flag bits in its flag result. -/
structure RegisterRow {text} (table : BodyTable text) (pc : BitVec 64) : Prop where
  row : ∃ row, table.lookup pc.toNat = some row ∧ BodyTable.OrdinaryRules row ∧
    row.ramGuard = (fun r => r.RIP = pc) ∧ row.guard = (fun k => k.RIP = pc) ∧
    (∀ r, data (row.ramEffect r) = data (row.ramEffect (RegisterEffect.registers r))) ∧
    (∀ k, data (row.effect k) = data (row.ramEffect (RegisterEffect.registers k))) ∧
    (∀ r, (row.ramEffect r).writes.all RegisterEffect.fullRegister = true) ∧
    refusalFree row.bytes = true ∧ 0 < row.bytes.length ∧ row.bytes.length ≤ 15

theorem RegisterRow.register {text} {table : BodyTable text} {pc row}
    (found : table.lookup pc.toNat = some row)
    (guards : (row.ramGuard, row.guard) = (fun r => r.RIP = pc,fun k => k.RIP = pc))
    (ram : ∀ r, data (row.ramEffect r) = data (row.ramEffect (RegisterEffect.registers r)))
    (process : ∀ k, data (row.effect k) = data (row.ramEffect (RegisterEffect.registers k)))
    (full : ∀ r, (row.ramEffect r).writes.all RegisterEffect.fullRegister = true)
    (checked : ScalarStore.ordinaryTag row && refusalFree row.bytes &&
      decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) : RegisterRow table pc := by
  simp only [Prod.mk.injEq] at guards
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨tag,safe⟩,size⟩ := checked
  refine ⟨row,found,?_,guards.1,guards.2,ram,process,full,safe,size⟩
  unfold ScalarStore.ordinaryTag at tag
  cases h : row.evidence with
  | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
  | repeated _ _ _ _ _ _ => simp [h] at tag

macro "check_sha_register" : tactic => `(tactic| exact RegisterRow.register rfl rfl
  (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl)

theorem RegisterRow.reached {w h e ret state initial f g n m j r p k pc args}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after j r p k) (reg : RegisterRow (keyBodyTable w key) pc) (ip : k.RIP = pc)
    (ready : KeyReady deadFlags r p k) (i : StepInputs) : ∃ t q u,
    KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady deadFlags t q u := by
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨row,found,ordinary,rg,kg,raw,proc,full,safe,len⟩ := reg.row
  have project {a} (cpu : Ascon.AtCPU v.watch a k) :
      ProjectedEffects deadFlags a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
    have eq : data (row.ramEffect a) = data (row.effect (attemptState k i.bits)) :=
      (raw a).trans ((congrArg (fun s => data (row.ramEffect s))
        (show RegisterEffect.registers a = RegisterEffect.registers (attemptState k i.bits)
          by simp only [RegisterEffect.registers,regs])).trans (proc _).symm)
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq,fun _ h => h.elim⟩
  have checked := RegisterEffect.writesOfRegisters (full r)
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v dep ep call machine valid fp src (ip ▸ found)
    ordinary safe len ready.ram ready.shadow ready.kernel i (rg ▸ cur.fullCPU.rip.trans ip)
    (rg ▸ cur.smallCPU.rip.trans ip) (kg ▸ ip) (project cur.fullCPU) (project cur.smallCPU)
    (fun wr mem => (checked wr mem).1) (fun wr mem a hit => ((checked wr mem).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
