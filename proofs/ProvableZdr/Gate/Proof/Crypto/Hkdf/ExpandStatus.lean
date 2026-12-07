import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandState

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine
attribute [local instance] bodyBindings

private abbrev StatusAt {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) :=
  RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after tick pc GuardOp.live


private def statusEffect {σ} [PhysicalMemory σ] : X86.State σ → X86Proofs.Effect :=
  Lift.atFlags (condHolds 3) (setccR8Effect 0x2000f29c 3 0)

private theorem statusRow : StackRow.Matched HkdfBody.table 0x2000f29c (fun r => r.RIP = 0x2000f29c)
    (fun k => k.RIP = 0x2000f29c) statusEffect statusEffect := StackRow.register rfl rfl rfl

private theorem statusProject {watch} {a : RamState} {k : KernelState} (cpu : Ascon.AtCPU watch a k)
    (flags : SameFlags GuardOp.live a k) (i : StepInputs) :
    ProjectedEffects GuardOp.live a k (statusEffect a) (statusEffect (attemptState k i.bits)) := by
  have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
  have cc : condHolds 3 (StatusFlags.ofRFLAGS a.RFLAGS) =
        condHolds 3 (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS) :=
      Lift.condHolds_congr 3 (fun f hf => flags f (fun eq => (show StatusFlag.AF ∉ Lift.condFlags 3 by decide) (eq ▸ hf)))
  refine ⟨rfl,?_,fun f hf => ⟨_,congrArg some (flags f hf),rfl⟩⟩
  simp only [statusEffect,Lift.atFlags,setccR8Effect,Operand.read,cc,regs]

/-- SETAE writes AL with the result of the length comparison while retaining the live status flags. -/
theorem setStatus {e : Edge} {h ret state initial args tick f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : StatusAt v tick 0x2000f29c) : StatusAt v (tick+1) 0x2000f29f := by
  obtain ⟨row,found,rules,rg,kg,raw,kern,free,len⟩ := statusRow.row
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := base.paired.2 here
  have ip : k.RIP = 0x2000f29c := cur.fullCPU.rip.symm.trans (base.rip here)
  have project {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (flags : SameFlags GuardOp.live a k) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [raw,kern]
    exact statusProject cpu flags i
  have writes := RegisterEffect.writesOfRegisters (e := row.ramEffect r) (by rw [raw]; rfl)
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src (by rw [ip]; exact found) rules free len ready.ram ready.shadow ready.kernel
    i (by rw [rg]; exact base.rip here) (by rw [rg]; exact cur.smallCPU.rip.trans ip) (by rw [kg]; exact ip)
    (project cur.fullCPU ready.flags) (project cur.smallCPU ready.shadowFlags)
    (fun wr mem => (writes wr mem).1) (fun wr mem a hit => ((writes wr mem).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩,
    big.ramHeld.rip.trans (by rw [raw]; rfl)⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
