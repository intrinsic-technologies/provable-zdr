import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFrameRows
import ProvableZdr.Gate.CryptoBridge.Walk.HkdfScalarStores.Page008

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs CryptoBridge
open LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Spec Spec.Gate
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.CallFrame
attribute [local instance] bodyBindings

private abbrev CounterAt {e : Edge} {initial} (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) :=
  RegisterEffect.AtPC HkdfBody.table (callFrame .expand e) (returnBoundary initial) v.watch initial
    (runnerRAM v) e.after tick pc GuardOp.live


private def incrementEffect {σ} [PhysicalMemory σ] : X86.State σ → X86Proofs.Effect :=
  incR32Effect 0x2000f927 2 0

private theorem incrementRow : StackRow.Matched HkdfBody.table 0x2000f927 (fun r => r.RIP = 0x2000f927)
    (fun k => k.RIP = 0x2000f927) incrementEffect incrementEffect := StackRow.register rfl rfl rfl

private theorem incrementProject {watch} {a : RamState} {k : KernelState} (cpu : Ascon.AtCPU watch a k)
    (flags : SameFlags GuardOp.live a k) (i : StepInputs) :
    ProjectedEffects GuardOp.live a k (incrementEffect a) (incrementEffect (attemptState k i.bits)) := by
  have regs : a.GPR = (attemptState k i.bits).GPR := cpu.regs
  have cf : (StatusFlags.ofRFLAGS a.RFLAGS).CF = (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS).CF :=
    flags .CF (by intro impossible; cases impossible)
  have same : incrementEffect a = incrementEffect (attemptState k i.bits) := by
    simp only [incrementEffect,incR32Effect,incSpec,Operand.read,regs,cf] <;> rfl
  rw [same]
  refine ⟨rfl,rfl,?_⟩
  intro f _
  cases f <;> exact ⟨_,rfl,rfl⟩

private theorem incrementIndex {e : Edge} {h ret state initial args tick f g n m} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : CounterAt v tick 0x2000f927) : CounterAt v (tick+1) 0x2000f929 := by
  obtain ⟨row,found,rules,rg,kg,raw,kern,free,len⟩ := incrementRow.row
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := base.paired.2 here
  have ip : k.RIP = 0x2000f927 := cur.fullCPU.rip.symm.trans (base.rip here)
  have project {a : RamState} (cpu : Ascon.AtCPU v.watch a k) (flags : SameFlags GuardOp.live a k) :
      ProjectedEffects GuardOp.live a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
    rw [raw,kern]
    exact incrementProject cpu flags i
  have writes := RegisterEffect.writesOfRegisters (e := row.ramEffect r) (by rw [raw]; rfl)
  obtain ⟨t,q,u,owned,big,small⟩ := here.ordinaryRow (w := .expand) (by decide) v facts.reached facts.endpoint
    facts.call facts.machine facts.valid facts.footprint src (by rw [ip]; exact found) rules free len ready.ram ready.shadow ready.kernel
    i (by rw [rg]; exact base.rip here) (by rw [rg]; exact cur.smallCPU.rip.trans ip) (by rw [kg]; exact ip)
    (project cur.fullCPU ready.flags) (project cur.smallCPU ready.shadowFlags)
    (fun wr mem => (writes wr mem).1) (fun wr mem a hit => ((writes wr mem).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨big.ramReady,small.ramReady,big.kernelReady,big.flags,small.flags⟩,
    big.ramHeld.rip.trans (by rw [raw]; rfl)⟩

private theorem indexArgs : RegisterEffect.Sequence HkdfBody.table 2 0x2000f929 GuardOp.live 0x2000f934 GuardOp.live := by
  apply RegisterEffect.Sequence.cons (action := .keep) (target := 0x2000f92c) (after := GuardOp.live)
    (by check_register_row) (fun _ h => h)
  exact .cons (action := .keep) (by check_register_row) (fun _ h => h) .stop

/-- Append the counter directly into a partial SHA block, then increment its retained byte count. -/
theorem counterShort {e : Edge} {h ret state initial args tick s t tail} (v : EntryView e.after initial)
    (facts : CallFacts .expand args v h ret state) (start : Covered v tick s) (pc : s.RIP = 0x2000f920)
    (sp : stackPtr s = stackPtr initial-920) (bound : tail < 63) (ax : s.regValue .rax = BitVec.ofNat 64 tail)
    (run : Advances (returnBoundary initial) 4 s t) : Covered v (tick+4) t := by
  obtain ⟨_,wrap⟩ := facts.valid
  obtain ⟨_,_,execution⟩ := labeledExpand.1 initial args facts.machine facts.valid
  obtain ⟨_,_,src⟩ := keyCursorAtCall .expand args (by decide) v facts.reached facts.endpoint facts.call facts.machine
    facts.valid facts.footprint execution
  let x : ScalarStore := ⟨0x2000f920,7,.sib 4 (some 0) 0 (.d32 272),8,.move (.reg 1)⟩
  have row : x.Registered HkdfBody.table := HkdfBody.registeredScalarStores008 (x := x)
    (List.getElem_mem (l := HkdfBody.scalarStores008) (n := 30) (by decide))
  have stored : CounterAt v (tick+1) 0x2000f927 := by
    apply RegisterEffect.AtPC.stackMoveWritable (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
      facts.machine facts.valid facts.footprint src x (start.atPC pc) row rfl (offset := 648-tail)
    · intro r p k here
      cases Option.some.inj (here.rawAdvances.1.symm.trans start.1)
      change stackPtr s+(s.regValue .rax <<< 0)+272 = _
      rw [BitVec.shiftLeft_zero,ax,sp,← BitVec.ofNat_sub_ofNat_of_le 648 tail (by omega) (by omega)]
      bv_omega
    · rw [show x.bits = 8 from rfl,show 8/8=(1 : Nat) by decide]
      exact stack_writable1 (offset := 648-tail) wrap.stack (wrap.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
        (fun _ h => h) (by change 648-tail ≤ 2648; omega)
    · change 648-tail ≤ 2648; omega
    · rw [show x.bits = 8 from rfl,show 8/8=(1 : Nat) by decide]; omega
  have inc := incrementIndex v facts src stored
  exact ⟨start.1.trans run,(indexArgs.run (w := .expand) (by decide) v facts.reached facts.endpoint facts.call
    facts.machine facts.valid facts.footprint src inc).paired⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
