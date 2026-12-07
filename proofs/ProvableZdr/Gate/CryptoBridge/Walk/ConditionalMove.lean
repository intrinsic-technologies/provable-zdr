import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import X86Proofs.Instructions.Cmov.Generated.RR.Triple
import X86Proofs.Instructions.Setcc.Generated.R8.Triple

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private def conditionEffect {σ : Type} [PhysicalMemory σ] (pc : BitVec 64) (dst : BitVec 5)
    (source : Option (BitVec 5)) : Bool → X86.State σ → Effect :=
  match source with
  | some reg => cmovR32R32Effect pc 3 dst reg
  | none => setccR8Effect pc 3 dst

private theorem conditionalRegister {h e ret state initial f g n m tick pc cc dst source}
    {w : Wrapper} {row : LinkedRule w.text} {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc GuardOp.live)
    (found : (keyBodyTable w key).lookup pc.toNat = some row)
    (tag : ScalarStore.ordinaryTag row = true)
    (guards : (row.ramGuard,row.guard) = (fun r => r.RIP = pc,fun k => k.RIP = pc))
    (effects : (row.ramEffect,row.effect) =
      (Lift.atFlags (condHolds cc) (conditionEffect pc dst source),
       Lift.atFlags (condHolds cc) (conditionEffect pc dst source)))
    (live : .AF ∉ Lift.condFlags cc)
    (encoding : (refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15)) = true) :
    AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (pc+3) GuardOp.live := by
  have rules : BodyTable.OrdinaryRules row := by
    unfold ScalarStore.ordinaryTag at tag
    cases eq : row.evidence with
    | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
    | repeated _ _ _ _ _ _ => simp [eq] at tag
  obtain ⟨rg,kg⟩ := Prod.mk.inj guards
  obtain ⟨re,ke⟩ := Prod.mk.inj effects
  simp only [Bool.and_eq_true,decide_eq_true_eq] at encoding
  apply base.advance src
  intro r p k here i
  have rd := base.paired.2 here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have pos : k.RIP = pc := cur.fullCPU.rip.symm.trans (base.rip here)
  have projected {s : RamState} (cpu : Ascon.AtCPU v.watch s k) (flags : SameFlags GuardOp.live s k) :
      ProjectedEffects GuardOp.live s k (row.ramEffect s) (row.effect (attemptState k i.bits)) := by
    have cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) =
        condHolds cc (StatusFlags.ofRFLAGS (attemptState k i.bits).RFLAGS) :=
      Lift.condHolds_congr cc (fun f h => flags f (fun eq => live (eq ▸ h)))
    have regs : s.GPR = (attemptState k i.bits).GPR := cpu.regs
    rw [re,ke]
    cases source <;>
      refine ⟨rfl, ?_, fun f hf => ⟨_, congrArg some (flags f hf), rfl⟩⟩ <;>
      simp only [conditionEffect,Lift.atFlags,cmovR32R32Effect,setccR8Effect,cond,Operand.read,regs]
  have full : (row.ramEffect r).writes.all fullRegister = true := by rw [re]; cases source <;> rfl
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (pos ▸ found)
    rules encoding.1 encoding.2 rd.ram rd.shadow rd.kernel i (rg ▸ base.rip here)
    (rg ▸ cur.smallCPU.rip.trans pos) (kg ▸ pos) (projected cur.fullCPU rd.flags) (projected cur.smallCPU rd.shadowFlags)
    (fun wr h => (writesOfRegisters full wr h).1) (fun wr h a hit => ((writesOfRegisters full wr h).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    left.ramHeld.rip.trans (by rw [re]; cases source <;> rfl)⟩

/-- A 32-bit conditional move reads its own condition flags, selects the two
register operands, and writes the zero-extended result. -/
theorem conditionalMove32 {h e ret state initial f g n m tick pc cc dst source}
    {w : Wrapper} {row : LinkedRule w.text} {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc GuardOp.live)
    (found : (keyBodyTable w key).lookup pc.toNat = some row)
    (tag : ScalarStore.ordinaryTag row = true)
    (guards : (row.ramGuard,row.guard) = (fun r => r.RIP = pc,fun k => k.RIP = pc))
    (effects : (row.ramEffect,row.effect) =
      (Lift.atFlags (condHolds cc) (cmovR32R32Effect pc 3 dst source),
       Lift.atFlags (condHolds cc) (cmovR32R32Effect pc 3 dst source)))
    (live : .AF ∉ Lift.condFlags cc)
    (encoding : (refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15)) = true) :
    AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (pc+3) GuardOp.live :=
  conditionalRegister (source := some source) key v rc ep call machine valid fp src base found tag guards effects live encoding

/-- SETcc writes the low byte and preserves the rest of the destination. -/
theorem setCondition8 {h e ret state initial f g n m tick pc cc dst}
    {w : Wrapper} {row : LinkedRule w.text} {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc GuardOp.live)
    (found : (keyBodyTable w key).lookup pc.toNat = some row)
    (tag : ScalarStore.ordinaryTag row = true)
    (guards : (row.ramGuard,row.guard) = (fun r => r.RIP = pc,fun k => k.RIP = pc))
    (effects : (row.ramEffect,row.effect) =
      (Lift.atFlags (condHolds cc) (setccR8Effect pc 3 dst),
       Lift.atFlags (condHolds cc) (setccR8Effect pc 3 dst)))
    (live : .AF ∉ Lift.condFlags cc)
    (encoding : (refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15)) = true) :
    AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (pc+3) GuardOp.live :=
  conditionalRegister (source := none) key v rc ep call machine valid fp src base found tag guards effects live encoding

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
