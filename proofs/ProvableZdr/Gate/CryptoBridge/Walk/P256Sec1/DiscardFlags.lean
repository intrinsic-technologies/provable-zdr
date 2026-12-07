import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
attribute [local instance] bodyBindings

/-- If the next instruction overwrites the flags, only the register writes
and next PC of the current row have to agree. This covers a shift by CL,
whose flags depend on both the count and the incoming status register. -/
theorem discardFlags {h e ret state initial f g n m tick pc next live} {w : Wrapper}
    {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (base : AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick pc live) {row : LinkedRule w.text}
    (found : (keyBodyTable w key).lookup pc.toNat = some row)
    (guards : (row.ramGuard,row.guard) = (fun r => r.RIP = pc,fun k => k.RIP = pc))
    (rip : ∀ r, (row.ramEffect r).rip = next) (krip : ∀ k, (row.effect k).rip = next)
    (rwrites : ∀ r, (row.ramEffect r).writes = (row.ramEffect (registers r)).writes)
    (kwrites : ∀ k, (row.effect k).writes = (row.ramEffect (registers k)).writes)
    (regs : ∀ r, (row.ramEffect r).writes.all fullRegister = true)
    (enc : ScalarStore.ordinaryTag row && refusalFree row.bytes && decide (0 < row.bytes.length ∧ row.bytes.length ≤ 15) = true) :
    AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) next (fun _ => False) := by
  obtain ⟨rg,kg⟩ := Prod.mk.inj guards
  simp only [Bool.and_eq_true,decide_eq_true_eq] at enc
  have rules : BodyTable.OrdinaryRules row := by
    have tag := enc.1.1
    unfold ScalarStore.ordinaryTag at tag
    cases eq : row.evidence with
    | ordinary ks ke rs re => exact ⟨rs,re,ks,ke⟩
    | repeated _ _ _ _ _ _ => simp [eq] at tag
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have rd := base.paired.2 here
  have pos : k.RIP = pc := cur.fullCPU.rip.symm.trans (base.rip here)
  have projected {s : RamState} (cpu : Ascon.AtCPU v.watch s k) :
      ProjectedEffects (fun _ => False) s k (row.ramEffect s) (row.effect (attemptState k i.bits)) := by
    refine ⟨(rip s).trans (krip _).symm,?_,fun _ hf => hf.elim⟩
    have gpr : s.GPR = (attemptState k i.bits).GPR := cpu.regs
    exact (rwrites s).trans ((congrArg (fun a => (row.ramEffect a).writes) (by simp only [registers,gpr])).trans (kwrites _).symm)
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (pos ▸ found)
    rules enc.1.2 enc.2 rd.ram rd.shadow rd.kernel i (rg ▸ base.rip here)
    (rg ▸ cur.smallCPU.rip.trans pos) (kg ▸ pos) (projected cur.fullCPU) (projected cur.smallCPU)
    (fun wr h => (writesOfRegisters (regs r) wr h).1) (fun wr h a hit => ((writesOfRegisters (regs r) wr h).2 a hit).elim)
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,left.ramHeld.rip.trans (rip r)⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
