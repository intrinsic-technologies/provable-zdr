import ProvableZdr.Gate.Proof.Pid1Prov.MemsetExtent
import ProvableZdr.Gate.Proof.Pid1Prov.RepShared

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov CallSetup

def SharedRep.ofSet : Receive.WeightsMemsetRep → SharedRep
  | .align => .setLead | .words => .setWords | .tail => .setTail

def MemsetCaller.object : MemsetCaller → ObjectBound
  | .session => ⟨⟨.constant 0x44e040,0⟩,0x1066e8⟩
  | _ => ⟨⟨.phase,0⟩,0x5f8⟩

def MemsetCaller.base : MemsetCaller → Nat
  | .session => 0x44e040 | _ => Control.phaseSP

def MemsetCaller.alt (c : MemsetCaller) : PointerAlternative :=
  ⟨some (c.pc.toNat,c.pc.toNat+6),c.object⟩

def memsetCallers : List MemsetCaller := [.session,.preparation,.attest,.weights,.scratch]

theorem setAlternatives (p : Receive.WeightsMemsetRep) :
    (SharedRep.ofSet p).site.alternatives =
      memsetCallers.map MemsetCaller.alt := by cases p <;> rfl

/-- Each of the shared memset REP instructions retains the table case naming
the actual call and the bound for the full remaining invocation. -/
theorem memsetSelfTransfer (p : Receive.WeightsMemsetRep) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (active : Control.selected s) (pc : s.RIP = p.pc) (same : u.RIP = s.RIP)
    (table : HoldsAt gateTable h s (ThreadContext.capture s)) (step : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have ip : (SharedRep.ofSet p).pc = p.pc := by cases p <;> rfl
  have width : (SharedRep.ofSet p).width = p.width := by cases p <;> rfl
  apply sharedRepStep (SharedRep.ofSet p) inv src active (pc.trans ip.symm) same table step
  intro alt listed guards
  rw [setAlternatives] at listed
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp listed
  obtain ⟨f,_,head,caller,_,_⟩ := returnGuard_iff.mp (guards (c.pc.toNat,c.pc.toNat+6) (by simp [MemsetCaller.alt]))
  obtain ⟨lower,rest⟩ := memsetInvocationExtent c inv src head (BitVec.eq_of_toNat_eq caller) p pc
  have fits : c.base ≤ c.dest ∧ c.dest + c.count ≤ c.base + c.object.capacity ∧ c.base + c.object.capacity ≤ 2^64 := by
    cases c <;> decide
  have start : c.alt.object.start.At h c.base := by cases c <;> exact ⟨_,rfl,rfl⟩
  exact ⟨c.base,start,fits.2.2,Nat.le_trans fits.1 lower,width ▸ Nat.le_trans rest fits.2.1⟩

end ProvableZdr.Gate.Proof.Pid1Prov
