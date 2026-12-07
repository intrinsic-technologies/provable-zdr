import ProvableZdr.Gate.Contracts.Wire.SiteControl
import ProvableZdr.Gate.Contracts.CallSetup.SyscallTransfers

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser CallSetup Contracts.Wire

/-- A passive step reaching a gate PC which is not a syscall return point
already had that PC in PID 1's selected or parked context. -/
theorem passiveArrival {h e w} {target : BitVec 64}
    (away : ∀ n ∈ syscallPCs.map BitVec.toNat, n+2 ≠ target.toNat) (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (ran : Engine.step P e.before e.decision = .next e.after e.events)
    (idle : parentInstruction e = none) (arrived : parentAt e.after target) :
    parentAt e.before target := by
  apply Classical.byContradiction
  intro absent
  have old : SiteControl (fun _ pc => pc ≠ target) h e.before := by
    rintro ctx (⟨sel,rfl⟩ | ⟨task,found,parked⟩ | ⟨task,entry,value,found,held,rfl⟩) loc
    · exact absent ⟨_,Control.activeContext sel.1 sel.2,loc⟩
    · exact absent ⟨_,(privconst% ProvableZdr.Gate.Contracts.Coverage.KernelFrame
        ProvableZdr.Gate.Proof.Coverage.scrubContext_parked) found parked,loc⟩
    · obtain ⟨ip,back,regs,_,_⟩ := Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 task found) held
      have no := away _ (List.mem_map_of_mem regs.site)
      have bound : ip.toNat < 0x407000 := by
        exact of_decide_eq_true (List.all_eq_true.mp (by decide +kernel :
          (syscallPCs.map BitVec.toNat).all (fun x => decide (x < 0x407000)) = true) _ (List.mem_map_of_mem regs.site))
      have eq : ip + 2 = target := back.symm.trans loc
      have val := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_add] at val
      change (ip.toNat+2)%2^64 = target.toNat at val
      rw [Nat.mod_eq_of_lt (by omega)] at val
      exact no val
  have next := site_control_next inv mi old ran (fun i run sel => by
    have seen : parentInstruction e = some e.before.RIP := by simp [parentInstruction,run,sel.1,sel.2]
    rw [idle] at seen; cases seen)
  obtain ⟨ctx,seen,pc⟩ := arrived
  rcases (privconst% ProvableZdr.Gate.Contracts.Coverage.KernelFrame ProvableZdr.Gate.Proof.Coverage.scrubContext_cases)
    seen with live | parked
  · exact next _ (.inl live) pc
  · exact next _ (.inr (.inl parked)) pc

end ProvableZdr.Gate.Proof.Census.Prov
