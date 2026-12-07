import ProvableZdr.Gate.Census.Rows.F400310
import ProvableZdr.Gate.Contracts.CallSetup.WrapperPrelude

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess CallSetup F400310

private def clockPCs : List Nat := [0x400310,0x400313,0x400318,0x40031a,0x40031d,0x400320,0x400323]

private theorem neutralRow (row : GateEffectSite) (next : BitVec 64)
    (rip : ∀ t, (row.effect t).rip = next)
    (rsp : ∀ t, Component.reg 4 ∉ (row.effect t).components)
    (free : ∀ t, (row.effect t).writes.flatMap writeBytes = []) :
    StackNeutralInstruction row.pc next := by
  constructor
  intro h s i u es machine on pc step
  obtain ⟨eff,ext⟩ := row.step machine on pc step
  have clear : pid1Stores s i = [] := by
    unfold pid1Stores
    rw [pc,row.placed]
    simpa only [row.emits] using free (attemptState s i.bits)
  rw [clear] at ext
  exact ⟨eff.rip.trans (rip _),eff.agrees.agree (.reg 4) (rsp _) rfl,ext⟩

local macro "clock_neutral " row:term : tactic =>
  `(tactic| exact neutralRow $row _ (fun _ => rfl) (fun _ => of_decide_eq_true rfl) (fun _ => rfl))

private theorem clockBoundary {pc : BitVec 64} (listed : pc ∈ clockPCs.map (BitVec.ofNat 64)) :
    ∃ next, (next ∈ clockPCs.map (BitVec.ofNat 64) ∨ next = 0x400328) ∧
      StackNeutralInstruction pc next ∧ (next = 0x400328 → pc = 0x400323) := by
  simp only [clockPCs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0x400313,by decide,by clock_neutral row400310,by decide⟩
  · exact ⟨0x400318,by decide,by clock_neutral row400313,by decide⟩
  · exact ⟨0x40031a,by decide,by clock_neutral row400318,by decide⟩
  · exact ⟨0x40031d,by decide,by clock_neutral row40031a,by decide⟩
  · exact ⟨0x400320,by decide,by clock_neutral row40031d,by decide⟩
  · exact ⟨0x400323,by decide,by clock_neutral row400320,by decide⟩
  · exact ⟨0x400328,by decide,by clock_neutral row400323,by decide⟩

/-- The seven register instructions preceding the release clock_gettime SYSCALL.
The last instruction writes 228 to EAX. SYSCALL is followed by RET. -/
noncomputable def clockPrelude : SyscallPrelude where
  entry := 0x400310
  issue := 0x400328
  number := 228
  numberFits := rfl
  sites := clockPCs.map (BitVec.ofNat 64)
  begins := by decide
  distinct := by decide
  measured := by decide
  retSite := by unfold WrapperRetSite; decide +kernel
  frame := fun _ listed => by
    obtain ⟨n,where_,row,_⟩ := clockBoundary listed
    exact ⟨n,where_,row⟩
  syscallNumber := by
    intro h s i u es machine on listed step target
    obtain ⟨next,_,row,last⟩ := clockBoundary listed
    have here := last ((row.frame machine on rfl step).1.symm.trans target)
    exact (row400323.step machine on here step).1.writes

/-- The caller's preparation status and configured reply offset, respectively. -/
def clockCallerRegisters (s : KernelState) : BitVec 64 × BitVec 64 := (s.regValue .r13,s.regValue .rbp)

private theorem keepsCallerRegs (row : GateEffectSite) {h s i u es}
    (r13 : ∀ t, Component.reg 13 ∉ (row.effect t).components)
    (rbp : ∀ t, Component.reg 5 ∉ (row.effect t).components)
    (m : Control.MachineControl h s) (on : Control.selected s) (pc : s.RIP = row.pc)
    (run : Engine.step P s (.run i) = .next u es) : clockCallerRegisters u = clockCallerRegisters s := by
  have a := (row.step m on pc run).1.agrees
  exact Prod.ext (a.agree (.reg 13) (r13 _) rfl) (a.agree (.reg 5) (rbp _) rfl)

theorem clockPrelude_keeps_caller {h s i u es} (m : Control.MachineControl h s) (on : Control.selected s)
    (pc : s.RIP ∈ clockPrelude.sites) (run : Engine.step P s (.run i) = .next u es) :
    clockCallerRegisters u = clockCallerRegisters s := by
  change s.RIP ∈ clockPCs.map (BitVec.ofNat 64) at pc
  simp only [clockPCs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with ip | ip | ip | ip | ip | ip | ip
  all_goals
    first
    | apply keepsCallerRegs row400310 _ _ m on ip run
    | apply keepsCallerRegs row400313 _ _ m on ip run
    | apply keepsCallerRegs row400318 _ _ m on ip run
    | apply keepsCallerRegs row40031a _ _ m on ip run
    | apply keepsCallerRegs row40031d _ _ m on ip run
    | apply keepsCallerRegs row400320 _ _ m on ip run
    | apply keepsCallerRegs row400323 _ _ m on ip run
  all_goals intro t; exact of_decide_eq_true rfl

end ProvableZdr.Gate.Proof.Census.Prov
