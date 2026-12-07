import ProvableZdr.Gate.CryptoBridge.Walk.P256Descriptors
import X86Proofs.Lift.Lockstep
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import P256.Proofs.Sec1.Wrapper.Guarded

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Prelude Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.Program P256.Proofs.Sec1.Wrapper P256.Spec.Program.Routines
attribute [local instance] bodyBindings

private def registerGuardSites : List (BitVec 64 × GuardOp) :=
  [(0x101813, .test64 6 6), (0x101816, .branch (.conditional 4) 6 0xc9),
   (0x101822, .test64 6 6), (0x101825, .branch (.conditional 4) 6 0xad),
   (0x10182b, .mov64 14 8), (0x10182e, .mov64 3 1)]

private def descriptorLoads : List (Syntax.Reg × ScalarLoad) :=
  [(.rdi, ⟨0x10181c, 3, .base 7 .none, 64, 6⟩), (.rdx, ⟨0x10181f, 3, .base 2 .none, 64, 0⟩)]

private theorem checkedGuard {pc op} (mem : (pc, op) ∈ registerGuardSites) : op.Registered table pc := by
  simp only [registerGuardSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  all_goals exact GuardOp.register rfl (by first | trivial | exact ⟨by decide, by decide⟩) rfl rfl

private theorem checkedDescriptor {reg x} (mem : (reg, x) ∈ descriptorLoads) : x.Registered table ∧
    x.bits = 64 ∧ (reg = .rdi ∨ reg = .rdx) ∧ ∀ r : RamState, x.addr r = r.regValue reg := by
  simp only [descriptorLoads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals refine ⟨ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl, rfl, by simp, ?_⟩
  all_goals intro r; exact BitVec.add_zero _

theorem guardCases {pc} (marked : pc ∈ argumentGuardPCs) :
    (∃ op : GuardOp, op.Registered table pc) ∨ ∃ (reg : Syntax.Reg) (x : ScalarLoad), x.pc = pc ∧ x.Registered table ∧ x.bits = 64 ∧
      (reg = .rdi ∨ reg = .rdx) ∧ ∀ r : RamState, x.addr r = r.regValue reg := by
  have checked : argumentGuardPCs.all (fun pc => decide (pc ∈ registerGuardSites.map Prod.fst ∨
      pc ∈ descriptorLoads.map (fun item => item.2.pc))) = true := rfl
  rcases of_decide_eq_true (List.all_eq_true.mp checked pc marked) with hit | hit
  · obtain ⟨⟨pc, op⟩, member, rfl⟩ := List.mem_map.mp hit
    exact .inl ⟨op, checkedGuard member⟩
  · obtain ⟨⟨reg, x⟩, member, rfl⟩ := List.mem_map.mp hit
    exact .inr ⟨reg, x, rfl, checkedDescriptor member⟩

theorem guardKeepsTables {pc} (site : pc ∈ argumentGuardPCs) :
    ∃ row, table.lookup pc.toNat = some row ∧ ∀ k,
      .reg 7 ∉ (row.effect k).components ∧ .reg 2 ∉ (row.effect k).components := by
  simp only [argumentGuardPCs, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

/-- Both observed one-word descriptor tables are readable on the raw RAM and watched in PID 1. -/
theorem descriptors {s initial input} (v : EntryView s initial) (fp : Footprint v .p256)
    (valid : sec1Op.valid initial input) (obs : sec1Op.observed s input)
    {regNo : Syntax.Reg} (which : regNo = .rdi ∨ regNo = .rdx) :
    MemReadable initial (initial.regValue regNo) 8 ∧
      ∀ j < 8, v.watch (initial.regValue regNo + BitVec.ofNat 64 j) := by
  obtain ⟨_,call⟩ := valid
  exact singletonDescriptors v fp call obs.1.2.1 which

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
