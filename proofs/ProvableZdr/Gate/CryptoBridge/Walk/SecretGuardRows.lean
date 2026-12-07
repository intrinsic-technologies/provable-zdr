import ProvableZdr.Gate.CryptoBridge.Walk.P256Descriptors
import ProvableZdr.Gate.CryptoBridge.Walk.SecretArena
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import P256.Proofs.SecretKeyWrapper.Entry.Guards

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Prelude Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open P256.Proofs.Program P256.Proofs.SecretKeyWrapper P256.Spec.Program.Routines
attribute [local instance] bodyBindings

private def registerGuardSites : List (BitVec 64 × GuardOp) :=
  [(0x101a38, .test64 6 6), (0x101a3b, .branch (.conditional 4) 6 0x268),
   (0x101a47, .test64 6 6), (0x101a4a, .branch (.conditional 4) 6 0x1bd),
   (0x101a50, .cmpImm 0 32), (0x101a54, .branch (.conditional 5) 6 0x24f),
   (0x101a5a, .mov64 14 8), (0x101a5d, .mov64 3 1)]

private def descriptorLoads : List (Syntax.Reg × ScalarLoad) :=
  [(.rdi, ⟨0x101a41, 3, .base 7 .none, 64, 6⟩), (.rdx, ⟨0x101a44, 3, .base 2 .none, 64, 0⟩)]

private theorem checkedGuard {pc op} (mem : (pc, op) ∈ registerGuardSites) : op.Registered table pc := by
  simp only [registerGuardSites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact GuardOp.register rfl (by first | trivial | exact ⟨by decide, by decide⟩) rfl rfl

private theorem checkedDescriptor {reg x} (mem : (reg, x) ∈ descriptorLoads) : x.Registered table ∧
    x.bits = 64 ∧ (reg = .rdi ∨ reg = .rdx) ∧ ∀ r : RamState, x.addr r = r.regValue reg := by
  simp only [descriptorLoads, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals refine ⟨ScalarLoad.register rfl ⟨rfl,rfl,rfl,rfl⟩ rfl, rfl, by simp, ?_⟩
  all_goals intro r; exact BitVec.add_zero _

theorem secret_guard_cases {pc} (marked : pc ∈ argumentGuardPCs) :
    (∃ op : GuardOp, op.Registered table pc) ∨ ∃ (reg : Syntax.Reg) (x : ScalarLoad), x.pc = pc ∧ x.Registered table ∧ x.bits = 64 ∧
      (reg = .rdi ∨ reg = .rdx) ∧ ∀ r : RamState, x.addr r = r.regValue reg := by
  have checked : argumentGuardPCs.all (fun pc => decide (pc ∈ registerGuardSites.map Prod.fst ∨
      pc ∈ descriptorLoads.map (fun item => item.2.pc))) = true := rfl
  rcases of_decide_eq_true (List.all_eq_true.mp checked pc marked) with hit | hit
  · obtain ⟨⟨pc, op⟩, member, rfl⟩ := List.mem_map.mp hit
    exact .inl ⟨op, checkedGuard member⟩
  · obtain ⟨⟨reg, x⟩, member, rfl⟩ := List.mem_map.mp hit
    exact .inr ⟨reg, x, rfl, checkedDescriptor member⟩

theorem secret_guard_keeps_tables {pc} (site : pc ∈ argumentGuardPCs) :
    ∃ row, table.lookup pc.toNat = some row ∧ ∀ k,
      .reg 7 ∉ (row.effect k).components ∧ .reg 2 ∉ (row.effect k).components := by
  simp only [argumentGuardPCs, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, fun _ => of_decide_eq_true rfl⟩

/-- Both observed one-word descriptor tables are readable on the raw RAM and watched in PID 1. -/
theorem secret_descriptors {s initial input} (v : EntryView s initial) (fp : Footprint v .p256)
    (valid : secretOp.valid initial input) (obs : secretOp.observed s input)
    {regNo : Syntax.Reg} (which : regNo = .rdi ∨ regNo = .rdx) :
    MemReadable initial (initial.regValue regNo) 8 ∧
      ∀ j < 8, v.watch (initial.regValue regNo + BitVec.ofNat 64 j) :=
  singletonDescriptors v fp valid.choose_spec obs.1.2.1 which

end ProvableZdr.Gate.CryptoBridge.P256Body
