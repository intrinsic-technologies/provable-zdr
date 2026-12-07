import ProvableZdr.Gate.Contracts.Wire.SiteControl
import ProvableZdr.Gate.Contracts.CallSetup.JumpForm
import ProvableZdr.Gate.Contracts.Wire.WriteWrapperPeers
import ProvableZdr.Gate.Contracts.Wire.Entry

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs Proof.CallSetup

/-- The two FAIL headers, the scrub loop and the gate_main epilogue. -/
def failStraight : List (Nat × Nat) := [
  (0x4009a6,0x4009aa), (0x4009aa,0x4009ab), (0x4009ab,0x4009ad), (0x4009ad,0x4009af),
  (0x4009af,0x4009b1), (0x4009b1,0x4009b3), (0x4009b3,0x4009b4), (0x40105c,0x401061),
  (0x401061,0x401068), (0x401068,0x40106f), (0x40106f,0x401074), (0x401074,0x40107b),
  (0x401080,0x401084), (0x40108a,0x401091), (0x401091,0x401094), (0x401094,0x401098),
  (0x401098,0x40109c), (0x40109c,0x4010a0), (0x4010a0,0x4010a4), (0x4010a4,0x4010a8),
  (0x4010a8,0x4010ac), (0x4010ac,0x4010b0), (0x4010b0,0x4010b4), (0x4010b4,0x4010b8),
  (0x4010b8,0x4010bc), (0x4010bc,0x4010c0), (0x4010c0,0x4010c4), (0x4010c4,0x4010c8),
  (0x4010c8,0x4010cc), (0x4010cc,0x4010d0), (0x4010d0,0x4010d4), (0x4010d4,0x4010d8),
  (0x4010d8,0x4010dc), (0x4010dc,0x4010e0), (0x4010e0,0x4010e6), (0x4010e8,0x4010ed),
  (0x4010ef,0x4010f2), (0x4010f2,0x4010f9), (0x4010f9,0x4010fd), (0x4010ff,0x401102),
  (0x401102,0x401105), (0x401105,0x401108), (0x40110a,0x40110e), (0x401110,0x401117),
  (0x401117,0x40111a), (0x40111a,0x40111e), (0x40111e,0x401122), (0x401122,0x401126),
  (0x401126,0x40112a), (0x40112a,0x40112e), (0x40112e,0x401132), (0x401132,0x401136),
  (0x401136,0x40113a), (0x40113a,0x40113d), (0x40113f,0x401146), (0x40114b,0x401150),
  (0x401150,0x401157), (0x401157,0x40115e), (0x40115e,0x401163), (0x401163,0x40116a)]

def failJumps : List (Nat × JumpForm) := [
  (0x40000f,.jmp32 0x0000006f), (0x401084,.jcc32 5 0xfffff91c),
  (0x4010e6,.jcc8 5 0xa9), (0x4010ed,.jcc8 4 0x50),
  (0x4010fd,.jcc8 4 0x0b), (0x401108,.jcc8 5 0xf5),
  (0x40110e,.jcc8 2 0x2f), (0x40113d,.jcc8 5 0xd8),
  (0x401146,.jmp32 0xfffffa12), (0x40116f,.jmp32 0xfffff832)]

def failMain : List Nat :=
  failStraight.map Prod.fst ++ failJumps.map Prod.fst ++ [0x40107b,0x40116a,0x4009b4]

/-- Inside write, the recorded CALL must return to one of the two FAIL branches. -/
def FailLocation (frames : List CallFrame) (pc : BitVec 64) : Prop :=
  pc.toNat ∈ failMain ∨
    ((pc ∈ writePrelude.sites ∨ pc = writePrelude.issue ∨ pc = 0x400170) ∧
      ∃ f tail, frames = f :: tail ∧ f.continuation.toNat ∈ [0x401080,0x40116f])

theorem fail_mark_control {h s} (mark : enterSite s = some .fail) : SiteControl FailLocation h s := by
  have cur : s.external.current = some pid1 := by
    apply Classical.byContradiction; intro missed; simp [enterSite,missed] at mark
  have user : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction; intro missed; simp [enterSite,cur,missed] at mark
  refine site_control_selected (h := h) (allowed := FailLocation) ⟨cur,user⟩ ?_
  left
  have member : s.RIP.toNat ∈ ReleasePC.failHeaders := by
    apply Classical.byContradiction
    intro missed
    simp only [enterSite,cur,user,bne,beq_self_eq_true,Bool.not_true,Bool.false_or,
      Bool.false_eq_true,ite_false,ite_eq_right missed] at mark
    repeat first | contradiction | split at mark
  have table : ∀ pc ∈ ReleasePC.failHeaders, pc ∈ failMain := by decide +kernel
  exact table _ member

/-- The only measured SYSCALL in the FAIL region is the scalar write. -/
theorem fail_region_issue {h s} (control : SiteControl FailLocation h s) (active : Control.selected s)
    (measured : s.RIP ∈ syscallPCs) : s.RIP = 0x40016e := by
  have pc := control _ (.inl ⟨active,rfl⟩)
  change FailLocation (callStack h) s.RIP at pc
  have listed : s.RIP.toNat ∈ syscallPCs.map BitVec.toNat := List.mem_map.mpr ⟨_,measured,rfl⟩
  have table : ∀ p ∈ syscallPCs.map BitVec.toNat, p ∉ failMain ∧
      (p ∈ writePrelude.sites.map BitVec.toNat ∨ p = writePrelude.issue.toNat ∨ p = 0x400170 → p = 0x40016e) :=
    by decide +kernel
  obtain ⟨outside,only⟩ := table _ listed
  rcases pc with main | ⟨wherePC,_⟩
  · exact (outside main).elim
  refine BitVec.toNat_inj.mp (only ?_)
  rcases wherePC with inside | same | ret
  · exact .inl (List.mem_map.mpr ⟨_,inside,rfl⟩)
  · exact .inr (.inl (congrArg BitVec.toNat same))
  · exact .inr (.inr (congrArg BitVec.toNat ret))

end ProvableZdr.Gate.Contracts.Wire
