import ProvableZdr.Gate.Contracts.Wire.FailRegion

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs Proof.CallSetup

/-- The DOC header and comparison, and the cold slice-bounds path to cleanup. -/
def documentStraight : List (Nat × Nat) := [
  (0x400d56,0x400d60), (0x400d60,0x400d62), (0x400d62,0x400d64), (0x400d64,0x400d6a),
  (0x400d6a,0x400d6e), (0x400d6e,0x400d74), (0x400d7a,0x400d81), (0x400d81,0x400d88),
  (0x400d88,0x400d8b), (0x400d90,0x400d93), (0x401183,0x401188), (0x401188,0x40118a),
  (0x40118a,0x40118d), (0x405e40,0x405e41), (0x405e41,0x405e44), (0x405e30,0x405e31),
  (0x405e31,0x405e34), (0x4003f0,0x4003f1)]

def documentJumps : List (Nat × JumpForm) := [
  (0x400d74,.jcc32 3 0x409), (0x400d93,.jcc32 4 0x2f1), (0x400d99,.jmp32 0xfffffc08)]

def documentPanicCalls : List (Nat × Nat) := [
  (0x40118d,0x405e40), (0x405e44,0x405e30), (0x405e34,0x4003f0), (0x4003f1,0x400083)]

def documentMain : List Nat :=
  documentStraight.map Prod.fst ++ documentJumps.map Prod.fst ++ documentPanicCalls.map Prod.fst ++ [0x400d8b]

/-- After the DOC comparison, the scrub loop and epilogue are shared with
FAIL. The DOC call has its own saved continuation. -/
def DocumentLocation (frames : List CallFrame) (pc : BitVec 64) : Prop :=
  FailLocation frames pc ∨ pc.toNat ∈ documentMain ∨
    ((pc ∈ writePrelude.sites ∨ pc = writePrelude.issue ∨ pc = 0x400170) ∧
      ∃ f tail, frames = f :: tail ∧ f.continuation = 0x400d90)

theorem document_mark_control {h s} (mark : enterSite s = some .document) : SiteControl DocumentLocation h s := by
  have cur : s.external.current = some pid1 := by
    apply Classical.byContradiction; intro missed; simp [enterSite,missed] at mark
  have user : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by
    apply Classical.byContradiction; intro missed; simp [enterSite,cur,missed] at mark
  refine site_control_selected (h := h) (allowed := DocumentLocation) ⟨cur,user⟩ (.inr (.inl ?_))
  have pc : s.RIP.toNat = ReleasePC.document := by
    simp only [enterSite,cur,user,bne,beq_self_eq_true,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false] at mark
    split at mark
    · contradiction
    · split at mark <;> first | assumption | contradiction | split at mark <;> contradiction
  rw [pc]; decide +kernel

/-- Checking every measured SYSCALL against both the DOC path and its
shared tail leaves the scalar write instruction. -/
theorem document_region_issue {h s} (control : SiteControl DocumentLocation h s) (active : Control.selected s)
    (measured : s.RIP ∈ syscallPCs) : s.RIP = 0x40016e := by
  have pc : DocumentLocation (callStack h) s.RIP := control _ (.inl ⟨active,rfl⟩)
  rcases pc with shared | main | ⟨inside,_⟩
  · exact fail_region_issue (site_control_selected (allowed := FailLocation) active shared) active measured
  · have disjoint : ∀ p ∈ syscallPCs.map BitVec.toNat, p ∉ documentMain := by decide +kernel
    exact (disjoint _ (List.mem_map.mpr ⟨_,measured,rfl⟩) main).elim
  · have only : ∀ p ∈ syscallPCs.map BitVec.toNat,
        p ∈ writePrelude.sites.map BitVec.toNat ∨ p = writePrelude.issue.toNat ∨ p = 0x400170 → p = 0x40016e :=
      by decide +kernel
    refine BitVec.toNat_inj.mp (only _ (List.mem_map.mpr ⟨_,measured,rfl⟩) ?_)
    rcases inside with before | same | ret
    · exact .inl (List.mem_map.mpr ⟨_,before,rfl⟩)
    · exact .inr (.inl (congrArg BitVec.toNat same))
    · exact .inr (.inr (congrArg BitVec.toNat ret))

end ProvableZdr.Gate.Contracts.Wire
