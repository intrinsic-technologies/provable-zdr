import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Contracts.Wire.WriteRegionTransfers

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire Census CallSetup

/-- The gate_main success and error paths after READY or the launch return.
REP may retry the deadline sleep before issuing its ciphertext write. -/
def sealedMainPCs (reply : Bool) : List Nat :=
  if reply then
    [0x400ecf, 0x400ed2, 0x400ed8, 0x400edd, 0x400edf, 0x400ee2, 0x400ee9, 0x400eed, 0x400eef,
     0x400ef2, 0x400ef5, 0x400ef8, 0x400efa, 0x400efe, 0x400f00, 0x400f07, 0x400f0a, 0x400f0e,
     0x400f12, 0x400f16, 0x400f1a, 0x400f1e, 0x400f22, 0x400f26, 0x400f2a, 0x400f2d, 0x400f2f,
     0x400f36, 0x400f3b, 0x400f42, 0x400f47, 0x400f4c, 0x400f51, 0x400f54, 0x400f56, 0x400f5b,
     0x400f5f, 0x400f61, 0x400f64, 0x400f6a, 0x400f71, 0x400f76, 0x400f7d, 0x400f82, 0x400f88,
     0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2, 0x400fa9]
  else
    [0x400e4a, 0x400e4d, 0x400e53, 0x400e5a, 0x400e5f, 0x400e66, 0x400e6b, 0x400e6f, 0x400e75]

private def projected : BitVec 64 × StepKind → Option (Nat × List Nat)
  | (pc,.ord _ (.fall dst)) => some (pc.toNat,[dst.toNat])
  | (pc,.ord _ (.branch dst none)) => some (pc.toNat,[dst.toNat])
  | (pc,.ord _ (.branch dst (some fall))) => some (pc.toNat,[dst.toNat,fall.toNat])
  | _ => none

private def rows := F400980P1.entries ++ F400980P2.entries

private theorem step_rows : StepRegion rows := by
  intro p mem
  rcases List.mem_append.mp mem with first | second
  · exact F400980P1.step_region p first
  · exact F400980P2.step_region p second

private theorem jump_or_fall {h s w i u es targets} (inv : Invariant installed h s w)
    (sel : Control.selected s) (row : (s.RIP.toNat,targets) ∈ rows.filterMap projected)
    (step : Engine.step P s (.run i) = .next u es) : Control.selected u ∧ u.RIP.toNat ∈ targets := by
  obtain ⟨⟨p,kind⟩,inside,proj⟩ := List.mem_filterMap.mp row
  cases kind with
  | sys => cases proj
  | ord se target =>
    cases target <;> try cases proj
    case fall dst =>
      obtain ⟨pc,rfl⟩ := Prod.mk.inj (Option.some.inj proj)
      obtain ⟨tables,_,landed,_,_⟩ := step_rows _ inside inv sel (BitVec.toNat_inj.mp pc.symm) step
      exact ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,by simp [landed]⟩
    case branch dst other =>
      cases other <;> obtain ⟨pc,rfl⟩ := Prod.mk.inj (Option.some.inj proj)
      all_goals
        obtain ⟨tables,_,_,_,_,_,taken | ⟨f,fall,landed,_⟩⟩ :=
          step_rows _ inside inv sel (BitVec.toNat_inj.mp pc.symm) step
        all_goals refine ⟨⟨tables.current.trans sel.1,tables.task ▸ sel.2⟩,?_⟩
        all_goals first | simp [taken] | cases fall <;> simp [landed]

set_option maxRecDepth 8192 in
private theorem listed (reply : Bool) : ∀ p ∈ sealedMainPCs reply,
    (p = (if reply then 0x400f7d else 0x400e66)) ∨ (reply = true ∧ p = 0x400f56) ∨
    ∃ row ∈ rows.filterMap projected, row.1 = p ∧
      ∀ dst ∈ row.2, dst ∈ sealedMainPCs reply ∨ dst = 0x4009a6 ∨ dst = 0x40108a := by
  cases reply <;> decide +kernel

/-- Every non-CALL instruction in both tails stays there or enters the
common epilogue or scrub loop. Each CALL records its own measured return. -/
theorem sealed_main_step (reply : Bool) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (loc : s.RIP.toNat ∈ sealedMainPCs reply)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (u.RIP.toNat ∈ sealedMainPCs reply ∨ u.RIP = 0x4009a6 ∨ u.RIP = 0x40108a ∨
      ∃ f tail, callStack (h ++ [⟨s,.run i,u,es⟩]) = f :: tail ∧
        ((u.RIP = 0x400160 ∧ f.continuation = (if reply then 0x400f82 else 0x400e6b)) ∨
          (reply = true ∧ u.RIP = 0x400330 ∧ f.continuation = 0x400f5b))) := by
  rcases listed reply _ loc with write | ⟨rfl,sleep⟩ | ⟨⟨p,targets⟩,row,rfl,allNext⟩
  · have pc : s.RIP = (if reply then 0x400f7d else 0x400e66) := by
      cases reply <;> exact BitVec.toNat_inj.mp write
    have direct : gateCallLength s.RIP.toNat = some 5 := by rw [pc]; cases reply <;> decide +kernel
    have dest : relativeBranchAt s.RIP.toNat = some (0x400160 : BitVec 64) := by
      rw [pc]; cases reply <;> decide +kernel
    obtain ⟨selected,branch,f,tail,head,back⟩ := direct_site_call inv sel direct step
    refine ⟨selected,.inr (.inr (.inr ⟨f,tail,head,.inl ⟨Option.some.inj (branch.symm.trans dest),?_⟩⟩))⟩
    rw [back,pc]
    cases reply <;> rfl
  · have pc : s.RIP = 0x400f56 := BitVec.toNat_inj.mp sleep
    obtain ⟨selected,branch,f,tail,head,back⟩ := direct_site_call inv sel (by rw [sleep]; decide +kernel) step
    refine ⟨selected,.inr (.inr (.inr ⟨f,tail,head,.inr ⟨rfl,?_,?_⟩⟩))⟩
    · rw [sleep] at branch
      exact (Option.some.inj ((by decide +kernel : relativeBranchAt 0x400f56 = some (0x400330 : BitVec 64)).symm.trans branch)).symm
    · rw [back,pc]; rfl
  · obtain ⟨selected,hit⟩ := jump_or_fall inv sel row step
    refine ⟨selected,?_⟩
    rcases allNext _ hit with stay | epilogue | scrub
    · exact .inl stay
    · exact .inr (.inl (BitVec.toNat_inj.mp epilogue))
    · exact .inr (.inr (.inl (BitVec.toNat_inj.mp scrub)))

end ProvableZdr.Gate.Proof
