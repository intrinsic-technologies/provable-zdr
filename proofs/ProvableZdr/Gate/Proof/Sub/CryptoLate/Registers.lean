import ProvableZdr.Gate.Proof.Sub.CryptoLate.Region
import ProvableZdr.Gate.Census.FastSite

/-! # One register value over a region

`region_register` specializes `region_holds` to a register holding one value.
Sources inside the region are census rows that do not write the register and
relative jumps, which keep every GPR. Entry steps set the register. -/

namespace ProvableZdr.Gate.Proof.Sub.CryptoLate
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs CryptoBridge Census CallSetup

theorem RegionClosed.bounds {segs : List (Nat × Nat)} {gateCalls R srcs : List Nat}
    (closed : RegionClosed segs gateCalls R srcs = true) {want : Nat}
    (mem : want ∈ R) : 0x400000 < want ∧ want < 0x407000 := by
  simp only [RegionClosed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at closed
  have := closed.1 want mem
  exact ⟨this.1.1.1.2,this.1.1.2⟩

/-- The source PCs of a register region. -/
def regionSources (keeps : List FastEffectSite) (jumps : List (BitVec 64 × JumpForm)) (entries : List Nat) :
    List Nat :=
  keeps.map (fun r => r.pc.toNat) ++ jumps.map (fun j => j.1.toNat) ++ entries

theorem region_register_on (Q : List Edge → Prop) (trunc : ∀ {a b : List Edge}, Q (a ++ b) → Q a)
    (rmi : ∀ {h e w}, Q (h ++ [e]) → Invariant installed h e.before w → MachineInv e.before)
    (sb : ∀ {h s w}, Q h → Invariant installed h s w → Control.selected s →
      ∀ j : GateJumpTable, s.RIP = j.pc → (j.index s).toNat < j.count)
    (handlers : Pid1HandlerPremises) (frames : ∀ {h s w}, Q h → Invariant installed h s w → Census.FramesAt h)
    (segs : List (Nat × Nat)) (gateCalls R : List Nat) (g : Syntax.Reg) (v : BitVec 64)
    (keeps : List FastEffectSite) (jumps : List (BitVec 64 × JumpForm)) (entries : List Nat)
    (closed : RegionClosed segs gateCalls R (regionSources keeps jumps entries) = true)
    (calls : CallsClosed R = true)
    (inside : (keeps.map (fun r => r.pc.toNat) ++ jumps.map (fun j => j.1.toNat)).all R.contains = true)
    (preserve : ∀ row ∈ keeps, ∀ t, Component.reg (BitVec.ofNat 5 g.fin.val) ∉ (row.effect t).components)
    (jumpOK : jumps.all (fun j => j.2.check j.1) = true)
    (enter : ∀ {h s w i u es}, Q (h ++ [⟨s,.run i,u,es⟩]) → Invariant installed h s w → Control.selected s → s.RIP.toNat ∈ entries →
       Engine.step P s (.run i) = .next u es → u.RIP.toNat ∈ R → u.regValue g = v)
    (saved : g ∈ [.rbx,.rbp,.r12,.r13,.r14,.r15] ∨
      ReleasePC.cryptoCalls.all (fun row => !R.contains row.2.2) = true)
    (gateCross : ∀ {h s w i u es pre c body}, Q (h ++ [⟨s,.run i,u,es⟩]) → Invariant installed h s w → Control.selected s →
      Pid1Phase.RetSuccessor s → Engine.step P s (.run i) = .next u es → h = pre ++ c :: body →
      FrameInterval body [] → Control.selected c.before →
      (∃ j, c.decision = .run j ∧ Ordinary pid1 c.before j c.after) →
      c.before.RIP.toNat ∈ gateCalls → u.regValue g = c.before.regValue g)
    {h s w} (qh : Q h) (inv : Invariant installed h s w) : RegionHolds R (fun _ ctx => ctx.get g = v) s := by
  refine region_holds_on Q trunc rmi sb handlers frames segs gateCalls R _ _ closed calls ?_ ?_ ?_ qh inv
  · intro h s w i u es q prior act src before step _ mem
    change u.regValue g = v
    by_cases entry : s.RIP.toNat ∈ entries
    · exact enter q prior act entry step mem
    · have listed : s.RIP.toNat ∈ keeps.map (fun r => r.pc.toNat) ++ jumps.map (fun j => j.1.toNat) := by
        simp only [regionSources, List.mem_append] at src
        rcases src with listed | e
        · exact List.mem_append.mpr listed
        · exact absurd e entry
      have inR : s.RIP.toNat ∈ R := by
        have := List.all_eq_true.mp inside _ listed
        simpa using this
      have old : s.regValue g = v := before inR
      rcases List.mem_append.mp listed with kept | jumped
      · obtain ⟨row,member,eq⟩ := List.mem_map.mp kept
        obtain ⟨eff,_⟩ := row.step prior.endpoint.refined.machine act (BitVec.toNat_inj.mp eq.symm) step
        have agree := eff.agrees.agree (.reg (BitVec.ofNat 5 g.fin.val)) (preserve row member _) rfl
        have same : u.regValue g = s.regValue g := by cases g <;> exact agree
        exact same.trans old
      · obtain ⟨j,member,eq⟩ := List.mem_map.mp jumped
        have pcEq : s.RIP = j.1 := BitVec.toNat_inj.mp eq.symm
        have chk : j.2.check s.RIP = true := pcEq ▸ List.all_eq_true.mp jumpOK j member
        have range := RegionClosed.bounds closed inR
        obtain ⟨_,gprs,_⟩ := JumpForm.step j.2 prior.endpoint.refined.machine act
          (Nat.le_of_lt range.1) range.2 chk step
        have same : u.regValue g = s.regValue g := by
          unfold X86.State.regValue
          simp only [gprs]
        exact same.trans old
  · intro row member ret a b fact pres _
    change b.regValue g = v
    rcases saved with callee | none
    · exact (pres g callee).trans fact
    · exfalso
      have := List.all_eq_true.mp none row member
      simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at this
      exact this _ ret rfl
  · intro h s w i u es pre c body q prior act ret step split interval user ordinary site _ fact
    exact (gateCross q prior act ret step split interval user ordinary site).trans fact


end ProvableZdr.Gate.Proof.Sub.CryptoLate
