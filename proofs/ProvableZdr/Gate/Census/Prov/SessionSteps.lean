import ProvableZdr.Gate.Census.Prov.RegionTable
import ProvableZdr.Gate.Census.Prov.SpillRows

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs CallSetup

private def edges : List (Nat × Nat) :=
  sessionBlock.zip (sessionBlock.drop 1 ++ [0x403ab1])

private def advances (pair : Nat × Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = BitVec.ofNat 64 pair.1 →
    Engine.step P s (.run i) = .next u es →
    u.RIP = BitVec.ofNat 64 pair.2 ∧ u.regValue .rbx = s.regValue .rbx ∧ u.regValue .r15 = s.regValue .r15

private theorem advance (row : FastEffectSite) {src dst : Nat} (pc : row.pc = BitVec.ofNat 64 src)
    (keep : ∀ t, Component.reg 3 ∉ (row.effect t).components)
    (keepR15 : ∀ t, Component.reg 15 ∉ (row.effect t).components)
    (spec : StepSpec row.pc (.ord .keep (.fall (BitVec.ofNat 64 dst)))) : advances (src,dst) := by
  intro h s w i u es inv on ip run
  have where_ := ip.trans pc.symm
  have effect := row.step inv.endpoint.refined.machine on where_ run
  exact ⟨(spec inv on where_ run).2.2.1,
    effect.1.agrees.agree (.reg 3) (keep _) rfl,
    effect.1.agrees.agree (.reg 15) (keepR15 _) rfl⟩

private theorem effects : ∀ p ∈ edges, advances p := by
  intro p member
  change p ∈ [(0x403a81,0x403a88),(0x403a88,0x403a8f),(0x403a8f,0x403a99),
    (0x403a99,0x403aa0),(0x403aa0,0x403aa7),(0x403aa7,0x403aaa),(0x403aaa,0x403ab1)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro h s w i u es inv on ip run
  all_goals
    first
    | refine advance F4011a0P10.row403a81 (src := 0x403a81) (dst := 0x403a88) rfl ?_ ?_ F4011a0P10.step403a81 inv on ip run
    | refine advance F4011a0P10.row403a88 (src := 0x403a88) (dst := 0x403a8f) rfl ?_ ?_ F4011a0P10.step403a88 inv on ip run
    | refine advance F4011a0P10.row403a8f (src := 0x403a8f) (dst := 0x403a99) rfl ?_ ?_ F4011a0P10.step403a8f inv on ip run
    | refine advance F4011a0P10.row403a99 (src := 0x403a99) (dst := 0x403aa0) rfl ?_ ?_ F4011a0P10.step403a99 inv on ip run
    | refine advance F4011a0P10.row403aa0 (src := 0x403aa0) (dst := 0x403aa7) rfl ?_ ?_ F4011a0P10.step403aa0 inv on ip run
    | refine advance F4011a0P10.row403aa7 (src := 0x403aa7) (dst := 0x403aaa) rfl ?_ ?_ F4011a0P10.step403aa7 inv on ip run
    | refine advance F4011a0P10.row403aaa (src := 0x403aaa) (dst := 0x403ab1) rfl ?_ ?_ F4011a0P10.step403aaa inv on ip run
  all_goals
    intro t
    first
    | (change Component.reg 3 ∉ [Component.mem _ _, .rip]; simp)
    | (change Component.reg 3 ∉ [Component.reg _, .rip]; decide)
    | (change Component.reg 15 ∉ [Component.mem _ _, .rip]; simp)
    | (change Component.reg 15 ∉ [Component.reg _, .rip]; decide)

private theorem entries : ∀ pc ∈ sessionBlock, casesAt pc = [sessionCaseAt pc] := by
  intro pc mem
  have good : ∀ pc ∈ sessionBlock, pc ≠ 0x401450 ∧ pc ≠ 0x401458 ∧ (wrapperState pc).isNone := by decide +kernel
  obtain ⟨a,b,c⟩ := good pc mem
  simp [casesAt, a,b,Option.isNone_iff_eq_none.mp c,mem]

theorem sessionBase_of_table {h s ctx} (member : ctx.RIP.toNat ∈ sessionBlock)
    (facts : HoldsAt gateTable h s ctx) : ctx.get .rbx = BitVec.ofNat 64 FixedObject.session.bounds.1 := by
  obtain ⟨c, listed, holds⟩ := cases_of_table facts
  rw [entries _ member] at listed
  obtain rfl := List.mem_singleton.mp listed
  have sessionBase : FixedObject.session.bounds.1 = 0x44e040 := by decide
  have listed' : exactValue .rbx 0x44e040 ∈ (sessionCaseAt ctx.RIP.toNat).values := by
    simp [sessionCaseAt, sessionCase, sessionBase]
  have v := exactValue_iff.mp (holds.1 _ listed')
  apply BitVec.toNat_inj.mp
  rw [v, sessionBase]
  rfl

/-- The seven measured instructions through the four session stores keep
the full session base and establish the next table case on each real step. -/
theorem sessionStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (member : s.RIP.toNat ∈ sessionBlock) (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (run : Engine.step P s (.run i) = .next u es) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have base : s.regValue .rbx = BitVec.ofNat 64 FixedObject.session.bounds.1 := sessionBase_of_table member facts
  have places : edges.map Prod.fst = sessionBlock := by decide
  obtain ⟨⟨pc,dst⟩, hit, where_⟩ := List.mem_map.mp (places ▸ member)
  change pc = s.RIP.toNat at where_
  have ip : s.RIP = BitVec.ofNat 64 pc := by rw [where_]; simp
  obtain ⟨next, same, sameR15⟩ := effects _ hit inv on ip run
  have destinations : ∀ p ∈ edges, p.2 < 2^64 ∧ ReleasePC.reached p.2 = true ∧
      (p.2 ∈ sessionBlock ∨ needsSource p.2 = false) := by decide +kernel
  obtain ⟨lim, reach, live | free⟩ := destinations _ hit
  all_goals
    have place : u.RIP.toNat = dst := by rw [next]; exact Nat.mod_eq_of_lt lim
    have reached : ReleasePC.reached u.RIP.toNat = true := place ▸ reach
  · have quiet : ∀ n ∈ sessionBlock, (pointerStoreAt n).isNone := by decide +kernel
    have sealNone : ∀ p ∈ sessionBlock, sealValues p = [] := by decide +kernel
    refine ⟨casesAt dst, by change gateTable u.RIP.toNat = _; simp [gateTable, place, reach,pointerCases,
      Option.isNone_iff_eq_none.mp (quiet _ live)],
      sessionCaseAt dst, by simp [entries _ live], sessionCaseAt_holds (same.trans base)
        (fun f mem => by rw [sealNone dst live] at mem; cases mem)⟩
  · exact landing reached (place ▸ free)

end ProvableZdr.Gate.Proof.Census.Prov
