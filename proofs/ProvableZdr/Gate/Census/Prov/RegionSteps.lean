import ProvableZdr.Gate.Census.Prov.RegionRows
import ProvableZdr.Gate.Census.Prov.RegionTable
import ProvableZdr.Gate.Census.Prov.IssueSpillFrame
import ProvableZdr.Gate.Census.All
import ProvableZdr.Gate.Census.Prov.SpillRows

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86.Syntax

set_option maxRecDepth 65536

private theorem rowKeeps {family} (rows : List (RegionRow family)) {h s i u es}
    (member : s.RIP.toNat ∈ rows.map RegionRow.pc) (m : Control.MachineControl h s)
    (on : Control.selected s) (run : Engine.step P s (.run i) = .next u es) : family.regsKept s u := by
  obtain ⟨row, _, ip⟩ := List.mem_map.mp member
  exact row.keeps m on (by rw [ip]; simp) run

private theorem drawCoverage : drawRows.map RegionRow.pc = retryBody.filter (fun pc => pc ∉ drawCalls) := by
  decide +kernel

private theorem sessionCoverage : sessionRows.map RegionRow.pc =
    (sessionIngress ++ [0x403761]).filter (fun pc => pc ∉ sessionCalls) := by decide +kernel

/-- Ordinary session-ingress sources fall through, branch or repeat. -/
private def ingressKindOK (p : BitVec 64 × StepKind) : Bool :=
  if (p.1.toNat ∈ sessionIngress ∨ p.1.toNat = 0x403761) ∧ p.1.toNat ∉ sessionCalls then
    match p.2 with
    | .ord _ (.fall _) | .ord _ (.branch _ _) | .ord _ (.rep _) => true
    | _ => false
  else true

private theorem ingressKinds : All.allEntries.all ingressKindOK = true := by
  decide +kernel

private theorem targetInFlow {h : List Edge} {s u : KernelState} {w : Cursor}
    {i : StepInputs} {es : List Event} {kind : StepKind}
    (inv : Invariant installed h s w) (on : Control.selected s)
    (source : s.RIP.toNat ∈ sessionIngress ∨ s.RIP.toNat = 0x403761) (ordinary : s.RIP.toNat ∉ sessionCalls)
    (row : (s.RIP, kind) ∈ All.allEntries)
    (run : Engine.step P s (.run i) = .next u es) :
    u.RIP.toNat ∈ phaseTargets (flowOf s.RIP.toNat kind) := by
  have checked := List.all_eq_true.mp ingressKinds (s.RIP, kind) row
  unfold ingressKindOK at checked
  rw [if_pos ⟨source, ordinary⟩] at checked
  have spec := All.allEntries_spec _ row inv on rfl run
  cases kind with
  | sys => simp at checked
  | ord se np =>
    cases np with
    | fall n =>
      have hs : u.RIP = n := spec.2.2.1
      rw [hs]; simp [flowOf, phaseTargets]
    | branch t fo =>
      have hs : u.RIP = t ∨ ∃ f, fo = some f ∧ u.RIP = f ∧ CallSetup.previousStart f.toNat = some s.RIP.toNat :=
        spec.2.2.2.2.2.2
      rcases hs with e | ⟨f, hf, e, _⟩
      · rw [e]; simp [flowOf, phaseTargets]
      · subst hf; rw [e]; simp [flowOf, phaseTargets]
    | rep fn =>
      have hs : u.RIP = s.RIP ∨ u.RIP = fn := spec.2.2.2.2.2
      rcases hs with e | e <;> rw [e] <;> simp [flowOf, phaseTargets]
    | _ => simp at checked

/-- Into a seal site from the session ingress: the target's R15 comes from the LEA at
`0x403764` or from an R15 site, its output word from the store at `0x4038a3` or from a word
site. -/
private def sealIngressOK (p : Nat × Flow) : Bool :=
  !((sessionIngress.contains p.1 || p.1 == 0x403761) && !(sessionCalls.contains p.1)) ||
    (phaseTargets p.2).all fun n =>
      (!(sealR15Sites.contains n) || p.1 == 0x403764 || sealR15Sites.contains p.1) &&
      (!(sealSpillSites.contains n) || p.1 == 0x4038a3 || sealSpillSites.contains p.1)

private theorem sealIngress : successors.all sealIngressOK = true := by
  decide +kernel

private theorem sealPredecessor {pc kind n} (source : pc.toNat ∈ sessionIngress ∨ pc.toNat = 0x403761)
    (ordinary : pc.toNat ∉ sessionCalls) (row : (pc, kind) ∈ All.allEntries) (target : n ∈ phaseTargets (flowOf pc.toNat kind)) :
    (n ∈ sealR15Sites → pc.toNat = 0x403764 ∨ pc.toNat ∈ sealR15Sites) ∧
      (n ∈ sealSpillSites → pc.toNat = 0x4038a3 ∨ pc.toNat ∈ sealSpillSites) := by
  have member : (pc.toNat, flowOf pc.toNat kind) ∈ successors := by
    rw [measured]
    exact List.mem_map_of_mem row
  have checked := List.all_eq_true.mp sealIngress _ member
  have live : ((sessionIngress.contains pc.toNat || pc.toNat == 0x403761) &&
      !(sessionCalls.contains pc.toNat)) = true := by
    simpa [List.contains_iff_mem] using ⟨source, ordinary⟩
  unfold sealIngressOK at checked
  simp only [live, Bool.not_true, Bool.false_or] at checked
  have at_n := List.all_eq_true.mp checked n target
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.contains_iff_mem, decide_eq_true_eq] at at_n
  constructor
  · intro live
    rcases at_n.1 with (bad | lea) | site
    · simp [live] at bad
    · exact .inl lea
    · exact .inr site
  · intro live
    rcases at_n.2 with (bad | store) | site
    · simp [live] at bad
    · exact .inl store
    · exact .inr site

private theorem lea_403764 {h s i u es} (m : Control.MachineControl h s) (on : Control.selected s)
    (ip : s.RIP = 0x403764) (run : Engine.step P s (.run i) = .next u es) :
    u.regValue .r15 = s.regValue .rbx + 0x1030b1 := by
  have eff := (F4011a0P09.row403764.step m on ip run).1
  have w := eff.writes
  simp [F4011a0P09.row403764, FastEffectSite.ofReg, X86Proofs.leaR64Effect, X86Proofs.Write.AllHold,
    X86Proofs.AddrMode.addr, X86Proofs.gprIndex, X86Proofs.gprNumber, X86Proofs.rexR,
    X86Proofs.Disp.value] at w
  simp [X86.State.regValue]
  simp only [X86Proofs.AddrMode.reg64, LinuxUserProofs.attemptState] at w
  exact w

private theorem outputCoverage : outputRows.map RegionRow.pc =
    sealR15Sites.filter (fun pc => pc ∉ outputCalls) := by decide +kernel

private theorem outputCalls_session : ∀ pc ∈ outputCalls, pc ∈ sessionCalls := by decide

private theorem seed_not_seal : (0x403761 : Nat) ∉ sealR15Sites ∧ (0x403761 : Nat) ∉ sealSpillSites ∧
    (0x403761 : Nat) ≠ 0x403764 ∧ (0x403761 : Nat) ≠ 0x4038a3 := by decide +kernel

private theorem store_r15 : (0x4038a3 : Nat) ∈ sealR15Sites := by decide +kernel
private theorem lea_ingress : (0x403764 : Nat) ∈ sessionIngress := by decide +kernel
private theorem store_not_seal : (0x4038a3 : Nat) ∉ sealSpillSites := by decide +kernel

/-- The seal facts at a session-ingress target, from the facts at the source. -/
private theorem sealExtra {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (from_ : s.RIP.toNat ∈ sessionIngress ∨ s.RIP.toNat = 0x403761) (ordinary : s.RIP.toNat ∉ sessionCalls)
    (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (run : Engine.step P s (.run i) = .next u es) :
    ∀ f ∈ sealValues u.RIP.toNat, f.Holds (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have sReached : ReleasePC.reached s.RIP.toNat = true := by
    obtain ⟨cs, source, _⟩ := facts
    change gateTable s.RIP.toNat = some cs at source
    unfold gateTable at source
    split at source
    · assumption
    · cases source
  obtain ⟨kind, rowE, _⟩ := All.stepSpec_of_reached sReached
  have pred := sealPredecessor from_ ordinary rowE (targetInFlow inv on from_ ordinary rowE run)
  have m := inv.endpoint.refined.machine
  have r15_at : ∀ {pc}, s.RIP.toNat = pc → pc ∈ sealR15Sites → s.regValue .r15 = 0x5510f1 :=
    fun ip live => sealR15_of_table (ctx := ThreadContext.capture s) (by rw [← ip] at live; exact live) facts
  intro f mem
  unfold sealValues at mem
  rcases List.mem_append.mp mem with r | wd
  · split at r
    next live =>
      obtain rfl := List.mem_singleton.mp r
      apply exactValue_iff.mpr
      change (u.regValue .r15).toNat = 0x5510f1
      rcases pred.1 live with lea | site
      · have ip : s.RIP = 0x403764 := BitVec.toNat_inj.mp lea
        have base : s.regValue .rbx = 0x44e040 :=
          sessionIngressBase_of_table (ctx := ThreadContext.capture s)
            (by change s.RIP.toNat ∈ sessionIngress; rw [lea]; exact lea_ingress) facts
        rw [lea_403764 m on ip run, base]
        rfl
      · have row : s.RIP.toNat ∈ outputRows.map RegionRow.pc := by
          rw [outputCoverage]
          exact List.mem_filter.mpr ⟨site, by simpa using fun c => ordinary (outputCalls_session _ c)⟩
        have kept : u.regValue .r15 = s.regValue .r15 :=
          rowKeeps (family := .output) outputRows row m on run
        rw [kept, r15_at rfl site]
        rfl
    next => cases r
  · split at wd
    next live =>
      obtain rfl := List.mem_singleton.mp wd
      apply sealWord_iff.mpr
      rcases pred.2 live with store | site
      · have ip : s.RIP = 0x4038a3 := BitVec.toNat_inj.mp store
        have written := IssueSpill.written .output m on store run
        change WordAt u 0x447b98 (s.regValue .r15).toNat at written
        have r15 := r15_at store store_r15
        rw [r15] at written
        exact written
      · have sourceWord := sealWord_of_table (ctx := ThreadContext.capture s) site facts
        by_cases memcpy : s.RIP.toNat = 0x403920
        · exact IssueSpill.output_kept inv on (.inr memcpy) sourceWord run
        · have notStore : s.RIP.toNat ≠ 0x4038a3 := fun e => store_not_seal (e ▸ site)
          have ingress : s.RIP.toNat ∈ sessionIngress := by
            rcases from_ with ok | seed
            · exact ok
            · exact (seed_not_seal.2.1 (seed ▸ site)).elim
          have base : s.regValue .rbx = 0x44e040 :=
            sessionIngressBase_of_table (ctx := ThreadContext.capture s) ingress facts
          exact IssueSpill.output_kept_seal inv on base site notStore memcpy sourceWord run
    next => cases wd

/-- Every ordinary transfer within the retry body transports the three seed pointers
and the phase stack pointer. This includes the conditional backedge. -/
theorem retryStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (from_ : s.RIP.toNat ∈ retryBody) (ordinary : s.RIP.toNat ∉ drawCalls)
    (to_ : u.RIP.toNat ∈ retryBody) (other : u.RIP.toNat ≠ 0x401453)
    (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (run : Engine.step P s (.run i) = .next u es) (reached : ReleasePC.reached u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have row : s.RIP.toNat ∈ drawRows.map RegionRow.pc := by simp [drawCoverage, from_, ordinary]
  obtain ⟨sp,bp,r12,r13⟩ := rowKeeps _ row inv.endpoint.refined.machine on run
  obtain ⟨v0,v1,v2,v3⟩ := retryRegisters_of_table from_ facts
  exact drawLanding reached to_ other ⟨sp.trans v0,bp.trans v1,r12.trans v2,r13.trans v3⟩

/-- The dispatcher supplies the clock-path ingress. Other measured rows take RBX
from their own table case, including the predecessor at 0x403a7e. -/
theorem sessionIngressStep {h s w i u es} (inv : Invariant installed h s w) (on : Control.selected s)
    (from_ : s.RIP.toNat ∈ sessionIngress ∨ s.RIP.toNat = 0x403761) (ordinary : s.RIP.toNat ∉ sessionCalls)
    (to_ : u.RIP.toNat ∈ sessionIngress) (facts : HoldsAt gateTable h s (ThreadContext.capture s))
    (run : Engine.step P s (.run i) = .next u es) (reached : ReleasePC.reached u.RIP.toNat = true) :
    HoldsAt gateTable (h ++ [⟨s,.run i,u,es⟩]) u (ThreadContext.capture u) := by
  have row : s.RIP.toNat ∈ sessionRows.map RegionRow.pc := by
    simpa [sessionCoverage,ordinary] using from_
  have kept : u.regValue .rbx = s.regValue .rbx := rowKeeps (family := .session) sessionRows row inv.endpoint.refined.machine on run
  refine sessionIngressLanding (ctx := ThreadContext.capture u) reached to_ (kept.trans ?_)
    (sealExtra inv on from_ ordinary facts run)
  cases from_ with
  | inl member => exact sessionIngressBase_of_table member facts
  | inr seed =>
    apply BitVec.toNat_inj.mp
    exact inv.endpoint.refined.machine.dispatcher.clockSession _ (Control.activeContext on.1 on.2)
      (.inl (by change 0x4036d3 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x403761; rw [seed]; decide))

end ProvableZdr.Gate.Proof.Census.Prov
