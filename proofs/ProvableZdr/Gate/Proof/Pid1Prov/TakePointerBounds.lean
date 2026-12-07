import ProvableZdr.Gate.Proof.Pid1Prov.PointerCaller
import ProvableZdr.Gate.Proof.Sub.Kept.SlotLoops.ScrubSrc
import ProvableZdr.Gate.Census.Rows.F405e70

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept
open Sub.Kept.SlotLoops

private def takeCalls : List Nat := [0x405f35, 0x405f6f, 0x405fa8]
private def takeBody (call : Nat) : Row where
  anchors := [Span.at call]
  live := [⟨0x406010, 0x406027, [call]⟩, ⟨0x40602f, 0x406046, [call]⟩]
  regs := [.rdi, .rsp]

set_option maxRecDepth 65536 in
private theorem takeRows : ∀ c ∈ takeCalls, (takeBody c).closed = true := by
  decide +kernel

private theorem takeSetupStep {c} (member : c ∈ takeCalls) :
    OwnStep (c - 11) (fun _ u => u.regValue .rdi = u.regValue .rsp) := by
  have source : OwnStep (c - 11) (fun s u => u.regValue .rdi = s.regValue .rsp ∧ Keeps [.rsp] s u) := by
    simp only [takeCalls, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ownStep_keep F405e70.row405f2a rfl _ (by decide) fun effect => effect.writes
    · exact ownStep_keep F405e70.row405f64 rfl _ (by decide) fun effect => effect.writes
    · exact ownStep_keep F405e70.row405f9d rfl _ (by decide) fun effect => effect.writes
  refine ⟨fun inv on pc step => ?_⟩
  obtain ⟨active, dst, keep⟩ := source.step inv on pc step
  exact ⟨active, dst.trans (keep .rsp (by simp)).symm⟩

private theorem takeSetupKeep {c} (member : c ∈ takeCalls) :
    OwnStep (c - 8) (fun s u => True ∧ Keeps [.rdi, .rsp] s u) ∧
    OwnStep (c - 3) (fun s u => True ∧ Keeps [.rdi, .rsp] s u) := by
  simp only [takeCalls, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨ownStep_keep F405e70.row405f2d rfl _ (by decide) fun _ => trivial,
      ownStep_keep F405e70.row405f32 rfl _ (by decide) fun _ => trivial⟩
  · exact ⟨ownStep_keep F405e70.row405f67 rfl _ (by decide) fun _ => trivial,
      ownStep_keep F405e70.row405f6c rfl _ (by decide) fun _ => trivial⟩
  · exact ⟨ownStep_keep F405e70.row405fa0 rfl _ (by decide) fun _ => trivial,
      ownStep_keep F405e70.row405fa5 rfl _ (by decide) fun _ => trivial⟩

private theorem takeAtCall {c} (member : c ∈ takeCalls) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (ip : s.RIP.toNat = c) : s.regValue .rdi = s.regValue .rsp := by
  have checked : ∀ pc ∈ takeCalls, PrevOK (pc - 3, pc) = true ∧
      PrevOK (pc - 8, pc - 3) = true ∧ PrevOK (pc - 11, pc - 8) = true := by decide +kernel
  obtain ⟨keep8, keep3⟩ := takeSetupKeep member
  obtain ⟨prev3, e3, _, _, _, active3, ip3, inv3, src3, ⟨_, p3⟩, cap3⟩ :=
    SlotLoops.prev_step_with_src inv src on ip (checked _ member).1 keep3
  obtain ⟨prev8, e8, _, _, _, active8, ip8, inv8, src8, ⟨_, p8⟩, cap8⟩ :=
    SlotLoops.prev_step_with_src inv3 src3 active3 ip3 (checked _ member).2.1 keep8
  obtain ⟨_, _, _, _, _, _, _, _, _, written, cap11⟩ :=
    SlotLoops.prev_step_with_src inv8 src8 active8 ip8 (checked _ member).2.2 (takeSetupStep member)
  rw [SlotLoops.reg_of_cap cap3 .rdi, p3 .rdi (by simp), SlotLoops.reg_of_cap cap8 .rdi, p8 .rdi (by simp),
    SlotLoops.reg_of_cap cap11 .rdi, SlotLoops.reg_of_cap cap3 .rsp, p3 .rsp (by simp),
    SlotLoops.reg_of_cap cap8 .rsp, p8 .rsp (by simp), SlotLoops.reg_of_cap cap11 .rsp]
  exact written

private theorem takeCallStep {c} (member : c ∈ takeCalls) {h s w i u es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (ip : s.RIP.toNat = c) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdi = u.regValue .rsp + 8 := by
  have ready := takeAtCall member inv src on ip
  have checked : ∀ k ∈ takeCalls, k < 2^64 ∧
      regsOK { anchors := [], live := [], regs := [.rdi] } k = true := by decide +kernel
  have keep := own_regs (ip.symm ▸ (checked _ member).2) inv on rfl step .rdi (by simp)
  have atPC := SlotLoops.ripOf ip (checked _ member).1
  have sp : u.regValue .rsp = s.regValue .rsp - 8 := by
    simp only [takeCalls, List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (F405e70.step405f35 inv on atPC step).2.1.1
    · exact (F405e70.step405f6f inv on atPC step).2.1.1
    · exact (F405e70.step405fa8 inv on atPC step).2.1.1
  rw [keep, ready, sp]
  bv_omega

private theorem takeRegisters {h s w c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (site : c ∈ takeCalls) (before : s.RIP.toNat ∈ takeStoreSources)
    (chain : [c] <+: callSites h) : s.regValue .rdi = s.regValue .rsp + 8 := by
  have located : ∀ k ∈ takeStoreSources, (0x406010 ≤ k ∧ k ≤ 0x406027) ∨
      (0x40602f ≤ k ∧ k ≤ 0x406046) := by decide
  have live : ∃ p ∈ (takeBody c).live, onSpan h (ThreadContext.capture s) p := by
    rcases located _ before with ⟨lo,hi⟩ | ⟨lo,hi⟩
    · exact ⟨_, List.mem_cons_self, lo, hi, chain⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, lo, hi, chain⟩
  have holds := SlotLoops.holds_of_src (takeRows _ site) rfl rfl inv src
  obtain ⟨pre, e, v, tail, j, cut, old, choice, active, anchor, regs, _⟩ := holds _ (here_capture on) live
  have edge := (after_edge (cut ▸ inv.reached)).1
  rw [choice] at edge
  rw [show s.regValue .rdi = (ThreadContext.capture s).get .rdi from rfl,
    show s.regValue .rsp = (ThreadContext.capture s).get .rsp from rfl,
    regs .rdi (by simp [takeBody]), regs .rsp (by simp [takeBody])]
  rcases anchor with ⟨_, a, listed, placed⟩ | ⟨_, listed, _⟩
  · obtain rfl := List.mem_singleton.mp listed
    have lo : c ≤ e.before.RIP.toNat := placed.1
    have hi : e.before.RIP.toNat ≤ c := placed.2.1
    exact takeCallStep site old (src_prefix src cut) active (Nat.le_antisymm hi lo) edge
  · simp [takeBody] at listed

private theorem takeCallerChecked {c ret : Nat} (row : (c, .call 0x406010 ret) ∈ successors) :
    c ∈ takeCalls ∧ ret = c + 5 := by
  have all : successors.all (fun row => match row.2 with
    | .call 0x406010 ret => takeCalls.contains row.1 && ret == row.1 + 5
    | _ => true) = true := by decide +kernel
  have checked := List.all_eq_true.mp all _ row
  simpa only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] using checked

theorem takePointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (before : s.RIP.toNat ∈ takeStoreSources) (after : u.RIP.toNat ∈ takePtrTargets) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have sources : ∀ pc ∈ takeStoreSources, ReleasePC.reached pc = true ∧ fnOf pc = 0x406010 ∧
      Sub.Pid1Stack.topSpec pc = .offs [0] ∧ gateKeepsFrames pc = true ∧
      regsOK {anchors := [], live := [], regs := [.rdi]} pc = true := by decide +kernel
  obtain ⟨real, fn, spec, stays, keep⟩ := sources _ before
  obtain ⟨f, first, site⟩ := selectedCaller inv src on real fn (by decide)
  obtain ⟨sitePC, continuation⟩ := takeCallerChecked site
  obtain ⟨tail, head⟩ := List.head?_eq_some_iff.mp first
  have member : f ∈ callStack h := head ▸ List.mem_cons_self
  have chain : [f.edge.before.RIP.toNat] <+: callSites h := by
    rw [callSites, head]
    exact ⟨_, rfl⟩
  have values := takeRegisters inv src on sitePC before chain
  have top := src.extra.pid1Frames.2.2.1.visible _ (Control.activeContext on.1 on.2)
  change Sub.Pid1Stack.TopAt (Sub.Pid1Stack.topSpec s.RIP.toNat) (callStack h) (s.regValue .rsp).toNat at top
  rw [spec] at top
  obtain ⟨g, rest, hg, off, allowed, slot⟩ := top
  have sameFrame := (List.cons.inj (head.symm.trans hg)).1
  obtain rfl := List.mem_singleton.mp allowed
  have sp : f.slot = s.regValue .rsp := BitVec.eq_of_toNat_eq (by simpa [← sameFrame] using slot)
  have kept := own_regs keep inv on rfl step .rdi (by simp)
  have address : u.regValue .rdi = f.edge.before.regValue .rsp := by
    rw [kept, values, ← sp]
    change f.edge.before.regValue .rsp - 8 + 8 = f.edge.before.regValue .rsp
    bv_omega
  have bound := (Sub.Pid1Stack.frame_slot_bounds inv (fun split => (src.past split).1.2.pid1Frames.2.1) member).2
  have room : (f.edge.before.regValue .rsp).toNat + 0x10 ≤ 2^64 := by
    change (f.edge.before.regValue .rsp - 8).toNat + 8 ≤ 0x554728 at bound
    bv_omega
  let call := (f.edge.before.RIP.toNat, f.continuation.toNat)
  have targets : ∀ c ∈ takeCalls, ∀ pc ∈ takePtrTargets,
      argumentDispPointer pc .rdi (c, c + 5) 0 0x10 = true := by decide +kernel
  have check := targets _ sitePC _ after
  rw [← continuation] at check
  let e : Edge := ⟨s, .run i, u, es⟩
  have same : callStack (h ++ [e]) = callStack h := by
    rw [callStack_snoc, stackChange_of_keepPC (e := e) stays]; rfl
  have origin : (⟨.argument 0 call.1 .rsp, 0⟩ : Slot).At (h ++ [e])
      (f.edge.before.regValue .rsp).toNat := by
    refine ⟨_, ⟨f, ?_, rfl, rfl⟩, by simp⟩
    rw [same, head]
    rfl
  exact argumentDispLanding (call := call) check reached (congrArg BitVec.toNat address) room origin
    (callerGuard_after inv src first rfl rfl stays step)

end ProvableZdr.Gate.Proof.Pid1Prov
