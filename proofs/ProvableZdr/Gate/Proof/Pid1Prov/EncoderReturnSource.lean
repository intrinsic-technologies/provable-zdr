import ProvableZdr.Gate.Proof.Pid1Prov.PointerCaller
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Census.Rows.F4011a0P06
import ProvableZdr.Gate.Census.Rows.F4011a0P07
import ProvableZdr.Gate.Census.Rows.F4063b0
import ProvableZdr.Gate.Census.Rows.F406520

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86 X86Proofs
open Census Census.Prov CallSetup Sub.Kept
open Sub.Kept.PhaseSrc (anchor_step pc_of_at)

private inductive Encoder where
  | text | bytes
  deriving DecidableEq

private def Encoder.entry : Encoder → Nat
  | .text => 0x4063b0
  | .bytes => 0x406520

private def Encoder.saveObject (a : Encoder) : Nat := a.entry + 0xe
private def Encoder.callHead (a : Encoder) : Nat := a.entry + 0x16
private def Encoder.callCopy (a : Encoder) : Nat := a.entry + 0x40

private structure EncoderCaller where
  encoder : Encoder
  setup : Nat
  call : Nat
  deriving DecidableEq

private def encoderCallers : List EncoderCaller := [
  ⟨.text, 0x402de5, 0x402df9⟩, ⟨.text, 0x402e33, 0x402e47⟩,
  ⟨.bytes, 0x402e5b, 0x402e68⟩, ⟨.text, 0x402e75, 0x402e89⟩,
  ⟨.bytes, 0x402e96, 0x402eab⟩]

private def encoderInput (site : EncoderCaller) : Row where
  anchors := [Span.at site.setup]
  live := [⟨site.setup + 8, site.call, []⟩,
    ⟨site.encoder.entry, site.encoder.callHead, [site.call]⟩,
    ⟨0x406410, 0x406516, [site.encoder.callHead, site.call]⟩]
  regs := [.rdi]

private def encoderObject (site : EncoderCaller) : Row where
  anchors := [Span.at site.encoder.saveObject [site.call]]
  live := [⟨site.encoder.saveObject + 3, site.encoder.callCopy, [site.call]⟩,
    ⟨0x406410, 0x406516, [site.encoder.callHead, site.call]⟩,
    ⟨0x4067f0, 0x40681e, [site.encoder.callCopy, site.call]⟩]
  regs := [.rbx]

set_option maxRecDepth 65536 in
private theorem encoderRbxClosed : ∀ site ∈ encoderCallers, (encoderObject site).closed = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem encoderRdiClosed : ∀ site ∈ encoderCallers, (encoderInput site).closed = true := by
  intro site listed
  simp only [encoderCallers, List.mem_cons, List.mem_nil_iff, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl <;> refine Row.closed_of_live rfl (by decide +kernel) ?_
  all_goals
    conv => lhs; arg 1; simp only [encoderInput]
    kept_spans

private theorem calculateInput {site} (listed : site ∈ encoderCallers) {h s w i u es}
    (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP.toNat = site.setup)
    (run : Engine.step P s (.run i) = .next u es) : u.regValue .rdi = 0x447a50 := by
  have hpc : s.RIP = BitVec.ofNat 64 site.setup := by
    have small : site.setup < 2^64 := pc ▸ s.RIP.isLt
    apply BitVec.eq_of_toNat_eq
    rw [pc]; exact (Nat.mod_eq_of_lt small).symm
  have span : ∀ c ∈ encoderCallers, 0x4011b1 ≤ c.setup ∧ c.setup ≤ 0x4057e4 := by decide
  have sp := phaseRsp_eq inv.endpoint.refined.machine sel hpc (by
    apply Or.inl
    rw [← hpc, pc]; exact span _ listed)
  have lea (row : FastEffectSite)
      (ip : s.RIP = row.pc)
      (value : ∀ a bits b, (row.effect (attemptState a bits)).Holds a b →
        b.regValue .rdi = a.regValue .rsp + 0x80) : u.regValue .rdi = 0x447a50 := by
    rw [value _ _ _ (row.step inv.endpoint.refined.machine sel ip run).1, sp]
    decide
  simp only [encoderCallers, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with (rfl | rfl | rfl | rfl | rfl)
  · exact lea F4011a0P06.row402de5 hpc (fun _ _ _ eff => eff.writes)
  · exact lea F4011a0P07.row402e33 hpc (fun _ _ _ eff => eff.writes)
  · exact lea F4011a0P07.row402e5b hpc (fun _ _ _ eff => eff.writes)
  · exact lea F4011a0P07.row402e75 hpc (fun _ _ _ eff => eff.writes)
  · exact lea F4011a0P07.row402e96 hpc (fun _ _ _ eff => eff.writes)

private theorem encoderInputValue {site} (listed : site ∈ encoderCallers) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (live : ∃ p ∈ (encoderInput site).live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .rdi = 0x447a50 := by
  have holds := Row.holds_regs_src (encoderInput site) (encoderRdiClosed _ listed)
    (by simp [encoderInput]) rfl (by simp [encoderInput]) inv src
  obtain ⟨pre, e, v, tail, i, cut, old, choice, on, anchor, regs, _⟩ :=
    holds _ (.inl (Control.activeContext sel.1 sel.2)) live
  rw [show s.regValue .rdi = (ThreadContext.capture s).get .rdi from rfl,
    regs .rdi (by simp [encoderInput])]
  rcases anchor with ⟨_, p, mem, atLea⟩ | ⟨_, mem, _⟩
  · obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP.toNat = site.setup := by
      have lo := atLea.1
      have hi := atLea.2.1
      change site.setup ≤ e.before.RIP.toNat at lo
      change e.before.RIP.toNat ≤ site.setup at hi
      omega
    exact calculateInput listed old on pc (anchor_step inv cut choice)
  · simp [encoderInput] at mem

private theorem encoderRbxInCopy {site} (listed : site ∈ encoderCallers) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (inside : onSpan h (ThreadContext.capture s) ⟨0x4067f0, 0x40681e, [site.encoder.callCopy, site.call]⟩) :
    s.regValue .rbx = 0x447a50 := by
  have holds := Row.holds_regs_src (encoderObject site) (encoderRbxClosed _ listed)
    (by simp [encoderObject]) rfl (by simp [encoderObject]) inv src
  obtain ⟨pre, e, v, tail, i, cut, old, choice, on, anchor, regs, _⟩ :=
    holds _ (.inl (Control.activeContext sel.1 sel.2)) ⟨_, by simp [encoderObject], inside⟩
  rw [show s.regValue .rbx = (ThreadContext.capture s).get .rbx from rfl,
    regs .rbx (by simp [encoderObject])]
  rcases anchor with ⟨_, p, mem, atMove⟩ | ⟨_, mem, _⟩
  · obtain rfl := List.mem_singleton.mp mem
    have inEncoder : onSpan pre (ThreadContext.capture e.before)
        ⟨site.encoder.entry, site.encoder.callHead, [site.call]⟩ := by
      have lo : site.encoder.saveObject ≤ e.before.RIP.toNat := atMove.1
      have hi : e.before.RIP.toNat ≤ site.encoder.saveObject := atMove.2.1
      refine ⟨?_, ?_, atMove.2.2⟩
      · change site.encoder.entry ≤ e.before.RIP.toNat
        simp [Encoder.saveObject] at lo
        omega
      · change e.before.RIP.toNat ≤ site.encoder.callHead
        simp [Encoder.saveObject, Encoder.callHead] at hi ⊢
        omega
    have rdi := encoderInputValue listed old (src_prefix src cut) on ⟨_, by simp [encoderInput], inEncoder⟩
    have pc := pc_of_at rfl rfl atMove.1 atMove.2.1 (small := by change site.encoder.saveObject < 2 ^ 64; cases site.encoder <;> decide)
    have run := anchor_step inv cut choice
    have setReg : e.after.regValue .rbx = e.before.regValue .rdi := by
      cases kind : site.encoder with
      | text =>
        rw [kind] at pc
        exact (F4063b0.row4063be.step old.endpoint.refined.machine on pc run).1.writes
      | bytes =>
        rw [kind] at pc
        exact (F406520.row40652e.step old.endpoint.refined.machine on pc run).1.writes
    exact setReg.trans rdi
  · simp [encoderObject] at mem

private theorem encoderCallers_complete (target : Encoder) :
    (successors.filter (fun p =>
      match p.2 with
      | .call callee _ => callee == target.entry
      | _ => false)).all
        (fun p => encoderCallers.any (fun site => decide (site.encoder = target) && site.call == p.1)) = true := by
  cases target <;> decide +kernel

private theorem encoder_outerCaller {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (a : Encoder) {inner : Nat}
    (call : f.edge.before.RIP.toNat = inner) (fn : fnOf inner = a.entry) :
    ∃ site ∈ encoderCallers, site.encoder = a ∧ [inner, site.call] <+: callSites h := by
  obtain ⟨older, stack⟩ := List.head?_eq_some_iff.mp head
  have link := (fnTop_of_parts inv (parts_of_src src) (past_of_src src)).linked
  rw [stack] at link
  have outer : FnAt older a.entry := by
    have atCall : FnAt older (fnOf (Sub.Pid1Stack.callPC f)) := link.1
    change FnAt older (fnOf f.edge.before.RIP.toNat) at atCall
    rw [call, fn] at atCall
    exact atCall
  cases older with
  | nil =>
    have outside : a.entry ∉ rootFns := by cases a <;> decide
    exact (outside outer).elim
  | cons parent rest =>
    have member : parent ∈ callStack h := stack ▸ List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨target, targetAt, flow⟩ := frame_flow inv member
    have eq : target = a.entry := Option.some.inj (targetAt.symm.trans outer)
    subst target
    have ok := List.all_eq_true.mp (encoderCallers_complete a) _
      (List.mem_filter.mpr ⟨flow, by simp⟩)
    obtain ⟨site, listed, both⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at both
    obtain ⟨kind, address⟩ := both
    refine ⟨site, listed, kind, ?_⟩
    rw [callSites, stack, List.map_cons, List.map_cons, call, address]
    exact ⟨_, rfl⟩

private theorem encoderRbxFromCaller {h s w f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (ip : s.RIP = 0x40681e) (head : (callStack h).head? = some f)
    (a : Encoder) (call : f.edge.before.RIP.toNat = a.callCopy) : s.regValue .rbx = 0x447a50 := by
  obtain ⟨site, listed, same, chain⟩ := encoder_outerCaller inv src head a call
    (by cases a <;> decide)
  refine encoderRbxInCopy listed inv src on ⟨?_, ?_, same ▸ chain⟩
  · change 0x4067f0 ≤ s.RIP.toNat; rw [ip]; decide
  · change s.RIP.toNat ≤ 0x40681e; rw [ip]; decide

theorem encoderReturnBase_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : EncoderReturnBase h s := by
  intro on ip f head fromCall
  rcases fromCall with text | bytes
  · exact encoderRbxFromCaller inv src on ip head .text (by rw [text]; rfl)
  · exact encoderRbxFromCaller inv src on ip head .bytes (by rw [bytes]; rfl)


private theorem encoderHeadCaller {pc ret : Nat} (row : (pc, .call 0x406410 ret) ∈ successors) :
    pc = Encoder.text.callHead ∨ pc = Encoder.bytes.callHead := by
  have all : successors.all (fun r => match r.2 with
    | .call 0x406410 _ => r.1 == Encoder.text.callHead || r.1 == Encoder.bytes.callHead
    | _ => true) = true := by decide +kernel
  simpa only [Bool.or_eq_true, beq_iff_eq] using List.all_eq_true.mp all _ row

theorem encoderHeadPointerStep {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (reached : ReleasePC.reached u.RIP.toNat = true)
    (selected : (s.RIP.toNat, u.RIP.toNat) ∈ encoderHeadLiteralPairs) :
    HoldsAt gateTable (h ++ [⟨s, .run i, u, es⟩]) u (ThreadContext.capture u) := by
  have checked : ∀ p ∈ encoderHeadLiteralPairs, ReleasePC.reached p.1 = true ∧ fnOf p.1 = 0x406410 ∧
      0x406410 ≤ p.1 ∧ p.1 ≤ 0x406516 ∧ regsOK {anchors := [], live := [], regs := [.rdi]} p.1 = true ∧
      literalDispPointer p.2 .rdi 0x447a50 FixedObject.phaseLocals.objectBound Control.phaseSP = true := by
    decide +kernel
  obtain ⟨real, fn, lo, hi, keep, target⟩ := checked _ selected
  obtain ⟨f, head, call⟩ := selectedCaller inv src on real fn (by decide)
  have outer : ∃ site ∈ encoderCallers, [site.encoder.callHead, site.call] <+: callSites h := by
    rcases encoderHeadCaller call with text | bytes
    · obtain ⟨site, listed, same, chain⟩ := encoder_outerCaller inv src head .text text (by decide)
      exact ⟨site, listed, same.symm ▸ chain⟩
    · obtain ⟨site, listed, same, chain⟩ := encoder_outerCaller inv src head .bytes bytes (by decide)
      exact ⟨site, listed, same.symm ▸ chain⟩
  obtain ⟨site, listed, chain⟩ := outer
  have value := encoderInputValue listed inv src on
    ⟨⟨0x406410, 0x406516, [site.encoder.callHead, site.call]⟩, by simp [encoderInput], lo, hi, chain⟩
  exact literalDispLanding target reached ((own_regs keep inv on rfl step .rdi (by simp)).trans value)
    ⟨_, rfl, rfl⟩ (by decide)

end ProvableZdr.Gate.Proof.Pid1Prov
