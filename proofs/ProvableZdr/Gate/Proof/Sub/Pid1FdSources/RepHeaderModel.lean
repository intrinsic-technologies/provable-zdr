import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhaseByte
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ServingModel
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Carrier

/-! # The preceding ready record had already closed its model descriptor -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept Sub.Pid1OpenSites

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem ready_stage {s : KernelState} {rx phase ready next}
    (rec : RecordMemory s rx phase ready next) (byte : Control.gateByte s 0x5510e0 = some 3) :
    Files.stage {phase := phase, pending := .empty} = .loaded := by
  cases phase <;> simp only [RecordMemory] at rec
  case attest => exact absurd ((Pid1Entries.stateByte rec.1).symm.trans byte) (by decide)
  case load key => exact absurd ((Pid1Entries.stateByte rec.1).symm.trans byte) (by decide)
  case weights kw k n => exact absurd ((Pid1Entries.stateByte rec.1).symm.trans byte) (by decide)
  case ready => rfl
  all_goals contradiction

theorem no_model_at_load_of_agreement (agree : SourceAgreement) (spill : SlotCalls.OutputSpill) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP.toNat = 0x400d10) (state : Control.gateByte s 0x5510e0 = some 3) :
    ¬ ModelOpen.SlotModel (pid1FdLedger h) := by
  have site : ∃ p ∈ parser.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400b66,0x400d32,[]⟩,by decide,by change 0x400b66 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x400d32; omega,List.nil_prefix⟩
  have closed := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RecordInput
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.parseClosed)
  obtain ⟨pre,e,w0,rest,i,cut,prior,dec,active,anchor,_,_,stay,_⟩ :=
    Row.holds_of_regs parser closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m)
      inv (parts_of_src src) (fun cut => parts_of_src (src_at src cut)) _ (here_capture on) site
  rcases anchor with ⟨_,p,pm,lo,hi,chain⟩ | ⟨_,never,_⟩
  · obtain rfl : p = Span.at 0x400b5d := List.mem_singleton.mp pm
    have ip : e.before.RIP.toNat = 0x400b5d := Nat.le_antisymm hi lo
    have start := dec ▸ step_at inv cut
    have eqByte : Control.gateByte s 0x5510e0 = Control.gateByte e.before 0x5510e0 := by
      apply after_anchor (C := fun _ t => Control.gateByte t 0x5510e0 = Control.gateByte e.before 0x5510e0)
        inv cut (state_step spill prior (src_at src cut) start (fun _ _ _ _ =>
          ⟨Span.at 0x400b5d,by decide,by rw [ip]; decide⟩))
      intro pr x post split old
      have atX : h = (pre ++ e :: pr) ++ x :: post := by simp [cut,split]
      obtain ⟨_,ix⟩ := inv_at inv atX
      apply Eq.trans _ old
      apply state_step spill ix (src_at src atX) (step_at inv atX)
      intro j dx sel measured
      obtain ⟨p,m,span⟩ := stay pr x post split _ (here_capture sel) measured
      exact ⟨p,m,has_of_on span⟩
    have record := prior.endpoint.memory.record ⟨active.1,active.2,BitVec.eq_of_toNat_eq ip⟩
    have ready := ready_stage record (eqByte.symm.trans state)
    have no := ModelOpen.loaded_no_model_of_agreement agree prior (src_at src cut) ready
    have ledger := ledger_stays (show fdSafe (parser.live ++ parser.anchors) = true by decide +kernel)
      (pre ++ [e]) h.length (Nat.le_refl _) inv (fun cut => (src.past cut).1.1) rest
      (by rw [cut]; simp) (by
        intro pr x post split ctx here measured
        simpa using stay pr x post split ctx here measured) (by
        intro ctx here _
        rw [Here.unique here (here_capture on)]
        obtain ⟨p,m,span⟩ := site
        exact ⟨p,List.mem_append_left _ m,span⟩) ⟨_,here_capture on⟩
    have atAnchor : fdReply e = none := by obtain ⟨_,d,_,_⟩ := e; change d = .run i at dec; subst d; rfl
    rw [ledger,pid1FdLedger_snoc_other atAnchor]
    exact no
  · cases never

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.RepPhase
