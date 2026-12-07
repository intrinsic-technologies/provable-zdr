import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsSlotLive
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.ModelOwnership
import ProvableZdr.Gate.Proof.ReceiveWeightsFd
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude X86Proofs CallSetup Census
open Sub.Kept Sub.Pid1FdSources Sub.Pid1FdSources.ModelOpen Sub.Pid1OpenSites

/-- R12 retains the fd across the write retry loop, including while PID 1 is
inside the wrapper and while a write is pending. -/
private def weightsR12 : Row where
  anchors := [Span.at 0x4031cb]
  live := [⟨0x4031d2,0x40320c,[]⟩,⟨0x400160,0x400170,[0x4031e9]⟩]
  regs := [.r12]

private def weightsRdi : Row where
  anchors := [Span.at 0x4031e0]
  live := [⟨0x4031e3,0x4031e9,[]⟩,⟨0x400160,0x40016e,[0x4031e9]⟩]
  regs := [.rdi]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem r12_closed : weightsR12.closed = true := by kept_closed weightsR12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rdi_closed : weightsRdi.closed = true := by kept_closed weightsRdi

private theorem keep_fd_and_slot (agree : SourceAgreement) {R : Row} {reg : X86.Syntax.Reg}
    (holds : ∀ {h s w}, Invariant installed h s w → SourceFacts h s → R.Holds h s)
    (tracked : reg ∈ R.regs) (noClose : (R.live ++ R.anchors).all (fun p => !p.has 0x400232) = true)
    (anchor : ∀ {h s w i u es}, Invariant installed h s w → SourceFacts h s → Control.selected s →
      R.Anchored h ⟨s,.run i,u,es⟩ → Engine.step P s (.run i) = .next u es →
      u.regValue reg = 2 ∧ SlotModel (pid1FdLedger h))
    {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) (sel : Control.selected s)
    (pos : ∃ p ∈ R.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue reg = 2 ∧ SlotModel (pid1FdLedger h) := by
  obtain ⟨base,e,_,tail,i,cut,prior,dec,on,anch,regs,_,stay,_⟩ := holds inv src _ (here_capture sel) pos
  have run := step_at inv cut
  rw [dec] at run
  obtain ⟨value,slot⟩ := anchor prior (src_at src cut) on (by simpa [← dec] using anch) run
  have kept : s.regValue reg = e.after.regValue reg := regs reg tracked
  have opened : SlotModel (pid1FdLedger (base ++ [e])) := by
    rw [pid1FdLedger_snoc_other (e := e) (by simp [fdReply,dec])]
    exact slot
  have split : h = (base ++ [e]) ++ tail := by simpa using cut
  exact ⟨kept.trans value, split ▸ model_without_close_of_agreement agree (split ▸ inv) (split ▸ src) opened
    (fun x member => closeFree_of_row_suffix inv src cut stay noClose x member 2)⟩

private theorem weights_r12 (agree : SourceAgreement) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc)) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4031e0) :
    s.regValue .r12 = 2 ∧ SlotModel (pid1FdLedger h) := by
  apply keep_fd_and_slot (R := weightsR12) agree (fun inv src =>
    Row.holds_of_regs _ r12_closed (by simp [weightsR12]) rfl (by simp [weightsR12])
      inv (Sub.Kept.parts_of_src src) (Sub.Kept.past_of_src src)) (by decide) (by decide +kernel) _ inv src on
    ⟨⟨0x4031d2,0x40320c,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  intro g t v i u es prior sf active anch step
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : t.RIP = 0x4031cb := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have slot := slot_model_at_weights_of_agreement agree bss spill rep prior sf active ip
    have word := (model_at_word_of_agreement agree bss prior sf active (fun p => by cases p <;> rw [ip] <;> decide)
      (by rw [ip]; decide +kernel) slot).2
    have rb := Session.Src.rbx_at _ (Nat.le_refl _) prior sf _ (here_capture active)
      ⟨⟨0x403111,0x4032bb,[]⟩,by decide +kernel,by change _ ≤ t.RIP.toNat; rw [ip]; decide,
        by change t.RIP.toNat ≤ _; rw [ip]; decide,List.nil_prefix⟩
    change t.regValue .rbx = 0x44e040 at rb
    have read := Receive.weights_writer_fd_load prior.endpoint.refined.machine active ip step
    rw [rb] at read
    change u.regValue .r12 = (memLoad t.external 0x5510dc 32).signExtend 64 at read
    exact ⟨by rw [read,word]; decide,slot⟩
  · cases bad

private theorem weights_rdi (agree : SourceAgreement) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc)) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pos : ∃ p ∈ weightsRdi.live, onSpan h (ThreadContext.capture s) p) :
    s.regValue .rdi = 2 ∧ SlotModel (pid1FdLedger h) := by
  apply keep_fd_and_slot (R := weightsRdi) agree (fun inv src =>
    Row.holds_of_regs _ rdi_closed (by simp [weightsRdi]) rfl (by simp [weightsRdi])
      inv (Sub.Kept.parts_of_src src) (Sub.Kept.past_of_src src)) (by decide) (by decide +kernel) _ inv src on
    pos
  intro g t v i u es prior sf active anch step
  rcases anch with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have ip : t.RIP = 0x4031e0 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    obtain ⟨value,slot⟩ := weights_r12 agree bss spill rep prior sf active ip
    have moved : u.regValue .rdi = t.regValue .r12 := (F4011a0P08.row4031e0.step prior.endpoint.refined.machine active ip step).1.writes
    exact ⟨moved.trans value,slot⟩
  · cases bad

/-- At the WEIGHTS write CALL the argument names the model slot, including on a retry. -/
theorem weights_caller_ledger (agree : SourceAgreement) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc)) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x4031e9) : s.regValue .rdi = 2 ∧ SlotModel (pid1FdLedger h) :=
  weights_rdi agree bss spill rep inv src on
    ⟨⟨0x4031e3,0x4031e9,[]⟩, by decide, by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide, List.nil_prefix⟩

/-- Descriptor occupancy at a WEIGHTS write, including retries of the same call. -/
theorem weights_write_ledger (frame : Pid1FdsFrame) (bss : BssFdStepSrc) (spill : SlotCalls.OutputSpill)
    (rep : ∀ pc ∈ libraryRepeatStores, NoStateTwo (BitVec.ofNat 64 pc)) {h s w}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x40016e) (chain : [0x4031e9] <+: callSites h) :
    (pid1FdLedger h ((s.regValue .rdi).setWidth 32).toNat).isSome = true := by
  obtain ⟨value,f,atSlot,_⟩ := weights_rdi (agreesAt frame) bss spill rep inv src on
    ⟨⟨0x400160,0x40016e,[0x4031e9]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
        by change s.RIP.toNat ≤ _; rw [pc]; decide,chain⟩
  rw [value]
  change (pid1FdLedger h 2).isSome = true
  rw [atSlot]
  rfl

end ProvableZdr.Gate.Proof.Sub.Pid1Table
