import ProvableZdr.Gate.Proof.Pid1Prov.IncomingFlow
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderIndexStores
import ProvableZdr.Gate.Proof.Pid1Prov.NullFieldSource
import ProvableZdr.Gate.Proof.Pid1Prov.FormatPointer
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderSessionReturn
import ProvableZdr.Gate.Proof.Pid1Prov.EncoderReturnSource
import ProvableZdr.Gate.Proof.Sub.Kept.SessionSrc
import ProvableZdr.Gate.Proof.Pid1Prov.PhasePointerBounds
import ProvableZdr.Gate.Proof.Pid1Prov.MainPointerBounds
import ProvableZdr.Gate.Proof.Pid1Prov.BootPointerBounds
import ProvableZdr.Gate.Proof.Pid1Prov.ExitPointerBounds
import ProvableZdr.Gate.Proof.Pid1Prov.TakePointerBounds
import ProvableZdr.Gate.Proof.Pid1Prov.HeadPointerBounds
import ProvableZdr.Gate.Proof.Pid1Prov.IncomingRep
import ProvableZdr.Gate.Proof.Pid1Prov.DecoderTransfers
import ProvableZdr.Gate.Proof.Pid1Prov.PhaseIndexPointer
import ProvableZdr.Gate.Census.Rows.F4011a0P15

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov CallSetup Census Sub.Kept
open Sub.Kept.PhaseSrc (anchor_step pc_of_at)

private theorem sessionRangesChecked : ∀ span ∈ sessionRbxRanges,
    (⟨span.1, span.2, []⟩ : Span) ∈ Session.rbxRow.live := by decide +kernel

theorem sessionRbxStep_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : SessionRbxStep s := by
  intro good on ord i u es step
  obtain ⟨span, listed, inside⟩ := List.any_eq_true.mp good
  obtain ⟨lo,hi⟩ := of_decide_eq_true inside
  let p : Span := ⟨span.1, span.2, []⟩
  have member : p ∈ Session.rbxRow.live := sessionRangesChecked _ listed
  have pos : onSpan h (ThreadContext.capture s) p := ⟨lo, hi, List.nil_prefix⟩
  have base := Session.Src.rbx_at _ (Nat.le_refl _) inv src (ThreadContext.capture s)
    (.inl (Control.activeContext on.1 on.2)) ⟨p, member, pos⟩
  have checked := liveOK_parts (Row.closed_live Session.rbx_closed member)
  have scope := spanOK_iff.mp checked.1
  have reached := Census.gate_reached_of_gateInstruction (inv.endpoint.refined.machine.gateAt on
    (Nat.le_trans scope.1 lo) (Nat.lt_of_le_of_lt hi scope.2))
  obtain ⟨kind, measured, _⟩ := Census.All.stepSpec_of_reached reached
  have row : (s.RIP.toNat, flowOf s.RIP.toNat kind) ∈ successors := row_mem measured
  have keeps := ((checked.2.2.1 _ row).2 (has_of_on pos))
  have regs : regsOK Session.rbxRow s.RIP.toNat = true := by
    cases flow : flowOf s.RIP.toNat kind with
    | syscall next =>
      rw [flow] at row
      exact (ord (sys_site row)).elim
    | invalid => simp [flow, srcOK] at keeps
    | next | call | ret => simpa [flow, srcOK] using keeps
  exact (own_regs regs inv on rfl step .rbx (by simp [Session.rbxRow])).trans base

private def dropPrelude : Span := Span.at 0x404c69
private def dropBody : Span := ⟨0x4065d0, 0x4066c2, []⟩

private def dropPointer : Row where
  anchors := [Span.at 0x404c61]
  live := [dropPrelude, dropBody]
  regs := [.rdi]

set_option maxRecDepth 65536 in
private theorem dropClosed : dropPointer.closed = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem dropRdiStep_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : DropRdiStep s := by
  intro source on i u es step
  have pos : onSpan h (ThreadContext.capture s) dropBody := ⟨source.1, source.2, List.nil_prefix⟩
  have mem : dropBody ∈ dropPointer.live := by simp [dropPointer]
  have holds := Row.holds_regs_src dropPointer dropClosed
    (by simp [dropPointer]) rfl (by simp [dropPointer]) inv src
  obtain ⟨pre,e,v,tail,j,cut,old,choice,sel,anchor,regs,_⟩ :=
    holds _ (.inl (Control.activeContext on.1 on.2)) ⟨dropBody,mem,pos⟩
  have sourceBase : s.regValue .rdi = 0x447ac8 := by
    rw [show s.regValue .rdi = (ThreadContext.capture s).get .rdi from rfl,
      regs .rdi (by simp [dropPointer])]
    rcases anchor with ⟨_, p, member, atLea⟩ | ⟨_, member, _⟩
    · obtain rfl := List.mem_singleton.mp member
      have pc := pc_of_at (a := 0x404c61) rfl rfl atLea.1 atLea.2.1
      have sp := phaseRsp_eq old.endpoint.refined.machine sel pc (by decide)
      have set := (F4011a0P15.row404c61.step old.endpoint.refined.machine sel pc
        (anchor_step inv cut choice)).1.writes
      change e.after.regValue .rdi = e.before.regValue .rsp + 0xf8 at set
      rw [sp] at set
      exact set
    · simp [dropPointer] at member
  have good : ∀ row ∈ successors, dropBody.has row.1 = true →
      regsOK dropPointer row.1 = true := by decide +kernel
  have scope : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by
    unfold dropPointerSource at source
    omega
  have reached := gate_reached_of_gateInstruction (inv.endpoint.refined.machine.gateAt on scope.1 scope.2)
  obtain ⟨_, measured, _⟩ := Census.All.stepSpec_of_reached reached
  exact (own_regs (good _ (row_mem measured) (has_of_on pos))
    inv on rfl step .rdi (by simp [dropPointer])).trans sourceBase

private theorem knownPointerTransfer_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : PointerTransferFor gateTable knownPointerPair h s := by
  intro i u es on ord reached selected step
  simp only [knownPointerPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] at selected
  rcases selected with ⟨fromSession, toSession⟩ | ⟨fromDrop, toDrop⟩ | loop | body | wipe | exit | pipe | clear | boot | take | decoder | pad | head | entry | self | format | sessionRet | literal | indexStore | nullStore
  · exact fixedSessionPointerStep on ord reached fromSession toSession (sessionRbxStep_of_source inv src) step
  · exact dropPointerStep on reached fromDrop toDrop (dropRdiStep_of_source inv src) step
  · exact phaseLoopPointerStep inv src on ord step reached (sessionRbxStep_of_source inv src) loop
  · exact bodyScrubPointerStep inv src on step reached body
  · exact sessionWipePointerStep inv src on step reached wipe
  · simp only [exitWipePointerPair, Bool.and_eq_true, List.contains_iff_mem] at exit
    exact exitWipePointerStep inv src on step reached exit.1 exit.2
  · exact pipePointerStep inv src on step reached (List.contains_iff_mem.mp pipe)
  · exact cleanupPipePointerStep inv src on step reached (beq_iff_eq.mp clear.1) (beq_iff_eq.mp clear.2)
  · exact bootRepPointerStep inv src on step reached boot
  · simp only [takePointerPair, Bool.and_eq_true, List.contains_iff_mem] at take
    exact takePointerStep inv src on step reached take.1 take.2
  · exact Decoder.phasePointerStep inv src on step reached decoder
  · simp only [padPointerPair, Bool.and_eq_true, List.contains_iff_mem] at pad
    exact padPointerStep inv src on step reached pad.1 pad.2
  · exact headPointerStep inv src on step reached (List.contains_iff_mem.mp head)
  · exact sharedRepEntry_of_source inv src on (List.contains_iff_mem.mp entry) step
  · have same : u.RIP = s.RIP := BitVec.toNat_inj.mp (beq_iff_eq.mp self.2).symm
    have row := src.extra.pid1Frames.2.2.2.2.1 on
      (Sub.Pid1Stack.row_of_reached (show ReleasePC.reached s.RIP.toNat = true from same ▸ reached))
    exact repSelfTransfer_of_source inv src on (List.contains_iff_mem.mp self.1) same row step
  · exact formatPointerStep inv src on step reached (List.contains_iff_mem.mp format)
  · exact encoderSessionReturn inv src on (beq_iff_eq.mp sessionRet.1) (beq_iff_eq.mp sessionRet.2) step reached
  · exact encoderHeadPointerStep inv src on step reached (List.contains_iff_mem.mp literal)
  · exact encoderIndexStoreStep inv src on step reached (List.contains_iff_mem.mp indexStore)
  · exact nullFieldPointerStep nullCallReturns_of_source inv src on
      (beq_iff_eq.mp nullStore.1) (beq_iff_eq.mp nullStore.2) step reached

theorem pointerTransfer_of_source {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : PointerTransferFor gateTable pointerTransferPair h s := by
  intro i u es on ord reached selected step
  have excluded := outsideCases_excluded inv src on ord step
  exact knownPointerTransfer_of_source inv src on ord reached
    (by simpa only [pointerTransferPair,excluded,Bool.or_false] using selected) step

end ProvableZdr.Gate.Proof.Pid1Prov
