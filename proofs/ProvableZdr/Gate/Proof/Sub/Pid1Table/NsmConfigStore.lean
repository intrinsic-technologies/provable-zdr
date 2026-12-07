import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmHeartbeat
import ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmConfig

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmHeartbeat
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open X86Proofs CallSetup Census Census.Prov Sub.Kept Sub.Pid1FdSources
open KfSigkill KfSigkill.ConfigFd.Issue KfSigkill.SessionRbxParts Sub.Pid1OpenSites

private def beforePush : Row where
  anchors := [Span.at 0x400a9f]
  live := [⟨0x400aa2,0x400ab7,[]⟩,Span.at 0x400560,
    ⟨0x400510,0x40055b,[0x400aa7]⟩,⟨0x4001c0,0x4001dc,[0x400518,0x400aa7]⟩,
    ⟨0x4001e0,0x4001f5,[0x400542,0x400aa7]⟩]
  regs := [.r14]

private def afterPop : Row where
  anchors := [Span.at 0x4005d9,Span.at 0x4005e3]
  live := [Span.at 0x4005db,Span.at 0x4005e5,⟨0x400abc,0x400adb,[]⟩,
    ⟨0x400510,0x40055b,[0x400ac9]⟩,⟨0x4001c0,0x4001dc,[0x400518,0x400ac9]⟩,
    ⟨0x4001e0,0x4001f5,[0x400542,0x400ac9]⟩]
  regs := [.r14]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem beforeClosed : beforePush.closed = true := by kept_closed beforePush
private theorem afterClosed : afterPop.closed = true := by kept_closed afterPop

private theorem r14_before_push (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400560) : s.regValue .r14 = 0 := by
  have site : ∃ p ∈ beforePush.live, onSpan h (ThreadContext.capture s) p :=
    ⟨Span.at 0x400560,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,regs,_⟩ :=
    Row.holds_of_regs _ beforeClosed (by simp [beforePush]) rfl (by simp [beforePush]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) site
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400a9f := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have kept : s.regValue .r14 = e.after.regValue .r14 := regs .r14 (by decide)
    exact kept.trans (nsm_register_saved frame prior (src_at src cut) active ip
      (SessionRbxParts.anchor_step inv cut dec))
  · cases bad

/-- The saved word comes from the push on this invocation of the heartbeat. -/
theorem saved_at_pop (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4005d9 ∨ s.RIP = 0x4005e3) :
    memLoad s.external 0x44bf90 64 = 0 := by
  have pos : ∃ p ∈ saved.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400562,0x4005e3,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rcases pc with loc | loc <;> rw [loc] <;> decide,
      by change s.RIP.toNat ≤ _; rcases pc with loc | loc <;> rw [loc] <;> decide,List.nil_prefix⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,_,bytes,_⟩ := savedHolds inv src _ (here_capture on) pos
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp mem
    have ip : e.before.RIP = 0x400560 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have step := SessionRbxParts.anchor_step inv cut dec
    have old := src_at src cut
    have rsp := fixedRsp (Pid1FdSources.parts_of_src old) active (congrArg BitVec.toNat ip)
      (value := 0x44bf98) (by decide +kernel)
    have written := (F400560.row400560.step prior.endpoint.refined.machine active ip step).1.writes.2
    change memLoad e.after.external (e.before.regValue .rsp - 8) 64 = e.before.regValue .r14 at written
    rw [rsp] at written
    have post : memLoad e.after.external 0x44bf90 64 = 0 :=
      written.trans (r14_before_push frame prior old active ip)
    have effect := (F400560.step400560 prior active ip step).1
    have both : Control.selected e.after := ⟨effect.current.trans active.1,effect.task ▸ active.2⟩
    obtain ⟨_,after⟩ := after_inv inv cut
    apply Eq.trans _ post
    apply Receive.memLoad_of_gateByte_eq after.endpoint.refined.machine both inv.endpoint.refined.machine on
      (by decide) (by decide) (by decide)
    intro j hj
    exact bytes _ ⟨(0x44bf90,0x44bf98),by simp [saved],by dsimp; omega,by change j < 8 at hj; dsimp; omega⟩
  · cases bad

private theorem r14_at_config (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400adb) : s.regValue .r14 = 0 := by
  have site : ∃ p ∈ afterPop.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400abc,0x400adb,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,e,_,_,i,cut,prior,dec,active,anch,regs,_⟩ :=
    Row.holds_of_regs _ afterClosed (by simp [afterPop]) rfl (by simp [afterPop]) inv
      (Pid1FdSources.parts_of_src src) (fun sp => Pid1FdSources.parts_of_src (src_at src sp)) _ (here_capture on) site
  rcases anch with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · have ip : e.before.RIP = 0x4005d9 ∨ e.before.RIP = 0x4005e3 := by
      rcases List.mem_cons.mp mem with rfl | next
      · exact .inl (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
      · obtain rfl := List.mem_singleton.mp next
        exact .inr (BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo))
    have old := src_at src cut
    have word := saved_at_pop frame prior old active ip
    have run := SessionRbxParts.anchor_step inv cut dec
    have val : e.after.regValue .r14 = memLoad e.before.external (e.before.regValue .rsp) 64 := by
      rcases ip with loc | loc
      · exact (F400560.row4005d9.step prior.endpoint.refined.machine active loc run).1.writes.1
      · exact (F400560.row4005e3.step prior.endpoint.refined.machine active loc run).1.writes.1
    have sp : e.before.regValue .rsp = 0x44bf90 := by
      rcases ip with loc | loc <;>
        exact fixedRsp (Pid1FdSources.parts_of_src old) active (congrArg BitVec.toNat loc)
          (value := 0x44bf90) (by decide +kernel)
    have kept : s.regValue .r14 = e.after.regValue .r14 := regs .r14 (by decide)
    rwa [kept,val,sp]
  · cases bad

theorem nsm_config_store (frame : Pid1FdsFrame) {h s w i u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x400adb)
    (step : Engine.step P s (.run i) = .next u es) : memLoad u.external 0x44e008 64 = 0 := by
  have stored : memLoad u.external 0x44e008 64 = s.regValue .r14 :=
    (WriteCensus.gateStepExactBacking F400980P0.row400adb inv.endpoint.refined.machine on pc step).1.writes
  exact stored.trans (r14_at_config frame inv src on pc)

/-- CONFIG[0] still contains the boot NSM descriptor at the ATTEST load. -/
theorem nsm_config_at_attest (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (on : Control.selected s) (pc : s.RIP = 0x4013fd) :
    memLoad s.external 0x44e008 64 = 0 := by
  obtain ⟨g,e,_,_,_,_,prior,old,active,ip,step,word⟩ := NsmConfig.at_load inv src on pc
  exact word.trans (nsm_config_store frame prior old active ip step)

end ProvableZdr.Gate.Proof.Sub.Pid1Table.NsmHeartbeat
