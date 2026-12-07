import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentFrameRegs
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdCalls
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdIssue
import ProvableZdr.Gate.Proof.Sub.KfSigkill.ConfigFdServing
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept KfSigkill.ConfigFd

/-- The first header immediately after ACTIVE supplies the actual session fd at
activation and both sides of that instruction, using the archived source facts. -/
theorem activation_fd {h s w pre e tail i} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (cut : h = pre ++ e :: tail) (dec : e.decision = .run i)
    (on : Control.selected e.before) (pc : e.before.RIP = 0x400b56) :
    ∃ ch : SessionFd, ch.live installed e.before ∧ ch.live installed e.after ∧
      ((e.before.regValue .r15).setWidth 32).toNat = ch.fd ∧ Extra.SessionConnected (pre ++ [e]) := by
  obtain ⟨v,prior⟩ := Sub.Pid1FdSources.inv_at inv cut
  obtain ⟨_,_,afterSrc⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv src cut
  have eff := (F400980P0.row400b56.step prior.endpoint.refined.machine on pc (PhaseSrc.anchor_step inv cut dec)).1
  have tables := CryptoBridge.kernelTables_of_effect eff
  have active := Receive.selected_of_tables on tables
  have header : e.after.RIP = 0x400b5d := eff.rip
  obtain ⟨ch,live,_,fd,_,_,_,connected⟩ := afterSrc.extra.session _ (Control.activeContext active.1 active.2)
    (by change e.after.RIP.toNat ∈ Extra.headerPcs; rw [header]; decide)
  have reg : e.after.regValue .r15 = e.before.regValue .r15 := eff.agrees.agree (.reg 15) (of_decide_eq_true rfl) rfl
  change ((e.after.regValue .r15).setWidth 32).toNat = _ at fd
  rw [reg] at fd
  refine ⟨ch,?_,live,fd,connected⟩
  change ch.live installed {e.before with external := e.after.external} at live
  rw [show e.after.external = _ from tables] at live
  exact live

/-- At any live main-loop span, the CONFIG load is the descriptor established at
that same history's activation. This also identifies the exact suffix over which
the descriptor's lifetime and its observed channel must be carried. -/
theorem activation_origin (r : Row) (anchors : r.anchors = [.at 0x400b56]) (returns : r.returns = [])
    (region : (0x44e010,0x44e018) ∈ r.bytes) {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (holds : r.Holds h s) (sel : Control.selected s) (on : ∃ p ∈ r.live, onSpan h (ThreadContext.capture s) p) :
    ∃ pre e tail, ∃ ch : SessionFd, h = pre ++ e :: tail ∧ (∃ i, e.decision = .run i) ∧
      Control.selected e.before ∧ e.before.RIP = 0x400b56 ∧ ch.live installed e.before ∧
      ch.live installed e.after ∧ ((e.before.regValue .r15).setWidth 32).toNat = ch.fd ∧
      ((memLoad s.external 0x44e010 64).setWidth 32).toNat = ch.fd ∧
      Extra.SessionConnected (pre ++ [e]) ∧
      ∀ visited x rest, tail = visited ++ x :: rest → ∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
        ∃ p ∈ r.live ++ r.anchors, onSpan (pre ++ e :: visited) ctx p := by
  obtain ⟨pre,e,_,tail,i,cut,prior,dec,active,anchor,_,bytes,stays,_⟩ := holds _ (here_capture sel) on
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,mem,_⟩
  · rw [anchors] at mem
    obtain rfl := List.mem_singleton.mp mem
    have pc : e.before.RIP = 0x400b56 := BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    have old := src_prefix src cut
    have raw := activated_word prior (parts_of_src old) (past_of_src old) active pc (PhaseSrc.anchor_step inv cut dec)
    have word : WordAt s 0x44e010 (e.before.regValue .r15).toNat := by
      refine ⟨raw.1,raw.2.1,fun j small => ?_⟩
      exact (bytes _ ⟨(0x44e010,0x44e018),region,by dsimp; omega⟩).trans (raw.2.2 j small)
    obtain ⟨ch,before,after,fd,connected⟩ := activation_fd inv src cut dec active pc
    refine ⟨pre,e,tail,ch,cut,⟨i,dec⟩,active,pc,before,after,fd,?_,connected,stays⟩
    rw [WordAt.memLoad_eq (addr := 0x44e010) (val := e.before.regValue .r15) sel word]; exact fd
  · simp [returns] at mem

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
