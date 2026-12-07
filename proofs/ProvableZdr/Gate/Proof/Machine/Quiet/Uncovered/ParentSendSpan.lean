import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentSessionRow

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs X86Proofs
open CallSetup Census Census.Prov Sub.Kept KfSigkill.ConfigFd

theorem send_on_sessionRow {h : List Edge} {s : KernelState} (member : s.RIP.toNat ∈ ReleasePC.frameWrites ++
    [0x400d7a,0x400e53,0x400f6a,0x401068,0x401157,0x400d88,0x400e5f,0x400f76,0x401074,0x401163]) :
    ∃ p ∈ sessionRow.live, onSpan h (ThreadContext.capture s) p := by
  have checked : ∀ n ∈ ReleasePC.frameWrites ++ [0x400d7a,0x400e53,0x400f6a,0x401068,0x401157,
      0x400d88,0x400e5f,0x400f76,0x401074,0x401163],
      sessionRow.live.any (fun p => p.lo ≤ n && n ≤ p.hi && p.chain.isEmpty) = true := by decide +kernel
  obtain ⟨p,mem,valid⟩ := List.any_eq_true.mp (checked _ member)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at valid
  exact ⟨p,mem,valid.1.1,valid.1.2,valid.2 ▸ List.nil_prefix⟩


/-- A reply can only see socket allocation or connect at two boot PCs, both
outside the serving path, including the terminal FAIL header. -/
def OnSendRow (h : List Edge) (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ReleasePC.reached ctx.RIP.toNat = true →
    ∃ p ∈ sessionRow.live ++ sessionRow.anchors, onSpan h ctx p

theorem session_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (on : ∃ p ∈ sessionRow.live, onSpan h (ThreadContext.capture s) p) :
    ∃ pre e tail, ∃ ch : SessionFd, h = pre ++ e :: tail ∧ (∃ i, e.decision = .run i) ∧
      Control.selected e.before ∧ e.before.RIP = 0x400b56 ∧ ch.live installed e.before ∧
      ch.live installed e.after ∧ ((e.before.regValue .r15).setWidth 32).toNat = ch.fd ∧
      ((memLoad s.external 0x44e010 64).setWidth 32).toNat = ch.fd ∧
      Extra.SessionConnected (pre ++ [e]) ∧
      ∀ visited x rest, tail = visited ++ x :: rest → OnSendRow (pre ++ e :: visited) x.before := by
  have calls : ∀ p ∈ sessionRow.live, CallMissesP sessionRow p := by
    intro p mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact (PhaseSrc.calls_quiet (by decide +kernel) (by decide +kernel)).toP
    · have c := calls_of_saved (saved_of_issue (issueBounds Sub.MTruncate.priorTransfers_of_machines))
        Sub.MTruncate.priorTransfers_of_machines p old
      exact ⟨c.pending,c.blocked,c.crypto⟩
  exact activation_origin sessionRow rfl rfl (by decide) inv src
    (Row.holds_of_partsP sessionRow sessionRow_closed (by simp [sessionRow,row,activeRow]) calls
      (by simp [sessionRow,row,activeRow]) inv (parts_of_src src) (past_of_src src)) sel on

end ProvableZdr.Gate.Proof.QuietRest.ParentWire
