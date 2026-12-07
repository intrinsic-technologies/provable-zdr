import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ForkSlotLive

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser Sub.ChildReadEnds

/-- While the forked task exists, PID 1 can only close, kill, sleep or wait. -/
private def ParentPendingCallsSrc : Prop :=
  ∀ {h s w tid t}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    s.external.task? tid = some t → ∀ call : KernelData.PendingSyscall s.external pid1,
      (Engine.syscallNumber call.entry.context).toNat ∈ [3,62,230,61]

theorem parentPendingCalls : ParentPendingCallsSrc := by
  intro h s w tid t inv src other live call
  have tracked : outstandingChild h = some tid :=
    ((inv.endpoint.refined.lifetime.domain.task tid
      (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some live))).resolve_left other).symm
  obtain ⟨found, ph, _⟩ := Contracts.Attempt.ref_task call
  obtain ⟨pc, ret, regs, _⟩ := src.machine.pid1Ctx.pending found ph
  obtain ⟨span, listed, lo, hi, _⟩ :=
    ForkSlot.region inv src tracked live _ (.inr ⟨call.task,call.entry,found,.inl ph,rfl⟩)
  have ip : (Pid1Prov.savedIssueContext call.entry).RIP = pc := by
    change call.entry.returnPoint.rip - 2 = _
    rw [ret]
    exact BitVec.add_sub_cancel pc 2
  rw [ip] at lo hi
  have numbers : ∀ p ∈ forkWaitSpans, ∀ r ∈ Coverage.syscallRows,
      p.lo ≤ r.1 → r.1 ≤ p.hi → r.2 ∈ [3,62,230,61] := by decide
  exact numbers span listed _ regs.row lo hi

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
