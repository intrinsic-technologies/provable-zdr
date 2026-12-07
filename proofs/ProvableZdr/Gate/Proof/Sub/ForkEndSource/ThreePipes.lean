import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkEnds
import ProvableZdr.Gate.Proof.Sub.ForkEndSource.Allocation
import ProvableZdr.Gate.Proof.Sub.ForkEndSource.PreviousAllocation

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Pid1Prov Pid1FdSources Pid1OpenSites

private theorem pair_lt {s t a r w} (pair : ForkPairReply s t a r w) : r < w := by
  obtain ⟨_,_,_,_,inst⟩ := pair.tables
  exact inst.choice.ordered

/-- Identify the six slots of this run of three successful allocations, then match
the exact descriptions to the three successive entries of the same attempt. -/
theorem ends_after_third {h s w pre e tail a} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (cut : h = pre ++ e :: tail) (reply : e.decision = .reply a)
    (pending : Launch.PendingPipe2 Launch.Pipe2Which.third.fildes Launch.Pipe2Which.third.retPC e.before)
    (ok : e.after.regValue .rax = 0) {keys j q input output status}
    (phase : (monAt installed (pre ++ [e])).session.phase = .starting keys j)
    (record : (monAt installed (pre ++ [e])).attempts[j]? = some q) (size : q.pipes.size = 3)
    (pi : q.pipes[0]? = some input) (po : q.pipes[1]? = some output) (ps : q.pipes[2]? = some status) :
    ForkEnds e.after input output status := by
  obtain ⟨_,inv3⟩ := inv_at inv cut
  have src3 := src_at src cut
  obtain ⟨h2,e2,tail2,a2,cut2,d2,p2,ok2,keep2,ledger2⟩ := previousAllocation true inv3 src3 pending
  obtain ⟨_,inv2⟩ := inv_at inv3 cut2
  have src2 := src_at src3 cut2
  obtain ⟨h1,e1,tail1,a1,cut1,d1,p1,ok1,keep1,ledger1⟩ := previousAllocation false inv2 src2 p2
  obtain ⟨_,post2,facts2⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv3 src3 cut2
  obtain ⟨_,post1,facts1⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn
    ProvableZdr.Gate.Proof.Sub.Pid1FdSources.source_after) inv2 src2 cut1
  obtain ⟨push3,rs,ws,three⟩ := allocation_at_success .third inv src cut reply pending ok
  obtain ⟨push2,ro,wo,two⟩ := allocation_at_success .second inv3 src3 cut2 d2 p2 ok2
  obtain ⟨push1,ri,wi,one⟩ := allocation_at_success .first inv2 src2 cut1 d1 p1 ok1
  have io := pair_ordered post1 facts1 inv2 src2 one two ledger1
  have os := pair_ordered post2 facts2 inv3 src3 two three ledger2
  have sorted := And.intro (pair_lt one) (And.intro (pair_lt two) (pair_lt three))
  have lo := one.range.1
  have hi := three.range.2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ : ri = 2 ∧ wi = 3 ∧ ro = 4 ∧ wo = 5 ∧ rs = 6 ∧ ws = 7 := by omega
  obtain ⟨q2,ph2,rec2,ids3⟩ := push3 phase record
  obtain ⟨q1,ph1,rec1,ids2⟩ := push2 (keep2.session ▸ ph2) (keep2.attempts ▸ rec2)
  obtain ⟨q0,_,_,ids1⟩ := push1 (keep1.session ▸ ph1) (keep1.attempts ▸ rec1)
  rw [ids3,ids2,ids1] at size pi po ps
  simp only [Array.size_push] at size
  have empty : q0.pipes = #[] := Array.eq_empty_of_size_eq_zero (by omega)
  rw [empty] at pi po ps
  change some e1.before.external.freshPipe = some input at pi
  change some e2.before.external.freshPipe = some output at po
  change some e.before.external.freshPipe = some status at ps
  cases Option.some.inj pi
  cases Option.some.inj po
  cases Option.some.inj ps
  have stdin2 := keep1.files (by simpa using one.files 2) (id := e1.before.external.freshPipe) rfl
  have stdin3 := keep2.files (by simpa [stdin2] using two.files 2) (id := e1.before.external.freshPipe) rfl
  have rd := keep2.files (by simpa using two.files 4) (id := e2.before.external.freshPipe) rfl
  have wr := keep2.files (by simpa using two.files 5) (id := e2.before.external.freshPipe) rfl
  have live : e.before.external.pipe? e2.before.external.freshPipe = some {} := by
    simpa only [KernelData.pipe?,keep2.pipes] using two.pipe
  refine ⟨?_,?_,?_,?_,(privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    ProvableZdr.Gate.Proof.Launch.freshPipe_ne) live⟩
  · simpa [stdin3] using three.files 2
  · simpa [rd] using three.files 4
  · simpa [wr] using three.files 5
  · simpa using three.files 7

end ProvableZdr.Gate.Proof.Sub.ChildSetup
