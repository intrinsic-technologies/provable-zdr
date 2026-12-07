import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkOutputPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup Pid1FdSources

/-- The active attempt enters its first pipe allocation with a clear preparation flag. -/
def CleanBeforeFirst : Prop :=
  ∀ {h s w keys i q}, Invariant installed h s w → SourceFacts h s →
    Launch.PendingPipe2 Launch.Pipe2Which.first.fildes Launch.Pipe2Which.first.retPC s →
    (monAt installed h).session.phase = .starting keys i → (monAt installed h).attempts[i]? = some q →
    q.pipes.size = 0 → q.setupFailed = false

/-- The input close follows the full write and three successful allocations of the
same attempt. Only the flag before the first allocation contributes to its value here. -/
theorem cleanAtClose_of_first (clean : CleanBeforeFirst) {h s w f input fd keys i q}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (pending : Launch.PendingPipeClose input fd s) (phase : (monAt installed h).session.phase = .starting keys i)
    (rec : (monAt installed h).attempts[i]? = some q) (full : q.pipes.size = 3)
    (first : q.pipes[0]? = some input) : q.setupFailed = false := by
  obtain ⟨g,e,_,_,fr,_,_,_,cut,top,ret,_,write,ph,row,_,_⟩ := pendingClose_writePipes inv src head cont pending
    (Launch.monAt_starting_invariants inv.endpoint.monitor phase).2.1 rec first
  obtain ⟨_,atWrite⟩ := inv_at inv cut
  have srcW := src_at src cut
  obtain ⟨_,_,_,_,_,third,_,_,dec3,pend3,zero3,keep3⟩ := thirdPipe_at_write atWrite srcW top ret write
  obtain ⟨q2,ph2,row2,push3,flag3,_⟩ := allocation_at_cut .third atWrite srcW third dec3 pend3 zero3 keep3 ph row
  obtain ⟨_,atThird⟩ := inv_at atWrite third
  have src3 := src_at srcW third
  obtain ⟨_,_,_,_,_,second,_,_,dec2,pend2,zero2,keep2⟩ := previousPipe_at_pending true atThird src3 pend3
  obtain ⟨q1,ph1,row1,push2,flag2,_⟩ := allocation_at_cut .second atThird src3 second dec2 pend2 zero2 keep2 ph2 row2
  obtain ⟨_,atSecond⟩ := inv_at atThird second
  have src2 := src_at src3 second
  obtain ⟨_,_,_,_,_,birth,_,_,dec1,pend1,zero1,keep1⟩ := previousPipe_at_pending false atSecond src2 pend2
  obtain ⟨q0,ph0,row0,push1,flag1,_⟩ := allocation_at_cut .first atSecond src2 birth dec1 pend1 zero1 keep1 ph1 row1
  obtain ⟨_,atFirst⟩ := inv_at atSecond birth
  rw [push3,Array.size_push,push2,Array.size_push,push1,Array.size_push] at full
  exact flag3.trans (flag2.trans (flag1.trans (clean atFirst (src_at src2 birth) pend1 ph0 row0 (by omega))))

end ProvableZdr.Gate.Proof.Sub.ChildSetup
