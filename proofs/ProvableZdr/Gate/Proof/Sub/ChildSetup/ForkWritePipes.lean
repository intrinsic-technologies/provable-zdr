import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWritePendingClose

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup

/-- The same attempt record was present at the successful input write. Every
other pipe still has the contents it had before that write. -/
theorem pendingClose_writePipes {h s w f input fd i q}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (head : (callStack h).head? = some f) (cont : f.continuation = 0x40340e)
    (pending : Launch.PendingPipeClose input fd s)
    (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (first : q.pipes[0]? = some input) :
    ∃ pre e tail a g n count keys, h = pre ++ e :: tail ∧
      (callStack pre).head? = some g ∧ g.continuation = 0x40337e ∧
      e.decision = .reply a ∧ Launch.PendingPipeWrite input n count e.before ∧
      (monAt installed pre).session.phase = .starting keys i ∧ (monAt installed pre).attempts[i]? = some q ∧
      e.after.regValue .rax = count ∧
      ∀ id, id ≠ input → Llama2c.pipeBytes s id = Llama2c.pipeBytes e.before id := by
  obtain ⟨pre,e,tail,a,g,id,n,count,keys,j,old,cut,top,pc,d_,write,phase,rec,slot,full,now,afterQ,kept⟩ :=
    inputWrite_at_pendingClose inv src head cont pending
  cases Option.some.inj (active.symm.trans (Launch.monAt_starting_invariants inv.endpoint.monitor now).2.1)
  cases Option.some.inj (row.symm.trans afterQ)
  cases Option.some.inj (first.symm.trans slot)
  obtain ⟨v,archive⟩ := inv.prefix pre.length e (by simp [cut])
  have prior : Invariant installed pre e.before v := by simpa [cut] using archive
  have ran := (last_segment (e := e) (cut ▸ inv.reached)).1
  refine ⟨pre,e,tail,a,g,n,count,keys,cut,top,pc,d_,write,phase,rec,full,?_⟩
  intro other apart
  have same := Pid1OpenSites.Marker.write_reply_others prior (src.past cut).1.1 write (d_ ▸ ran) other apart
  unfold Llama2c.pipeBytes KernelData.pipe?
  rw [kept.pipes,same]

end ProvableZdr.Gate.Proof.Sub.ChildSetup
