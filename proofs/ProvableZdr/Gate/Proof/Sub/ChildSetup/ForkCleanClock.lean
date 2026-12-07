import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkMonitor
import ProvableZdr.Gate.Proof.Sub.MTruncate.Terminal
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PipeReturn

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser CallSetup Pid1Prov Pid1FdSources Launch Contracts.Attempt

/-- After the preparation clock wrapper returns, the active row has a sample
or the monitor has entered cleanup. This includes an unsuccessful clock syscall. -/
theorem cleanClockReturn {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4036e0) :
    isTerminalPhase (monAt installed h).session.phase = true ∨
    ∃ i q, (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧ q.t.isSome = true := by
  have episode := (clockEpisode_at_continuation inv src.past ⟨_,Control.activeContext on.1 on.2,pc⟩).2
  obtain ⟨g,push,body,ret,tail,cut,ip,sel,_,nc,ns,alone,entry,span,issue,⟨j,dec⟩,atRet,_,passive,_⟩ :=
    clockInvocation_at_continuation inv episode
  have retCut : h = (g ++ push :: body) ++ ret :: tail := by simp [cut]
  obtain ⟨_,oldRet⟩ := inv_at inv retCut
  obtain ⟨_,path⟩ := last_segment (e := push) oldRet.reached
  have supply (x : Edge) (member : x ∈ body) : ∃ pre v, Invariant installed pre x.before v ∧ SourceFacts pre x.before := by
    obtain ⟨l,r,eq⟩ := List.append_of_mem member
    have atX : h = (g ++ push :: l) ++ x :: (r ++ ret :: tail) := by simp [cut,eq]
    obtain ⟨v,old⟩ := inv_at inv atX
    exact ⟨_,v,old,src_at src atX⟩
  obtain ⟨_,b,reply,endBody,v,part,quietBefore,seen,_,_,retPC,_,quietAfter⟩ :=
    clockFrameWithCaller_before_matchedRet path span supply alone entry issue
  have ext := ((privconst% ProvableZdr.Gate.Proof.Pid1Prov.ForkClockSuccess ProvableZdr.Gate.Proof.Pid1Prov.retValue)
    oldRet atRet retPC (dec ▸ step_at inv retCut)).2.2
  let pre := g ++ push :: b
  let rest := endBody ++ ret :: tail
  have split : h = pre ++ reply :: rest := by simp [cut,part,pre,rest]
  obtain ⟨_,before⟩ := inv_at inv split
  have pushCut : h = g ++ push :: (body ++ ret :: tail) := cut
  obtain ⟨_,caller⟩ := inv_at inv pushCut
  obtain ⟨keys,i,ph,ready⟩ := (prepClockEntry_of_source caller (src_at src pushCut) sel ip).starting
  have preQuiet (e : Edge) (mem : e ∈ push :: b) : e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests :=
    (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨nc,ns⟩) (quietBefore e)
  obtain ⟨session,arr,_⟩ := quietMonitor before.endpoint.monitor preQuiet
  have start : (monAt installed pre).session.phase = .starting keys i := session ▸ ph
  obtain ⟨_,active,q,row,_⟩ := monAt_starting_invariants before.endpoint.monitor start
  obtain ⟨saved,a,decision,_,arg,_,empty,clock,silent⟩ := seen
  have shape : reply = ⟨reply.before,.reply a,reply.after,[]⟩ := by cases reply; simp_all
  have observed : (Edge.mk reply.before (.reply a) reply.after []).call = some ⟨pid1,228,Engine.syscallArguments saved.entry.context,some v.toInt⟩ :=
    shape ▸ clock
  have outcome := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.clock_observe_eq)
    before observed arg silent start active row (ready q (arr ▸ row))
  rw [←shape] at outcome
  have post : h = (pre ++ [reply]) ++ rest := by simpa using split
  have postQuiet (e : Edge) (hit : e ∈ rest) : e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    rcases List.mem_append.mp hit with earlier | last
    · exact quietAfter _ earlier
    · rcases List.mem_cons.mp last with rfl | other
      · exact ⟨by change (Edge.mk e.before e.decision e.after e.events).call = none; rw [dec]; rfl,congrArg (fun k : KernelData => k.drivers.nsmRequests) ext⟩
      · exact passive _ other
  obtain ⟨sess,attempts,act⟩ := quietMonitor (post ▸ inv.endpoint.monitor) postQuiet
  rw [←post] at sess attempts act
  obtain ⟨_,active',_,_,_,⟨_,failed,_⟩ | ⟨t,_,⟨_,failed,_⟩ | ⟨_,_,recUpdate⟩⟩⟩ := outcome
  · left
    rw [sess,failed]
    exact Sub.MTruncate.isTerminalPhase_step_fatal _
  · left
    rw [sess,failed]
    have advance : (privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.advance) (monAt installed pre).session .clockError =
        (privconst% ProvableZdr.Spec.Gate.Session ProvableZdr.Spec.Gate.pause) (monAt installed pre).session := by
      rw [advance_def]; simp [start]
    rw [step_eq_advance _ _ (by rw [advance]; simp [pause_def,reading_def]),advance]
    simp [pause_def,isTerminalPhase]
  · right
    refine ⟨i,{q with t := some t, parentFailed := q.setupFailed},act.trans active',?_,rfl⟩
    rw [attempts,recUpdate,Array.getElem?_modify]
    simp [row]

end ProvableZdr.Gate.Proof.Sub.ChildSetup
