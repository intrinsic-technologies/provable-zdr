import ProvableZdr.Gate.Proof.Sub.EmitCuts.KillReads
import ProvableZdr.Gate.Proof.Sub.ChildAssembly.EmitAttempts

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser Cleanup

private structure RowAt (tr : Trace) (q : Attempt) : Prop where
  reader : ∀ sink, q.pipes[1]? = some sink → ∃ r, OutputReader tr q sink r
  drain : ∀ run, childProjection tr q = some run → ∃ r, AttemptDrain tr q run r
  before : q.drained = true → ∀ run, childProjection tr q = some run →
    ∃ r, OutputReader tr q run.sink r ∧
      ∀ z, beforeChild tr q run.tid z → z.actor = some pid1 → BeforeWait z run.sink r
  processes : AttemptProcesses (attemptEdges tr q) q

private theorem closedRow {a b : Trace} {q : Attempt} {j : Nat} (src : AttemptRefinement installed a)
    (row : (monitor installed a).attempts[j]? = some q) (edges : attemptEdges b q = attemptEdges a q) :
    RowAt b q := by
  have projection : childProjection b q = childProjection a q := by simp only [childProjection,edges]
  constructor
  · intro sink p1
    obtain ⟨r,origin⟩ := src.reader _ _ row sink p1
    exact ⟨r,ParkedPid1.outputReader_of_edges edges origin⟩
  · intro run hit
    obtain ⟨r,drain⟩ := src.drain _ _ row run (projection ▸ hit)
    exact ⟨r,ParkedPid1.attemptDrain_of_edges edges drain⟩
  · intro drained run hit
    obtain ⟨r,origin,past⟩ := src.beforeWaitDrained _ _ row drained run (projection ▸ hit)
    exact ⟨r,ParkedPid1.outputReader_of_edges edges origin,by simpa only [beforeChild,edges] using past⟩
  · exact edges ▸ src.processes _ _ row

/-- A kill can create a projection before exec, or cut an existing run. In both
cases the active attempt has no reads to replay until PID 1 has reaped the child. -/
private theorem activeRow {h s w i q tid} {e : Edge} {c : Call} {n : Int} {y : Attempt}
    (inv : Invariant installed h s w) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (pending : q.waited = none)
    (child : y.child = some tid) (seen : e.call = some c) (who : c.tid = pid1) (nr : c.nr = 62)
    (arg : c.args.arg1 = BitVec.ofNat 64 tid.val) (sig : c.args.arg2 = 9) (result : c.result = some n)
    (fields : ParkedPid1.AttemptTraceFields q y)
    (children : y.child = q.child) (setup : y.setupFailed = q.setupFailed)
    (parent : y.parentFailed = q.parentFailed) (logged : y.kill = some n)
    (window : attemptEdges (history (h ++ [e])) y = attemptEdges (history h) q ++ [e]) :
    RowAt (history (h ++ [e])) y := by
  let b := history (h ++ [e])
  have src := inv.endpoint.refined.attempts
  obtain ⟨off,empty⟩ := KillReads.unread_fields row pending
  have noRead (r sink) (x) (mem : x ∈ attemptEdges b y) : sinkRead? r sink x = none := by
    rw [show attemptEdges b y = _ from window] at mem
    rcases List.mem_append.mp mem with earlier | last
    · exact KillReads.no_sink_read inv active row pending earlier r sink
    · obtain rfl := List.mem_singleton.mp last
      apply Successor.sinkRead_none_of_nr
      intro c' call _
      cases Option.some.inj (call.symm.trans seen)
      omega
  have reader (sink : PipeId) (atSink : y.pipes[1]? = some sink) : ∃ r, OutputReader b y sink r := by
    obtain ⟨r,origin⟩ := src.reader _ _ row sink (fields.2.2.2.1 ▸ atSink)
    exact ⟨r, ⟨by
      obtain ⟨x,mem,witness⟩ := origin.birth
      exact ⟨x, window ▸ List.mem_append_left _ mem,witness⟩⟩⟩
  refine ⟨reader,?_,?_,?_⟩
  · intro run projected
    obtain ⟨_,_,sink⟩ := ChildAssembly.EmitAttemptsProof.proj_fields projected
    obtain ⟨r,born⟩ := reader run.sink sink
    have reads : drainReads b y r run.sink = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro pair member
      obtain ⟨x,j⟩ := pair
      have first := List.fst_mem_of_mem_zipIdx member
      simp [noRead r run.sink x first]
    refine ⟨r,born,?_,?_,?_,?_,?_⟩
    · intro x mem a bytes _ hit
      rw [noRead _ _ _ mem] at hit; cases hit
    · intro j bytes mem
      rw [reads] at mem; cases mem
    · rw [reads]; exact .nil _
    · rw [reads,←fields.2.2.2.2.2,empty]; rfl
    · rw [←fields.2.2.2.2.1,off]; intro bad; cases bad
  · rw [←fields.2.2.2.2.1,off]; intro bad; cases bad
  · rw [window]
    have previous := (privconst% ProvableZdr.Gate.Proof.Successor ProvableZdr.Gate.Proof.Successor.processes_snoc)
      (e := e) (src.processes _ _ row) (by
        intro c' call _
        cases Option.some.inj (call.symm.trans seen)
        omega)
    refine ⟨children ▸ previous.child,?_,?_,?_⟩
    · rw [setup,children]; exact previous.prepareFailed
    · rw [parent,setup,children]; exact previous.forkFailed
    · intro value set
      cases Option.some.inj (set.symm.trans logged)
      exact ⟨tid,child,e,by simp,c,seen,who,nr,arg,sig,result⟩

theorem killAttempts {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es) (emit : Emitting h s d)
    (issued : IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr = 62) :
    AttemptRefinement installed (history (h ++ [⟨s,d,u,es⟩])) := by
  let e : Edge := ⟨s,d,u,es⟩
  let b := history (h ++ [e])
  obtain ⟨n,result⟩ := C1.killResult inv mi (machineInv_step inv mi step) site step emit issued nr
  have seen : e.call = some ⟨pid1,62,c.args,some n⟩ := by
    rw [show e.call = some c from issued.observed]
    have who := issued.parent
    cases c; simp_all only
  obtain ⟨stream,log⟩ := C1.childReturnSilence inv mi (machineInv_step inv mi step) site step emit issued
    (by simp [nr])
  obtain ⟨i,q,active,row,edit⟩ := observe_cleanup_kill_return inv seen stream (nsm_silent log)
  obtain ⟨⟨i',q',tid,active',row',eligible,child,_,_,arg,_⟩,signal⟩ :=
    observed_cleanup_kill inv issued.observed issued.parent nr
  cases Option.some.inj (active'.symm.trans active)
  cases Option.some.inj (row'.symm.trans row)
  have win := Launch.strictWindowInv_monAt installed h
    (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  have next := (Contracts.Reply.cutMon_snoc h e).1
  rw [show observe installed (monAt installed h) e = _ from edit] at next
  have rows (j : Nat) (y : Attempt) (atRow : (monitor installed b).attempts[j]? = some y) : RowAt b y := by
    change (Contracts.Reply.cutMon (h ++ [e])).attempts[j]? = some y at atRow
    rw [next] at atRow
    by_cases hit : j = i
    · subst j
      have open_ := (win.win.open_iff _ _ row).mpr active
      have begun := (win.lt _ _ row).1
      split at atRow <;> simp [Array.getElem?_modify,row] at atRow <;> subst y
      all_goals
        exact activeRow inv active row eligible.2.1 child issued.observed issued.parent nr arg signal result
          ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl rfl
          (Extra.EngineReplay.window_snoc open_ open_ rfl begun)
    · have old : (monAt installed h).attempts[j]? = some y := by
        split at atRow <;> simpa [Array.getElem?_modify,hit,Ne.symm hit] using atRow
      obtain ⟨f,fin⟩ := Option.ne_none_iff_exists'.mp (fun none_ =>
        hit (Option.some.inj (((win.win.open_iff _ _ old).mp none_).symm.trans active)))
      have ended := (win.lt _ _ old).2 _ fin
      exact closedRow inv.endpoint.refined.attempts old (by simp only [b,attemptEdges,fin,Option.getD_some,
        List.take_append_of_le_length ended])
  exact ⟨fun j y pos => (rows j y pos).reader,fun j y pos => (rows j y pos).drain,
    fun j y pos => (rows j y pos).before,fun j y pos => (rows j y pos).processes⟩

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
