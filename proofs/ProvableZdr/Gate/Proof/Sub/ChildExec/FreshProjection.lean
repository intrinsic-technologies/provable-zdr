import ProvableZdr.Gate.Proof.Sub.ChildExec.FreshDrain

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude Sub.ExecIsolation Sub.PhaseWindows
open Sub.ChildAssembly.EmitAttemptsProof

/-- A projection first created by a child edge starts with the reader installed
for that request. PID 1 has neither consumed output nor observed EOF. -/
theorem freshProjectionDrain : ParkedPid1.FreshProjectionDrain := by
  intro h s u w d es tid i q run inv mi _ actor other step _ _ row prior proj _
  obtain ⟨task,found⟩ := actor_task mi actor step
  obtain ⟨a,qa,active,atA,child⟩ := active_child inv other found
  have quiet : ∀ n < h.length, Launch.Send82Quiet (monAt installed (h.take n)) :=
    fun n hn => Launch.send82Quiet_of_invariant inv n (Nat.le_of_lt hn)
  have windows := Launch.strictWindowInv_monAt installed h quiet
  by_cases activeQ : i = a
  · subst a
    cases Option.some.inj (row.symm.trans atA)
    have open_ := (windows.win.open_iff _ _ row).2 active
    have window : attemptEdges (history (h ++ [⟨s,d,u,es⟩])) q =
        attemptEdges (history h) q ++ [⟨s,d,u,es⟩] :=
      Extra.EngineReplay.window_snoc open_ open_ rfl (windows.lt _ _ row).1
    have unwaited : q.waited = none := by
      cases waited : q.waited with
      | none => rfl
      | some st =>
        have absent := Sub.ChildReadEnds.alone_of_waited inv ⟨active,row⟩ waited other
        rw [found] at absent
        contradiction
    obtain ⟨empty,notDrained⟩ := FreshOutput.unwaited_output installed (history h) active row unwaited
    obtain ⟨_,_,sink⟩ := proj_fields proj
    obtain ⟨reader,origin⟩ := inv.endpoint.refined.attempts.reader i q row run.sink sink
    have noParent : ∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1 := by
      intro c seen
      have who := call_actor seen
      rw [actor] at who
      exact Option.some.inj who ▸ other
    have silent : ∀ x ∈ attemptEdges (history (h ++ [⟨s,d,u,es⟩])) q,
        sinkRead? reader run.sink x = none := by
      intro x mem
      rw [window] at mem
      rcases List.mem_append.mp mem with old | last
      · exact liveSinkReads inv other found active row child reader run.sink x old
      · cases List.mem_singleton.mp last
        exact noRead_of noParent _ _
    have noReads : drainReads (history (h ++ [⟨s,d,u,es⟩])) q reader run.sink = [] := by
      apply List.filterMap_eq_nil_iff.mpr
      intro ⟨x,j⟩ mem
      change Option.map (fun bytes => (j,bytes)) (sinkRead? reader run.sink x) = none
      simp only [silent x (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mem)),Option.map_none]
    refine ⟨reader,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
    · obtain ⟨e,member,witness⟩ := origin.birth
      exact ⟨e,window ▸ List.mem_append_left _ member,witness⟩
    · intro x mem ans bytes _ read
      rw [silent x mem] at read
      contradiction
    · simp [noReads]
    · rw [noReads]
      exact .nil _
    · have nilBytes : octets [] = ByteArray.empty := by decide
      simpa [noReads, nilBytes] using empty
    · simp [notDrained]
    · simp [notDrained]
  · have closed : q.finishAt ≠ none := fun open_ => activeQ
      (Option.some.inj (((windows.win.open_iff _ _ row).1 open_).symm.trans active))
    obtain ⟨f,fin⟩ := Option.ne_none_iff_exists'.mp closed
    have old : childProjection (history h) q = some run :=
      (Extra.EngineReplay.projection_closed fin ((windows.lt _ _ row).2 f fin)).symm.trans proj
    rw [prior] at old
    contradiction

end ProvableZdr.Gate.Proof.Sub.ChildExec
