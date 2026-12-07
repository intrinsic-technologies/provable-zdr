import ProvableZdr.Gate.Contracts.Cleanup.ReturnedChildEffect

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser

/-- Closing the last writer of the active attempt's input pipe before a start time
was recorded changes its inputClosed flag, even during terminal cleanup. -/
inductive InputClose (h : List Edge) (e : Edge) : Prop where
  | lastWriter {i q args f pipe}
      (live : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
      (beforeClock : q.t = none) (wasOpen : q.inputClosed = false) (input : q.pipes[0]? = some pipe)
      (seen : e.call = some ⟨pid1,3,args,some 0⟩) (file : e.callFile ⟨pid1,3,args,some 0⟩ = some f)
      (target : f.target = .pipe pipe) (write : f.Writable)
      (had : e.before.external.pipeHasWriter pipe = true) (gone : e.after.external.pipeHasWriter pipe = false)
      (stream : e.events.filterMap installed.vsock.output = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) : InputClose h e

private theorem observe_last_writer {a : Monitor} {e : Edge} {i q args f pipe}
    (live : a.active = some i) (row : a.attempts[i]? = some q) (beforeClock : q.t = none)
    (wasOpen : q.inputClosed = false) (input : q.pipes[0]? = some pipe)
    (seen : e.call = some ⟨pid1,3,args,some 0⟩) (file : e.callFile ⟨pid1,3,args,some 0⟩ = some f)
    (target : f.target = .pipe pipe) (write : f.Writable)
    (had : e.before.external.pipeHasWriter pipe = true) (gone : e.after.external.pipeHasWriter pipe = false)
    (stream : e.events.filterMap installed.vsock.output = []) (ns : installed.nsm.observe e = ([],[])) :
    observe installed a e = {a with attempts := a.attempts.modify i fun x => {x with inputClosed := true}} := by
  simp [observe,seen,stream,ns,live,row,requestStepEq,modifyAttemptEq,beforeClock,wasOpen,
    file,target,input,write,had,gone,Id.run,bind,pure,forIn] <;> first | rfl | (split <;> rfl)

/-- The successful close changes just the active attempt and the edge position. -/
theorem InputClose.monitor {h e} (closed : InputClose h e) :
    let a := monAt installed h
    ∃ i q, a.active = some i ∧ a.attempts[i]? = some q ∧ q.inputClosed = false ∧
      monAt installed (h ++ [e]) =
        {a with pos := a.pos + 1, attempts := a.attempts.modify i fun x => {x with inputClosed := true}} := by
  obtain ⟨live,row,beforeClock,wasOpen,input,seen,file,target,write,had,gone,stream,log⟩ := closed
  have observed := observe_last_writer live row beforeClock wasOpen input seen file target write had gone
    stream (nsm_silent log)
  refine ⟨_,_,live,row,wasOpen,?_⟩
  have snoc : monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
    simp [monAt,Spec.Gate.monitor,List.foldl_append]
  rw [snoc,observed]

/-- The last-writer close preserves the cursor and wire plan. An earlier deadline
overflow is incompatible with the active row still lacking its start time. -/
theorem inputClose_effect {h s w d u es} (inv : Invariant installed h s w)
    (frame : EmissionFrame h w ⟨s,d,u,es⟩) (closed : InputClose h ⟨s,d,u,es⟩) :
    let e := Edge.mk s d u es
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  let e := Edge.mk s d u es
  obtain ⟨_,_,_,_,_,monitor⟩ := closed.monitor
  have valid : (monAt installed (h ++ [e])).valid = true := by
    rw [monitor]
    exact inv.endpoint.monitor
  obtain ⟨live,row,beforeClock,_,_,seen,_,_,_,_,_,stream,log⟩ := closed
  have trace := cleanup_call_trace inv seen (by decide : (3 : Nat) ∈ [2,3,34,61,62,230]) stream log
  have prior : ¬ OverflowSeen h := by
    intro bad
    obtain ⟨_,⟨_,_,_,active,found,start,_⟩,_⟩ := inv.endpoint.overflow bad
    cases Option.some.inj (live.symm.trans active)
    cases Option.some.inj (row.symm.trans found)
    rw [beforeClock] at start
    contradiction
  have after : OverflowCleanup installed (h ++ [e]) u := by
    rintro ⟨edge,member,overflow⟩
    rcases List.mem_append.mp member with old | last
    · exact (prior ⟨edge,old,overflow⟩).elim
    · cases List.mem_singleton.mp last
      obtain ⟨other,_,call,_,nr,_⟩ := overflow
      cases Option.some.inj (seen.symm.trans call)
      exact False.elim ((by decide : (3 : Nat) ≠ 228) nr)
  have endpoint : Endpoint installed (h ++ [e]) u w :=
    ⟨frame.memory,trace.tail,trace.channels,valid,trace.bytes,trace.nsm,frame.edge.after,after,
      frame.refined,frame.signals,frame.process,frame.noKvm⟩
  refine ⟨⟨frame.edge,endpoint,trace.sources.extend,fun bad => (prior bad).elim,?_,
    inv.index_of_keep trace.plan (.noSent trace.plan (.of_nonwrite seen (by decide : (3 : Nat) ≠ 1)))⟩,trace.plan,trace.requests⟩
  rw [trace.plan]
  exact .keep rfl rfl

end ProvableZdr.Gate.Proof.Cleanup
