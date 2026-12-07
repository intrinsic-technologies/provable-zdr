import ProvableZdr.Gate.Contracts.Cleanup.ChildEmission
import ProvableZdr.Gate.Contracts.Cleanup.WaitEmission

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The terminal monitor distinguishes an actual copied wait status from an errno. -/
inductive ChildReturn (h : List Edge) : Edge → Prop where
  | kill {e : Edge} {args n} (seen : e.call = some ⟨pid1,62,args,some n⟩)
      (stream : e.events.filterMap installed.vsock.output = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) : ChildReturn h e
  | waitError {e : Edge} {args n i q tid} (seen : e.call = some ⟨pid1,61,args,some n⟩) (negative : n < 0)
      (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
      (child : q.child = some tid) (stream : e.events.filterMap installed.vsock.output = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) : ChildReturn h e
  | collected {e : Edge} {tid : Tid} {args i q bytes} (seen : e.call = some ⟨pid1,61,args,some (Int.ofNat tid.val)⟩)
      (active : (monAt installed h).active = some i) (row : (monAt installed h).attempts[i]? = some q)
      (child : q.child = some tid) (target : args.arg1 = BitVec.ofNat 64 tid.val) (flags : args.arg3 = 0)
      (copied : memory e.after pid1 args.arg2.toNat 4 = some bytes)
      (stream : e.events.filterMap installed.vsock.output = [])
      (log : e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) : ChildReturn h e

/-- Machine and program-position fields of the successor at a cleanup return. -/
structure EmissionFrame (h : List Edge) (w : Cursor) (e : Edge) : Prop where
  edge : EdgeFacts installed e
  memory : MachineCuts installed (h ++ [e]) e.after w
  refined : Refinement installed (h ++ [e]) e.after w
  process : Pid1ProcessFacts e.after.external
  signals : Pid1SignalsQuiet e.after.external
  noKvm : VM.NoKvm e.after.external

private theorem child_valid {h e} (valid : (observe installed (monAt installed h) e).valid = true) :
    (monAt installed (h ++ [e])).valid = true := by
  have snoc : monAt installed (h ++ [e]) =
      {observe installed (monAt installed h) e with pos := (monAt installed h).pos + 1} := by
    simp [monAt,monitor,List.foldl_append]
  rw [snoc]
  exact valid

/-- A returned PID-1 kill or exact-child wait has a full cleanup effect at the source cursor. -/
theorem returned_child_effect {h s w d u es} (inv : Invariant installed h s w)
    (frame : EmissionFrame h w ⟨s,d,u,es⟩) (cut : ChildReturn h ⟨s,d,u,es⟩) :
    let e := Edge.mk s d u es
    Effect installed h w e w ∧ planned installed (h ++ [e]) w = planned installed h w ∧
      (installed.nsm.observe e).1 = [] := by
  cases cut with
  | kill seen stream log =>
    obtain ⟨⟨i,q,tid,live,row,_,child,_⟩,_⟩ := observed_cleanup_kill inv seen rfl rfl
    obtain ⟨j,r,active,lookup,observed⟩ := observe_cleanup_kill_return inv seen stream (nsm_silent log)
    refine child_call_effect inv seen (.inr rfl) ⟨i,q,tid,live,row,child⟩ ?_ stream log
      frame.edge frame.memory frame.refined frame.process frame.signals frame.noKvm
    apply child_valid
    rw [observed]
    split <;> exact inv.endpoint.monitor
  | waitError seen negative active row child stream log =>
    refine child_call_effect inv seen (.inl rfl) ⟨_,_,_,active,row,child⟩ ?_ stream log
      frame.edge frame.memory frame.refined frame.process frame.signals frame.noKvm
    apply child_valid
    rw [observe_cleanup_wait_error active row stream (nsm_silent log) seen negative]
    exact inv.endpoint.monitor
  | collected seen active row child target flags copied stream log =>
    refine child_call_effect inv seen (.inl rfl) ⟨_,_,_,active,row,child⟩ ?_ stream log
      frame.edge frame.memory frame.refined frame.process frame.signals frame.noKvm
    apply child_valid
    rw [observe_cleanup_wait_success active row child stream (nsm_silent log) seen target flags copied]
    exact inv.endpoint.monitor

end ProvableZdr.Gate.Proof.Cleanup
