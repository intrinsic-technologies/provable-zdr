import ProvableZdr.Gate.Contracts.Launch.DeadlinesSite
import ProvableZdr.Gate.Contracts.Launch.DeadlinesMonitor
import ProvableZdr.Gate.Proof.Machine.EngineReadRequest
import ProvableZdr.Gate.Contracts.Attempt.InputClose

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser Contracts.Reply

/-- The monitor record needed between the successful clock sample and the pending fork.
The three pipe identities remain the ones recorded by the three successful allocations. -/
structure ForkMonitor (h : List Edge) (i : Nat) (input output status : PipeId) : Prop where
  record : ∃ keys kill reply q,
    (monAt installed h).session.phase = .forking keys i kill reply ∧
    (monAt installed h).active = some i ∧ (monAt installed h).attempts[i]? = some q ∧
    q.t.isSome = true ∧ q.child = none ∧ q.inputClosed = true ∧
    q.pipes[0]? = some input ∧ q.pipes[1]? = some output ∧ q.pipes[2]? = some status

/-- All three channels and the pre-fork monitor fields at the successful clock reply. -/
theorem forkMonitor_after_clock_of_table {h s w u answers keys i q input output status t kill reply}
    (inv : Invariant installed h s w) (call : KernelData.PendingSyscall s.external pid1)
    (clock : (Edge.mk s (.reply answers) u []).call =
      some ⟨pid1,228,Engine.syscallArguments call.entry.context,some 0⟩)
    (arg : (Engine.syscallArguments call.entry.context).arg1 = 1)
    (nsm : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests)
    (phase : (monAt installed h).session.phase = .starting keys i)
    (atQ : (monAt installed h).attempts[i]? = some q)
    (good : q.setupFailed = false) (full : q.pipes.size = 3) (closed : q.inputClosed = true)
    (inPipe : q.pipes[0]? = some input) (outPipe : q.pipes[1]? = some output)
    (stPipe : q.pipes[2]? = some status)
    (sample : timespec u (Engine.syscallArguments call.entry.context).arg2 = some t)
    (times : requestDeadlines t (monAt installed h).session.lifetimeMs = some (kill,reply)) :
    ForkMonitor (h ++ [⟨s,.reply answers,u,[]⟩]) i input output status := by
  obtain ⟨_,active,q₀,atQ₀,noChild,_,_,_⟩ := Launch.monAt_starting_invariants inv.endpoint.monitor phase
  have same : q₀ = q := Option.some.inj (atQ₀.symm.trans atQ)
  subst q₀
  obtain ⟨_,active',_,_,_,bad | ⟨v,read,err | ok⟩⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.clock_observe_eq)
      (v := 0) inv (call := call) clock arg nsm phase active atQ (fun _ => ⟨full,closed⟩)
  · have impossible : (none : Option Nat) = some t := bad.1.symm.trans sample
    cases impossible
  · exact (err.1 rfl).elim
  obtain rfl := Option.some.inj (read.symm.trans sample)
  obtain ⟨_,session,arr⟩ := ok
  rw [good] at session
  have ph : (Spec.Gate.step (monAt installed h).session (.startTime v)).phase =
      .forking keys i kill reply := by
    rw [Contracts.Attempt.step_eq_advance,Contracts.Attempt.advance_start_some phase times]
    · rfl
    · rw [Contracts.Attempt.advance_start_some phase times]; rfl
  refine ⟨keys,kill,reply,{q with t := some v, parentFailed := q.setupFailed},?_,active',?_,rfl,noChild,closed,inPipe,outPipe,stPipe⟩
  · rw [session]; exact ph
  · rw [arr,(privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesSite ProvableZdr.Gate.Proof.Launch.array_getElem?_modify)]
    simp only [ite_true,atQ,Option.map_some]

/-- A quiet edge carries the same attempt and all of its pipe IDs up to fork issue. -/
theorem ForkMonitor.silent {h e i a b c}
    (prior : ForkMonitor h i a b c) (noCall : e.call = none)
    (nsm : installed.nsm.observe e = ([],[])) (valid : (monAt installed (h ++ [e])).valid = true) :
    ForkMonitor (h ++ [e]) i a b c := by
  obtain ⟨keys,kill,reply,q,phase,active,atQ,rest⟩ := prior.record
  refine ⟨keys,kill,reply,q,?_,?_,?_,rest⟩ <;>
    rw [Launch.monAt_snoc_silent noCall nsm valid] <;> assumption

/-- A quiet suffix after the clock, including the fork's SYSCALL issue, preserves
the same three identities. Validity at the cut before the reply suffices. -/
theorem ForkMonitor.along {pre tail i a b c} (prior : ForkMonitor pre i a b c)
    (quiet : ∀ e ∈ tail, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests)
    (valid : (monAt installed (pre ++ tail)).valid = true) : ForkMonitor (pre ++ tail) i a b c := by
  induction tail generalizing pre with
  | nil => simpa using prior
  | cons e rest ih =>
    have endpoint : (monAt installed ((pre ++ [e]) ++ rest)).valid = true := by simpa using valid
    obtain ⟨noCall,nsm⟩ := quiet e List.mem_cons_self
    have atHead := prior.silent noCall (nsm_silent nsm) (Launch.monAt_valid_prefix _ _ rest endpoint)
    simpa using ih atHead (fun x mem => quiet x (List.mem_cons_of_mem _ mem)) endpoint

/-- The request and weights are extracted from the same attempt index as the three
channels. The archived close edge witnessed the writer disappearing on that exact input. -/
theorem forkMonitor_request_and_close_of_table {h i a b c} (hm : ForkMonitor h i a b c) :
    ∃ req weights, ChildFds.ForkRequest h i req weights ∧
      ∃ (j : Nat) (e : Edge), h[j]? = some e ∧ e.after.external.pipeHasWriter a = false := by
  obtain ⟨_,_,_,q,_,_,atQ,_,_,closed,first,_,_⟩ := hm.record
  have idx : i < (cutMon h).attempts.size := (Array.getElem?_eq_some_iff.mp atQ).1
  obtain ⟨ghost,keys,cs,consumed,witness,kw,afterLoad,afterWeights,weights,loaded,loop,⟨req,path⟩,_⟩ :=
    (monInv_all h).2 i idx
  obtain ⟨p,j,e,at0,_,edge,noWriter⟩ :=
    ((Contracts.Attempt.closeAt_monitor installed (history h)).wit i q atQ).close closed
  obtain rfl := Option.some.inj (at0.symm.trans first)
  exact ⟨req,weights,⟨ghost,keys,cs,kw,afterLoad,afterWeights,consumed,witness,loaded,loop,path⟩,j,e,edge,noWriter⟩

end ProvableZdr.Gate.Proof.Pid1Prov
