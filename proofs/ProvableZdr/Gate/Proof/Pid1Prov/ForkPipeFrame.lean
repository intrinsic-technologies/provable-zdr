import ProvableZdr.Gate.Proof.Pid1Prov.ClockReplyTail
import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge CallSetup KernelFrame Launch

/-- The three kernel observations used by the input-fill and close contract. -/
def pipeObservations (k : KernelData) :=
  (k.pipes, k.pipeHasReader, k.pipeHasWriter)

private theorem storedPipes {k u} (f : Stored k u) : pipeObservations u = pipeObservations k :=
  (congrArg pipeObservations f.fields : pipeObservations (storage u) = pipeObservations (storage k))

private theorem runPipes {k u} (edits : RunEdits k u) : pipeObservations u = pipeObservations k := by
  induction edits with
  | generated frame =>
    obtain ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ := frame.changes <;> rw [eq] <;> rfl
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    rfl
  | growth grow =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := growStack?_eq_some grow
    unfold StackGrowth.grow
    split <;> rfl
  | syscall => rfl
  | groupExit => exact storedPipes (Stored.groupExit ..)
  | trans _ _ a b => exact b.trans a

/-- A call-free edge while PID 1 has no child keeps every pipe queue and both
endpoint tests. Network wakeups may edit epoll descriptions. -/
theorem pipes_on_callFree {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (child : outstandingChild h = none) (step : Engine.step P s d = .next u es)
    (quiet : (Edge.mk s d u es).call = none) : pipeObservations u.external = pipeObservations s.external := by
  have dom : ProcessDomain s.external none := child ▸ inv.endpoint.refined.lifetime.domain
  cases d with
  | run i => exact runPipes (run_edits mi step)
  | schedule tid => exact storedPipes (KernelFrame.schedule mi step).stored
  | network id event =>
    have view := EngineProjection.network_view step
    exact Prod.ext (congrArg (fun v : EngineProjection.EngineSocketView => v.machine.external.pipes) view)
      (Prod.ext (congrArg EngineProjection.EngineSocketView.reader view) (congrArg EngineProjection.EngineSocketView.writer view))
  | reply a =>
    cases KernelFrame.reply mi step with
    | syscall call r pending => simp [Edge.call,call.selected,pending] at quiet
    | exit _ _ found phase =>
      have same := dom.onlyTask _ _ found
      subst_vars
      have good := (mi.pid1.settled _ found).phase
      rw [phase] at good; exact good.elim
    | start _ found phase =>
      have same := dom.onlyTask _ _ found
      subst_vars
      have good := (mi.pid1.settled _ found).phase
      rw [phase] at good; exact good.elim
  | resume tid answers =>
    obtain ⟨_,_,_,_,_,_,_,found,blocked,_⟩ := (KernelFrame.resume mi step).trace
    simp [Edge.call,found,blocked] at quiet
  | trigger _ _ => exact (KernelFrame.accepted mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal _ => exact (KernelFrame.accepted mi step).elim

/-- The measured successful or failed clock reply changes the clock and the user
timespec buffer. Its queues and open pipe endpoints survive the return to PID 1. -/
theorem pipes_on_clockReply {h s w u es a} (inv : Invariant installed h s w) (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 228) (clock : (Engine.syscallArguments call.entry.context).arg1 = 1)
    (ptr : (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0)
    (step : Engine.step P s (.reply a) = .next u es) : pipeObservations u.external = pipeObservations s.external := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := clock_reply_dispatch inv pending nr clock ptr
    (noNotify_of_machineInv mi (Option.get_mem call.present)) step
  rw [eq]
  rfl

/-- Call-free edges and clock replies preserve the outstanding child marker. -/
theorem outstandingChild_along_clock {tail : List Edge} (steps : ∀ e ∈ tail, e.call = none ∨ ClockReplyValue e 0)
    (h : List Edge) : outstandingChild (h ++ tail) = outstandingChild h := by
  induction tail generalizing h with
  | nil => simp
  | cons e rest ih =>
    rw [show h ++ e :: rest = (h ++ [e]) ++ rest by simp,
      ih (fun x mem => steps x (List.mem_cons_of_mem _ mem)),outstandingChild_snoc]
    rcases steps e List.mem_cons_self with nc | ⟨_,_,_,_,_,_,_,seen,_⟩
    · simp [childAfter,nc]
    · simp [childAfter,seen]

/-- Across the sampled request, every edge in the supplied suffix is either
call-free or the measured clock reply. Both carry the same kernel pipe state. -/
theorem pipeObservations_along {h tail s w} (inv : Invariant installed (h ++ tail) s w)
    (src : SourceFacts (h ++ tail) s) (child : outstandingChild (h ++ tail) = none)
    (steps : ∀ e ∈ tail, e.call = none ∨ ClockReplyValue e 0) :
    ∀ start, DispatcherPath start tail s → pipeObservations s.external = pipeObservations start.external := by
  induction tail generalizing h with
  | nil => intro start path; cases path; rfl
  | cons e rest ih =>
    intro start path
    cases path with
    | @cons _ d u es _ _ ran allowed path =>
      let e : Edge := ⟨start,d,u,es⟩
      have cut : h ++ e :: rest = (h ++ [e]) ++ rest := by simp
      have oldChild := (outstandingChild_along_clock steps h).symm.trans child
      obtain ⟨v,arch⟩ := inv.prefix h.length e (by simp [e])
      have old : Invariant installed h start v := by simpa [e] using arch
      obtain ⟨⟨mi,_⟩,_⟩ := src.past (pre := h) (x := e) (tail := rest) rfl
      have first : pipeObservations u.external = pipeObservations start.external := by
        rcases steps e List.mem_cons_self with nc | ⟨call,a,chosen,pending,clock,ptr,_,seen,_⟩
        · exact pipes_on_callFree old mi oldChild ran nc
        · change d = .reply a at chosen
          subst d
          have current : start.external.current = some pid1 := call.selected
          change start.external.pendingSyscall? pid1 = some call at pending
          simp only [e,Edge.call,current,pending,Option.bind_eq_bind,Option.bind_some,
            Option.pure_def,Option.some.injEq,Call.mk.injEq] at seen
          exact pipes_on_clockReply old mi pending (BitVec.toNat_inj.mp seen.2.1) clock ptr ran
      exact (ih (cut ▸ inv) (cut ▸ src) (cut ▸ child) (fun x mem => steps x (List.mem_cons_of_mem _ mem)) u path).trans first

end ProvableZdr.Gate.Proof.Pid1Prov
