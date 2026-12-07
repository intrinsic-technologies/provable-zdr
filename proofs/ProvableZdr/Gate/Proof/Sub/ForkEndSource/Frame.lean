import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkEnds
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkAllocation
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkQueues
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepQuiet
import ProvableZdr.Gate.LinuxLemmas.Fvpl
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup ForkHistory Pid1Prov

def PipeFilesKept (s u : KernelState) : Prop :=
  ∀ ⦃fd f id⦄, descriptorFile? s pid1 fd = some f → f.target = .pipe id →
    descriptorFile? u pid1 fd = some f

private theorem tables_kept {s u : KernelState} (eq : Pid1FdsEq.TablesOpenEq s.external u.external) :
    PipeFilesKept s u := by
  intro fd f id present _
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at present ⊢
  obtain ⟨t,hit,table,tab,entry,slot,opened⟩ := present
  obtain ⟨t',now,same,_⟩ := eq.task _ hit
  exact ⟨t',now,table,by simpa only [same,KernelData.fileTable?,eq.tables] using tab,
    entry,slot,eq.files ▸ opened⟩

private theorem network_kept {s u : KernelState} {id event es}
    (step : Engine.step P s (.network id event) = .next u es) : PipeFilesKept s u := by
  obtain ⟨sock,h,en⟩ := EngineProjection.network_enabled_of_step step
  obtain ⟨rfl,_⟩ := EngineProjection.network_step h en step
  apply LinuxLemmas.Fvpl.networkResult_preserves
    (P := fun k => PipeFilesKept s {s with external := k}) _ _ _ (by intro _ _ _ h _; exact h)
  intro k sid next prior fd file pipe held target
  have old := prior held target
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at old ⊢
  obtain ⟨t,tRow,table,tableRow,e,slot,opened⟩ := old
  refine ⟨t,?_,table,?_,e,slot,LinuxLemmas.Fvpl.network_file k sid next opened (fun x => by simp [target,OpenTarget.testEpoll])⟩ <;>
    rw [LinuxLemmas.Fvpl.network_frame] <;> assumption

theorem pipeFiles_callFree {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (child : outstandingChild h = none) (step : Engine.step P s d = .next u es)
    (quiet : (Edge.mk s d u es).call = none) : PipeFilesKept s u := by
  have dom : ProcessDomain s.external none := child ▸ inv.endpoint.refined.lifetime.domain
  cases d with
  | run j => exact tables_kept (Pid1FdsEq.TablesOpenEq.run mi step)
  | schedule tid => exact tables_kept (Pid1FdsEq.TablesOpenEq.schedule
      (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) step)
  | network id event => exact network_kept step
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

theorem pipeFiles_clock {h s w u es a} (inv : Invariant installed h s w) (mi : MachineInv s)
    {call : KernelData.PendingSyscall s.external pid1} (found : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 228) (clock : (Engine.syscallArguments call.entry.context).arg1 = 1)
    (ptr : (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0)
    (step : Engine.step P s (.reply a) = .next u es) : PipeFilesKept s u := by
  obtain ⟨sp,val,time,bytes,back,_,_,_,_,eq,_⟩ := Launch.clock_reply_dispatch inv found nr clock ptr
    (Launch.noNotify_of_machineInv mi (Option.get_mem call.present)) step
  intro fd f id present _
  obtain ⟨_,row,_⟩ := pendingSyscall_lookup call
  rw [eq]
  simp only [descriptorFile?,row,Option.bind_eq_bind,Option.bind_some] at present
  let k := {s.external with time, backing := back}
  change descriptorFile? {s with external := k.setTask pid1 {call.task with phase := .user}} pid1 fd = _
  simp only [descriptorFile?,task?_setTask,ite_true,Option.bind_eq_bind,Option.bind_some]
  exact present

theorem pipeFiles_clockSuffix {h tail s w} (inv : Invariant installed (h ++ tail) s w)
    (src : SourceFacts (h ++ tail) s) (child : outstandingChild (h ++ tail) = none)
    (steps : ∀ e ∈ tail, e.call = none ∨ ClockReplyValue e 0) :
    ∀ start, DispatcherPath start tail s → PipeFilesKept start s := by
  induction tail generalizing h with
  | nil => intro start path; cases path; intro _ _ _ old _; exact old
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
      have first : PipeFilesKept start u := by
        rcases steps e List.mem_cons_self with nc | ⟨call,a,chosen,pending,clock,ptr,_,seen,_⟩
        · exact pipeFiles_callFree old mi oldChild ran nc
        · change d = .reply a at chosen
          subst d
          have current : start.external.current = some pid1 := call.selected
          change start.external.pendingSyscall? pid1 = some call at pending
          simp only [e,Edge.call,current,pending,Option.bind_eq_bind,Option.bind_some,
            Option.pure_def,Option.some.injEq,Call.mk.injEq] at seen
          exact pipeFiles_clock old mi pending (BitVec.toNat_inj.mp seen.2.1) clock ptr ran
      intro fd file id present target
      exact (ih (cut ▸ inv) (cut ▸ src) (cut ▸ child) (fun x mem => steps x (List.mem_cons_of_mem _ mem)) u path) (first present target) target

end ProvableZdr.Gate.Proof.Sub.ChildSetup
