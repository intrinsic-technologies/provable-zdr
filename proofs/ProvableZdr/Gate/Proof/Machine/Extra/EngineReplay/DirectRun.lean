import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Run
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Retained

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs
open LinuxUserProofs.EngineProjection LinuxUserProofs.Generated

/-- A generated instruction which the first pass of the Linux restart loop
classifies as completed. The event latch supplies the next user entry. -/
structure DirectPass (j : KernelState) (tid : Tid) (i : StepInputs) (u : KernelState) : Prop where
  ring : j.CPL = 3
  fetch : Machine.refusal (Attempt.fetch j.external) j.RIP = none
  raw : letI : X86.Machine.Bindings := attemptBindings P i.tsc
    X86.Machine.step (attemptState j i.bits) (Attempt.translation i.pageFaultPresent) Attempt.delivery = some (.next u)
  classified : Attempt.classify tid u = .completed u
  event : u.Current_Event = .No_Event

private theorem DirectPass.backing {j tid i u} (pass : DirectPass j tid i u)
    (ref : KernelData.UserExecution j.external tid) :
    ∃ b : BackingStore, u.external = {j.external with backing := b} := by
  have done_ := run_of_step P j u ref i pass.ring pass.fetch pass.raw pass.classified
  have user := (run_completed_user done_).1
  obtain ⟨b,same | ⟨other,t,trap,cur,_,_,after⟩⟩ :=
    (generatedPlatformFrame (attemptState j i.bits) u i.tsc i.pageFaultPresent pass.raw).changes
  · exact ⟨b,same⟩
  · obtain rfl := Option.some.inj (ref.selected.symm.trans cur)
    rw [after,task?_setTask] at user
    simp at user

private theorem classifyAt {tid : Tid} {v next : KernelState} (classified : Attempt.classify tid v = .completed next) :
    next = v := by
  unfold Attempt.classify at classified
  repeat' first | split at classified | contradiction | exact (Attempt.Result.completed.inj classified).symm

/-- A first-pass completion uses the generated instruction pairing directly.
The read-only file and open-descriptor relation is retained on the new entry. -/
theorem advanceDirectRun {run joint loaded past j solo u i}
    (p : ProjectionPrefix run joint loaded run.steps past solo) (source : NextSource run past j solo)
    {jr : KernelData.UserExecution j.external run.tid} (found : j.external.userExecution? run.tid = some jr)
    (pass : DirectPass j run.tid i u) (clear : j.external.notifyingChild = none) :
    let e := Edge.mk j (.run i) u []
    ∃ next, let past' := past ++ [Edge.mk solo (.run i) next []]
      ProjectionPrefix (appendSelected run e) joint loaded (appendSelected run e).steps past' next ∧
        NextSource (appendSelected run e) past' u next := by
  have atTask := TaskAt.lookup jr.toTaskAt
  have user : jr.task.phase = .user := by
    have active := jr.user
    change jr.task.phase.isUser = true at active
    cases ph : jr.task.phase <;> simp_all [Task.Phase.isUser]
  have alive : jr.task.exitWork = none := by rw [Task.exitWork,user]
  have live := source.live jr.task atTask alive
  have cpu := ChildMode.user_entry (source.context _ atTask (.inl user)) (by rw [atTask]; exact congrArg some user)
  have ctx := congrArg (@Machine.ThreadContext.capture Unit) cpu.view
  have view : RunView run.tid run.sink soloPorts.sink j solo :=
    ⟨ctx,cpu.ext.sink,cpu.ext.jointSelected.trans cpu.ext.soloSelected.symm,cpu.ext.phase,cpu.ext.pages⟩
  obtain ⟨sr,soloFound⟩ := view.caller jr
  letI : X86.Machine.Bindings := attemptBindings P i.tsc
  have paired := generated_of_hooks (liveOpen_hooks run.tid 7 run.sink soloPorts.sink i.tsc i.pageFaultPresent) cpu i.bits
  rw [pass.raw] at paired
  generalize raw : X86.Machine.step (attemptState solo i.bits) (Attempt.translation i.pageFaultPresent) Attempt.delivery = result at paired
  cases paired with
  | @next _ next rel =>
    have classified := (classify_projected rel).classify rel
    rw [pass.classified] at classified
    generalize finish : Attempt.classify run.tid next = kind at classified
    cases classified with
    | @completed _ out _ =>
      have eq := classifyAt finish
      subst out
      have ring : solo.CPL = 3 := (congrArg (fun s : X86.State Unit => s.CPL) cpu.view).symm.trans pass.ring
      obtain ⟨a,b,rho,left,right,pages⟩ := cpu.ext.pages
      have fetch := pages.refusal left right (congrArg (fun s : X86.State Unit => s.RIP) cpu.view)
      have event := (congrArg (fun s : X86.State Unit => s.Current_Event) rel.view).symm.trans pass.event
      have pass' : DirectPass solo run.tid i next := ⟨ring,fetch ▸ pass.fetch,raw,finish,event⟩
      have accepted := engineStep_of_step P j u run.tid jr i jr.selected found pass.ring pass.fetch pass.raw pass.classified
      have stand := engineStep_of_step P solo next run.tid sr i sr.selected soloFound ring pass'.fetch raw finish
      have same := run_observation i jr sr ctx cpu.ext.sink (runView_of_generated rel)
      obtain ⟨back,external⟩ := pass.backing jr
      obtain ⟨back',external'⟩ := pass'.backing sr
      have done_ := run_of_step P j u jr i pass.ring pass.fetch pass.raw pass.classified
      have active := run_completed_user done_
      have post : ProfileEntry run.tid run.sink soloPorts.sink userReads (LiveOpen run.tid 7) u next :=
        ⟨⟨congrArg (fun c : X86.State Unit => {c with oracle := .ofList []}) rel.view,rel.ext,
          nofun,nofun,rel.ce,fun _ => ⟨active.2,pass.event⟩⟩,active.1⟩
      let edge := Edge.mk j (.run i) u []
      have picked : ChildSink.selected run.tid edge = true := by simp [ChildSink.selected,edge,jr.selected]
      have quiet : NoChildNotification edge := ⟨clear,by simpa only [edge,external] using clear⟩
      have walk := p.advance live quiet picked accepted (.paired stand same) rel.ext.sink (.equal rfl)
      refine ⟨next,?_,?_⟩
      · simpa only [appendSelected,edge,List.filter_cons,picked,ite_true,List.filter_nil] using
          (show ProjectionPrefix {run with steps := run.steps ++ [edge]} joint loaded (run.steps ++ [edge])
            (past ++ [⟨solo,.run i,next,[]⟩]) next from ⟨walk.history,walk.sink,walk.ledger,walk.ends⟩)
      · apply runSource (run := appendSelected run edge) (.user post)
        · intro x member
          rcases List.mem_append.mp member with old | last
          · exact live x old
          · obtain rfl := List.mem_singleton.mp last; rfl
        · intro _
          simpa only [appendSelected,Llama2c.pipeBytes,KernelData.pipe?,external,external'] using source.input _ atTask (.inl user)
        · exact ((source.sinkPair atTask alive).jointTables (by rw [external]) (by rw [external])).soloTables
            (by rw [external']) (by rw [external'])
        · exact ((source.files _ atTask alive).joint
            (.ofTables (by rw [external]; rfl) (by rw [external]) (by rw [external]) (by rw [external]))).solo
            (.ofTables (by rw [external']; rfl) (by rw [external']) (by rw [external']) (by rw [external']))
        · intro caller
          obtain ⟨row,ph,_⟩ := Contracts.Attempt.ref_task caller
          have phase := active.1
          change u.external.task? run.tid = some _ at row
          rw [row,Option.map_some,ph] at phase
          cases phase

/-- A selected non-init task completes a generated instruction in one pass. -/
def DirectChildRun (s : KernelState) (i : StepInputs) : Prop :=
  ∃ tid, tid ≠ pid1 ∧ ∃ (ref : KernelData.UserExecution s.external tid) (u : KernelState),
    s.external.userExecution? tid = some ref ∧ DirectPass s tid i u

theorem directRunStep {h j w finish i es} (inv : Invariant installed h j w) (mi : MachineInv j)
    (held : EngineReplay h j) (direct : DirectChildRun j i) (step : Engine.step P j (.run i) = .next finish es) :
    EngineReplay (h ++ [⟨j,.run i,finish,es⟩]) finish := by
  obtain ⟨tid,child,ref,u,found,pass⟩ := direct
  have actual := engineStep_of_step P j u tid ref i ref.selected found pass.ring pass.fetch pass.raw pass.classified
  obtain ⟨same,quiet⟩ := Step.Result.next.inj (step.symm.trans actual)
  subst finish es
  let e := Edge.mk j (.run i) u []
  obtain ⟨back,external⟩ := pass.backing ref
  have mon := monitorAtSilent (h := h) (e := e) rfl rfl (by simp only [e,external])
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  have owner := ((inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr ref.present)).resolve_left child).symm
  apply retainedStep (e := e) inv held attempts active
  · rw [outstandingChild_snoc]; rfl
  · intro other win
    apply ignoredCut win (by rfl)
    exact noDeliveryOfRows rfl (by simp only [e,external,KernelData.task?]) (by simp only [e,external,KernelData.process?])
  · exact fun _ => rfl
  · intro id t _ row live image
    exact ⟨t,by simpa only [e,external,KernelData.task?] using row,live,
      by simpa only [e,childExecutable,external,KernelData.task?,KernelData.space?] using image,
      unkilled_congr (by simp only [e,external,KernelData.process?]),fun ctx phase => ⟨ctx,phase⟩⟩
  · intro id _ picked
    have who : tid = id := Option.some.inj (ref.selected.symm.trans (beq_iff_eq.mp picked))
    exact who ▸ owner
  · intro idx q run joint b req weights loaded past solo _ cur _ p source
    have who := Option.some.inj (owner.symm.trans cur.2.1)
    subst tid
    obtain ⟨_,procs⟩ := mi.procs
    obtain ⟨next,walk,post⟩ := advanceDirectRun p source found pass procs.noNotification
    exact ⟨_,next,walk,post⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
