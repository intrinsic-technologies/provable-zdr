import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.ReadAttempt
import ProvableZdr.Gate.Proof.Machine.Extra.PagingReplies
import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Dispatch
import ProvableZdr.Gate.Proof.Pid1Prov.ReadSpanIssue

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

theorem readStopped_of_handler
    (safe : HandlerAt 0 (fun raw => growingStacks (Files.Read.execute (.decode raw)))) :
    Stopped 0 :=
  stopped_of_handler rfl safe


/-- When `P` holds, the first attempt runs on the original kernel and its stops never ask for
stack growth, so it is the only attempt. Otherwise every attempt is checked. -/
private theorem growingSafe_first {body : SysM Outcome} (ctx : Context) (P : Prop)
    (attempt : ∀ k xs, KernelFrame.Grows ctx.kernel k → (P → k = ctx.kernel) →
      let c := {ctx with kernel := k, answers := xs, failedGrowths := some []}
      AttemptResult c (body.run c))
    (first : P → ∀ why, body.run {ctx with failedGrowths := some []} = .error why →
      ∀ sid start count left, why ≠ .input (.grewStack sid start count left)) :
    SafeHandlerResult ((growingStacks body).run ctx) := by
  by_cases p : P
  · have once : AttemptResult {ctx with failedGrowths := some []} (body.run {ctx with failedGrowths := some []}) :=
      attempt ctx.kernel ctx.answers .refl (fun _ => rfl)
    cases ran : body.run {ctx with failedGrowths := some []} with
    | error why =>
      rw [VM.growingStacks_run_error body ctx why ran (first p why ran)]
      rw [ran] at once
      change ReadStop _ _ why at once
      exact once.quiet
    | ok pair =>
      obtain ⟨out,last⟩ := pair
      rw [VM.growingStacks_run_ok body ctx last out ran]
      rw [ran] at once
      cases out <;> try trivial
      all_goals exact once
  · exact growingSafe ctx (fun k xs grows => attempt k xs grows (fun h => (p h).elim))

theorem readStopped : Stopped 0 := by
  apply readStopped_of_handler
  intro h s w tid answers inv src call pending turn nr
  obtain rfl : tid = pid1 := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  obtain ⟨cur,atTask,ph⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨_,⟨start,atStart⟩,⟨tab,atTable⟩,_⟩ := KernelFrame.task_resources facts.tasks atTask
    (by simp [Task.holdsResources,Task.exitWork,ph])
  have parent := inv.endpoint.refined.machine.images.taskSpace _ atTask
  have agree : Sub.Pid1FdSources.SourceAgreement :=
    fun prior facts => Sub.Pid1Table.ledgerAgrees_of_history prior facts.prefixMachine
  have model := ModelReadStatus.of_history inv src agree (fun prior facts c n flags =>
    (Sub.Pid1FdSources.pid1BootOpenSite_of_agreement agree prior facts c n flags).1)
  let ctx : Context := {kernel := s.external,answers,cpu := Engine.cpuInfo P}
  let a := Files.Read.Arguments.decode (Engine.syscallArguments call.entry.context)
  change SafeHandlerResult ((growingStacks (Files.Read.execute a)).run ctx)
  have run (k xs) (growth : KernelFrame.Grows ctx.kernel k)
      (same : SocketRead ctx.kernel tab a → k = ctx.kernel) :
      let c : Context := {ctx with kernel := k, answers := xs, failedGrowths := some []}
      AttemptResult c ((Files.Read.execute a).run c) ∧
        ∀ why, (Files.Read.execute a).run c = .error why → SocketRead c.kernel tab a →
          ∀ sid start count left, why ≠ .input (.grewStack sid start count left) := by
    intro c
    have caller := ReplyCopy.current_of_growth growth call
    have fields := CopyGrowth.kernel_after_growth growth
    have selected : k.current = some pid1 := by rw [fields]; exact cur
    have tabAt : k.currentFileTable? = some tab := by
      simp only [KernelData.currentFileTable?,caller,Option.bind_some]
      rw [fields]
      exact atTable
    obtain ⟨sp,found⟩ := Option.isSome_iff_exists.mp ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
      ProvableZdr.Gate.Proof.Extra.KernelStop.growth_space) growth (Option.isSome_iff_exists.mpr ⟨_,atStart⟩))
    have space : k.currentSpace? = some sp := by simpa only [KernelData.currentSpace?,caller,Option.bind_some] using found
    have safe : VM.NoKvm k := by rw [fields]; exact ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
    have span (isSock : SocketRead k tab a) : SocketReadSpan k sp a.buffer.toNat a.count.toNat := by
      have unchanged : SocketRead ctx.kernel tab a := by
        obtain ⟨e,f,id,hitFd,hitFile,kind⟩ := isSock
        refine ⟨e,f,id,hitFd,?_,kind⟩
        rw [fields] at hitFile
        exact hitFile
      have now := same unchanged
      obtain ⟨fits,bss⟩ := Pid1Prov.pendingReadSpan inv src call nr
      have hsp : s.external.space? ⟨0⟩ = some sp := by
        rw [← parent]
        have := found
        rw [now] at this
        exact this
      refine ⟨fits,fun m le => ?_⟩
      exact bss_full inv hsp space (congrArg KernelData.backing now) a.buffer.toNat m (fun j lt => bss j (Nat.lt_of_lt_of_le lt le))
    exact scalarReadAttempt (c := c) a selected caller tabAt space parent ph
      (fun d => readTarget_of_slots inv src model growth cur d tabAt) (ParentRegions.of_growth src growth)
      (WriteStep.pages_after_growth inv growth) (parentWritablePrefix src.machine growth caller parent _ _) safe rfl
      (fun h => by cases h) span
  exact growingSafe_first ctx (SocketRead ctx.kernel tab a) (fun k xs growth same => (run k xs growth same).1)
    (fun isSock why ran => (run ctx.kernel answers .refl (fun _ => rfl)).2 why ran isSock)

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
