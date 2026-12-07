import ProvableZdr.Gate.Proof.EngineProjection.SoloStops

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUserProofs.VM Extra.EngineReplay

/-- One successful deletion per pending APIC slot completes the driver's release sweep. -/
private theorem releaseAnswers (k : KernelData) (space : AddressSpaceId) (cpu : CpuInfo) :
    let packet := List.replicate (k.releaseKvmFiles.kvmApicTeardowns space).length Answer.ok
    (Driver.releaseUnheld space).run ⟨k,packet,[],none,cpu⟩ =
      .ok ((),⟨k.releaseKvm space (fun _ => true),[],[],none,cpu⟩) := by
  let accept (id : KvmVmId) (failed : List KvmVmId) : SysM (ForInStep (List KvmVmId)) := do
    let r ← Kvm.ApicSlotDeletion.read
    if (r matches .allocationFailed) then return .yield (id :: failed)
    else return .yield failed
  have loop (ids : List KvmVmId) (failed : List KvmVmId) :
      (forIn ids failed accept).run ⟨k,List.replicate ids.length Answer.ok,[],none,cpu⟩ =
        .ok (failed,⟨k,[],[],none,cpu⟩) := by
    induction ids with
    | nil => rfl
    | cons id tail ih =>
      rw [List.forIn_cons]
      exact ih
  change ((do
    let failed ← forIn (k.releaseKvmFiles.kvmApicTeardowns space) [] accept
    setKernel (k.releaseKvm space fun id => !failed.contains id)) : SysM Unit).run _ = _
  rw [StateT.run_bind,loop]
  rfl

/-- A returning syscall body with the same value for every unused suffix has a
complete answer packet. The driver may change the kernel during the release. -/
theorem returnPacket {k u t v} (body : SysM Outcome) (head : List Answer) (cpu : CpuInfo)
    (task : u.currentTask? = some t)
    (ran : ∀ rest, body.run ⟨k,head ++ rest,[],none,cpu⟩ = .ok (.returns v,⟨u,rest,[],none,cpu⟩)) :
    ∃ answers next, runOutcome k answers (withDriverReleaseOnReturn body) cpu =
      .ok ⟨.returns v,next,[]⟩ := by
  let suffix := List.replicate (u.releaseKvmFiles.kvmApicTeardowns t.space).length Answer.ok
  let ctx : Context := ⟨u,suffix,[],none,cpu⟩
  have current : getCurrentTask ctx = .ok (t,ctx) := by
    simp only [ctx,getCurrentTask,bind,StateT.bind,get,getThe,MonadStateOf.get,StateT.get,
      task,pure,StateT.pure,Except.pure,Except.bind]
  have start := ran suffix
  have release : Driver.releaseUnheld t.space ctx = .ok ((),⟨u.releaseKvm t.space (fun _ => true),[],[],none,cpu⟩) :=
    releaseAnswers u t.space cpu
  refine ⟨head ++ suffix,u.releaseKvm t.space (fun _ => true),?_⟩
  change body ⟨k,head ++ suffix,[],none,cpu⟩ = .ok (.returns v,ctx) at start
  simp only [runOutcome,withDriverReleaseOnReturn,StateT.run,bind,StateT.bind,start,Except.bind,
    ↓reduceIte,current,release,pure,StateT.pure,Except.pure]
  rfl

private theorem gapIte {c : Prop} [Decidable c] (a b : Gap) :
    ∃ g, (if c then Step.Result.gap a else Step.Result.gap b) = Step.Result.gap g := by
  by_cases h : c
  · exact ⟨a, if_pos h⟩
  · exact ⟨b, if_neg h⟩

/-- A raw return at a live solo checkpoint cannot encode a restart code. This
holds even when the joint and solo driver sweeps consumed different packets. -/
theorem soloReturningNormal {loaded solo tid ports past answers r v}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded past solo)
    (live : ∀ e ∈ past, Ladder.exitStatus? e.events = none)
    (call : KernelData.PendingSyscall solo.external tid) (pending : solo.external.pendingSyscall? tid = some call)
    (exec : Syscalls.execute solo.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers profileCpu = .ok r)
    (value : r.outcome = .returns v) : Errno.restartCode? v = none := by
  have cut := (extend_solo_prefix hist live []).1
  simp only [List.append_nil,Ladder.trace] at cut
  have clean : NoHiddenCompletions solo := cut ▸ (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).completions
  obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
  have filters := (clean _ _ row).1
  let site : PendingEntry solo tid call.task call.entry := ⟨sel,row,phase,filters⟩
  have guard := site.areasKept_of_prefix safe hist live ((maskedSyscallNumber call.entry) ▸ exec)
  cases code : Errno.restartCode? v with
  | none => rfl
  | some restart =>
    -- lean-x86: a returned restart code ends at the clone-restart environment gap or at
    -- `restartCodeGap`; either is a gap after the prefix.
    have shape : ∃ g, Engine.step P solo (.reply answers) = .gap g := by
      simp only [Engine.step,sel,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
        Engine.replySyscall,Engine.seccompVerdict,filters]
      change ∃ g, (match Syscalls.execute solo.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers profileCpu with
        | .error err => Step.Result.ofStop (.syscall (Engine.syscallNumber call.entry.context).toNat) err
        | .ok ok => Engine.completeSyscall P solo tid ok) = Step.Result.gap g
      rw [exec]
      simp only [Engine.completeSyscall,Rseq.guardTransition,guard,value,code,Option.isSome_some,↓reduceIte]
      exact gapIte _ _
    obtain ⟨g,step⟩ := shape
    exact (no_gap_after_prefix safe hist live (.reply answers) g step).elim

end ProvableZdr.Gate.Proof.EngineProjectionCases
