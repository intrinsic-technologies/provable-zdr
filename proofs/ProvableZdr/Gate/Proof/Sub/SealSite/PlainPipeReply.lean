import ProvableZdr.Gate.Proof.Sub.SealSite.PlainPipeIssue

namespace ProvableZdr.Gate.Proof.Sub.SealSite.Plain
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts

/-- The catalog retry wrapper runs the scalar handler on the original kernel: the
measured destination is accessible and the post-handler driver sweep is empty. -/
private theorem dispatch_report {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {t en} (found : s.external.task? pid1 = some t) (phase : t.phase = .syscall en)
    (current : s.external.current = some pid1) {raw : RawArguments} {answers cpu r f id}
    (lookup : descriptorFile? s pid1 (raw.arg1.setWidth 32).toNat = some f) (target : f.target = .pipe id)
    (pipe : HandlerWalks.Nsm.PipeFd (raw.arg1.setWidth 32).toNat s.external) (nonzero : raw.arg3 ≠ 0)
    (span : HandlerWalks.ReadSpan raw.arg2.toNat raw.arg3.toNat)
    (dispatch : Syscalls.execute s.external 0 raw answers cpu = .ok r) :
    PipeReadEffect s.external r.kernel id raw.arg2.toNat raw.arg3.toNat (readResult r.outcome) ∧
      ReadStallFrame s.external r.kernel (readResult r.outcome) := by
  let ctx : Context := ⟨s.external,answers,[],none,cpu⟩
  let start := {ctx with failedGrowths := some []}
  have ready := Receive.BssSpaceReady.of_inv inv current
  have storage := HandlerWalks.read_native_storage (c := start) ready found phase (.decode raw) pipe span
  obtain ⟨last,wrapped,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := fun a => growingStacks (Files.Read.execute (.decode a))) rfl dispatch
  obtain ⟨mid,ran,same⟩ := HandlerWalks.first_run_of_no_growth (c := ctx) (fun _ _ _ _ => storage.no_growth) wrapped
  have clean := (storage.ok ran).clean inv.endpoint.noKvm
  rw [release (same ▸ clean),same]
  exact pipeReport_native_issue inv src (ctx := start) rfl ready found (.decode raw) lookup target nonzero span ran

/-- A reply to the pending read preserves the handler's observable result through
the engine return, signal check and context restoration, including a blocked result. -/
theorem pipeReport_reply {h s w u es answers c f id} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 0)
    (nonzero : c.args.arg3 ≠ 0) (atFile : (Edge.mk s (.reply answers) u es).callFile c = some f)
    (target : f.target = .pipe id) (span : HandlerWalks.ReadSpan c.args.arg2.toNat c.args.arg3.toNat) :
    PipeReadEffect s.external u.external id c.args.arg2.toNat c.args.arg3.toNat c.result ∧
      ReadStallFrame s.external u.external c.result := by
  let mi := src.machine
  obtain ⟨r,dispatch,finish⟩ := Proof.Files.pid1_dispatch inv.endpoint.pid1Process step call who
  obtain ⟨ref,pending,num,args,observed⟩ := Attempt.call_reply rfl call
  have typed : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    simpa only [num,args,BitVec.ofNat_toNat,BitVec.setWidth_eq] using dispatch
  have init := (Fields.Pid1.replyHandler_transfer inv mi ref pending (by rw [← num,nr]; decide) typed).1
  obtain ⟨row,phase,selected⟩ := Attempt.ref_task ref
  have parent : KernelData.PendingSyscall s.external pid1 := who ▸ ref
  have targets := KernelFrame.callerTargets mi parent
  have delivery := Proof.Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  rw [nr] at dispatch
  obtain ⟨handled,normal⟩ := Handlers.read delivery mi.sockets targets dispatch
  have done_ := KernelFrame.completion (handled.ready delivery) normal.1 finish
  have stored := done_.stored (mi.childCalls.rseq.of_replied (u := {s with external := r.kernel}) handled.replied)
  have post := (Fields.Pid1.step_reply inv mi step).pid1Process
  obtain ⟨after,hit,_,_,_⟩ := post.task
  obtain ⟨before,prior,keeps⟩ := done_.child.tasks pid1 after hit
  have bytes (a : Nat) : gateByteData u.external a = gateByteData r.kernel a := by
    simp only [gateByteData,hit,prior,Option.bind_eq_bind,Option.bind_some,keeps.1,
      KernelData.space?,stored.spaces,stored.backing]
  have pipes (p : PipeId) : pipeContent u.external p = pipeContent r.kernel p :=
    congrArg (fun k => pipeContent k p) (a₁ := KernelFrame.storage u.external)
      (a₂ := KernelFrame.storage r.kernel) stored.fields
  have lookup : descriptorFile? s pid1 (c.args.arg1.setWidth 32).toNat = some f := by
    simpa only [Edge.callFile,who] using atFile
  have body := dispatch_report inv src (who ▸ row) phase (selected.trans (congrArg some who))
    lookup target (HandlerWalks.pipeFd_of_reply_file ref atFile target) nonzero span dispatch
  have seen : c.result = readResult r.outcome := by
    cases out : r.outcome with
    | returns value => exact Proof.Files.quiet_reply_result call who out (fun _ h => init.quiet.not_pending h) finish
    | blocked =>
      obtain ⟨t,en,found,parked⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst
        ProvableZdr.Gate.Proof.read_parked_phase) parent targets mi.sockets dispatch out
      have unset := Attempt.complete_blocked out (fun t' other => by
        cases Option.some.inj (other.symm.trans found); exact ⟨_,_,parked⟩) finish
      rw [who,unset] at observed; exact observed
    | exits => exact ((HandlerWalks.read_dispatch_copy (HandlerWalks.pipeFd_of_reply_file ref atFile target)
        inv.endpoint.noKvm dispatch).1 out).elim
    | restores x y => exact (normal.1 x y out).elim
    | executes x y => exact (normal.2 x y out).elim
  rw [seen]
  refine ⟨body.1.finish (fun a _ _ => bytes a) (pipes id),?_⟩
  intro parked
  obtain ⟨queues,user⟩ := body.2 parked
  exact ⟨fun p => (pipes p).trans (queues p), fun a => (bytes a).trans (user a)⟩

end ProvableZdr.Gate.Proof.Sub.SealSite.Plain
