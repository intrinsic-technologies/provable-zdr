import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Writes
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
import ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.MemStep
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
import ProvableZdr.Llama2c.Main.Cleanup.ClosePipes
import ProvableZdr.Llama2c.Main.Cleanup.TransformerClose
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerDecisions

/-! # Reply preservation, `PipeRow`, `Observed`, and `replyArmed` for `fclose`

Clean, `fclose`-only specialization of `Setup/ReadCheckpoint/FopenFclose/Replies`:
- `scopedRank_of_interior`: builds `ScopedRank l S c outer k acc y` for any
  interior state of a walked, logged-ranked call (in particular `fcloseTraceSpec`).
- `fclose_pipes`: `PipeRow l y.machine` from `ScopedRank` for `fcloseTraceSpec`.
- `fclose_stepInv`: preserves `Facts l` (`Safe ∧ PipeFrame ∧ KernelFacts`) across
  every step inside `fclose`, including `close` replies and interior `HeapReply`
  (`brk`/`mmap`/`mprotect`/`munmap`) inside `free` while threading `LowPages.header`
  (`mapping? 0x400 ≠ none`) via `FreshAt400` and `hE : a.E = heapEnv l`.
- `fclose_replyArmed`: `armedCount` non-increasing on accepted replies.
- `fclose_observeOther`: `Observed l y.machine d` on non-pipe steps.
-/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseReplies

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory LinuxUserPrelude
open LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.Memory.Regions
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img ProvableZdr.Mallocng ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Musl.Stdio ProvableZdr.Llama2c.Musl.Stdio.Interior
open ProvableZdr.Llama2c.Calls.AllocatorReplies ProvableZdr.Llama2c.Main
open ProvableZdr.Llama2c.Calls
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointCallTrace
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Closures
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Writes
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.Observe
open ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.MemStep

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

/-! ## 1. Common reply and `ScopedRank` helpers -/

private theorem completedSyscall_extract {tid f site cont stack regs answers call task e}
    {x : VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (found : x.machine.external.task? tid = some task)
    (phase : task.phase = .syscall e)
    (hcomp : Ladder.completedSyscall Spec.P x.machine answers = some call) :
    call.number = (e.context.get .rax &&& 0xffffffff).toNat ∧
      call.arguments = Engine.syscallArguments e.context := by
  have hfilt := (quiet.task pend.current found).filters
  unfold Ladder.completedSyscall at hcomp
  rw [pend.current] at hcomp
  simp only [Bind.bind, Option.bind, found, phase, hfilt, List.isEmpty_nil,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
  cases hexec : Syscalls.execute x.machine.external
      (BitVec.ofNat 64 (e.context.get .rax &&& 0xffffffff).toNat)
      (Engine.syscallArguments e.context) answers with
  | error _ => rw [hexec] at hcomp; dsimp only at hcomp; cases hcomp
  | ok eff =>
    rw [hexec] at hcomp; dsimp only at hcomp
    cases hcs : Engine.completeSyscall Spec.P x.machine tid eff with
    | reject | gap _ | brokenInvariant _ => rw [hcs] at hcomp; dsimp only at hcomp; cases hcomp
    | next _ _ =>
      rw [hcs] at hcomp; dsimp only at hcomp
      cases hout : eff.outcome <;>
        simp only [hout, Option.pure_def, Option.some.injEq, reduceCtorEq] at hcomp
      all_goals (subst hcomp; exact ⟨rfl, rfl⟩)

private theorem settled_phase {tid f site cont stack regs answers val dst}
    {x z : VM.State image}
    (pend : PendingCall x tid f site cont stack regs)
    (quiet : CurrentQuiet x.machine.external)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [])
    (ran : ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dst, []⟩)
    (hcur : dst.current = x.machine.external.current)
    (htasks : dst.tasks = x.machine.external.tasks) :
    PhaseChanged dst z.machine.external tid := by
  obtain ⟨task, e, found, phase, _, _, _⟩ := pend.entry
  have execute := ran task e found phase
  have q := quiet.task pend.current found
  have physical := (step_next go).1
  have noRestart := engine_reply_restart pend.current found phase q.filters execute rfl physical
  have rawFound : dst.task? tid = some task := by simpa only [KernelData.task?, htasks] using found
  have actual := engine_reply_returns x.machine tid task task e e answers _ val pend.current found phase q.filters
    execute rfl noRestart (hcur.trans pend.current) rawFound phase q.signals q.notify (q.noRseq.of_tasks htasks).areasKept
  rw [physical] at actual
  have machine := Step.Result.next.inj actual |>.1
  exact ⟨task, .user, rawFound, by simp [Task.heldWait, phase], rfl, by rw [machine]; rfl⟩

private theorem facts_of_phase_user {l : Launch} {s z : KernelState}
    (before : Facts l s) (cur : s.external.current = some l.tid)
    (ph : PhaseChanged s.external z.external l.tid)
    (user : ∃ t, z.external.task? l.tid = some t ∧ t.phase = .user) :
    Facts l z := by
  obtain ⟨safe, pipe, kf⟩ := before
  have src := AllocatorReplies.PhysicalFacts.entry safe pipe kf.toKernelStore cur
  obtain ⟨t, ht, hu⟩ := user
  have after_ := src.phase cur ph ⟨t, ht, .inl hu⟩
  exact ⟨after_.safe, after_.pipe, KernelFacts.phase kf cur ph⟩

private theorem nativeReplies_start_eq {l ds acc} (h : NativeReplies l ds ds acc) : acc = [] := by
  cases h with
  | start => rfl
  | step prior d =>
    have hle := prior.prefix.length_le
    simp only [List.length_append, List.length_singleton] at *
    omega

private theorem nativeReplies_step_inv {l ds prev d acc}
    (hpre : ds <+: prev) (h : NativeReplies l ds (prev ++ [d]) acc) :
    ∃ acc0, NativeReplies l ds prev acc0 ∧ acc = replyAfter acc0 (atPrefix l prev) d := by
  generalize hcur : prev ++ [d] = cur at h
  cases h with
  | start =>
    have hle := hpre.length_le
    have hlen := congrArg List.length hcur
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  | @step now' _ prior d' =>
    have hlen : prev.length = now'.length := by
      have := congrArg List.length hcur
      simp only [List.length_append, List.length_singleton] at this
      omega
    have ⟨hp, hd⟩ := List.append_inj hcur hlen
    cases hd
    subst hp
    exact ⟨_, prior, rfl⟩

private theorem nativeReplies_exists_aux (l : Launch) (ds cur p : List Decision)
    {acc : List (KernelState × Decision)} (h : NativeReplies l ds cur acc) :
    ∃ acc', NativeReplies l ds (cur ++ p) acc' := by
  induction p generalizing cur acc with
  | nil => exact ⟨acc, by simpa using h⟩
  | cons d rest ih =>
    obtain ⟨acc', h'⟩ := ih (cur ++ [d]) (h.step d)
    exact ⟨acc', by simpa [List.append_assoc] using h'⟩

/-- Construct `ScopedRank` at any interior state of a walked, logged-ranked call. -/
theorem scopedRank_of_interior {C : Interior.Closure} {l : Launch} {f : Sym}
    {S : CallsSpec false} {c : S.Ctx} {ds : List Decision} {args : Regs} {t0 : Thread KernelData}
    {x : VM.State image} {outer : List (Frame KernelData)}
    (w : Walked C l ds x outer)
    (contract : SatisfiesCalls image f S)
    (pre : S.pre c args x.machine.external)
    (enter : Thread.enterFn image f args x.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting x) (run0 : Running x l.tid t0)
    (only0 : OnlyTask x.machine l.tid)
    (ranked : GenericRankedReturnLogged l ds x outer S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs) :
    ∀ {now y acc}, AllocatorInterior l instrs ds x outer now y →
      NativeReplies l ds now acc → ∃ k, ScopedRank l S c outer k acc y := by
  intro now y acc inside
  induction inside generalizing acc with
  | entryState _ _ =>
    intro log
    obtain rfl := nativeReplies_start_eq log
    obtain ⟨cost, budget⟩ := contract (S.size c)
    obtain ⟨t', ent', runC⟩ := budget c args x.machine.external (Nat.le_refl _) pre outer
    obtain rfl := Option.some.inj (ent'.symm.trans enter)
    have seg := runC instrs.knows instrs.lifting l.tid run0.current only0 _ ReplyHistory []
    obtain ⟨_, progress, _, start_⟩ := seg
    exact ⟨_, .running ag0 run0 only0 (progress.callSteps cost [] t' start_)⟩
  | @step prev y0 z d prior before go ih =>
    intro log
    obtain ⟨acc0, log0, rfl⟩ := nativeReplies_step_inv (Walked.prefix_of_interior prior) log
    obtain ⟨k0, rank0⟩ := ih log0
    have cfY := w.callFacts prior
    cases d with
    | externalPipeEnd _ => exact (engine_externalPipeEnd_ne_next (step_next go).1).elim
    | schedule chosen =>
      have hrep : replyAfter acc0 (atPrefix l prev) (.schedule chosen) = acc0 := rfl
      rw [hrep]
      cases rank0 with
      | running ag run alone suffix =>
        obtain ⟨task, found, user⟩ := run.user
        by_cases htid : chosen = l.tid
        · subst chosen
          rw [ag.schedule_current run.current found (.inl user)] at go; cases go
          exact ⟨_, .running ag run alone suffix⟩
        · have absent : y0.machine.external.task? chosen = none := by
            cases h : y0.machine.external.task? chosen with
            | none => rfl
            | some _ => exact (htid (alone _ _ h)).elim
          rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
      | pending keeps call every resume =>
        obtain ⟨task, e, found, ph, _, _, _⟩ := call.pending.entry
        by_cases htid : chosen = l.tid
        · subst chosen
          rw [call.agrees.schedule_current call.pending.current found (.inr ⟨e, ph⟩)] at go; cases go
          exact ⟨_, .pending keeps call every resume⟩
        · have absent : y0.machine.external.task? chosen = none := by
            cases h : y0.machine.external.task? chosen with
            | none => rfl
            | some _ => exact (htid (call.alone _ _ h)).elim
          rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | trigger file answers =>
      have hrep : replyAfter acc0 (atPrefix l prev) (.trigger file answers) = acc0 := rfl
      rw [hrep]
      exact ⟨_, ScopedRank.expiryLogged ranked prior log0 rank0 go⟩
    | run input =>
      have hrep : replyAfter acc0 (atPrefix l prev) (.run input) = acc0 := rfl
      rw [hrep]
      cases rank0 with
      | pending _ call _ _ =>
        rcases call.pending.any call.agrees (.run input) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
          first | contradiction | (rw [go] at rej; contradiction)
      | running ag run alone suffix =>
        cases suffix with
        | stop endAt =>
          rcases endAt.returnOrStop with ⟨o, _, ret, _⟩ | ⟨_, rs, exit, _⟩
          · exact (before ⟨input, _, o, rfl, run, ret⟩).elim
          · exact (noExit _ rs exit).elim
        | step inst tail =>
          obtain ⟨z', go', run', ag'⟩ := instrs.run_step inst ag run input
          rcases ag.lone_running instrs run alone inst (.run input) with rej | ⟨bad, _⟩ |
            ⟨_, _, hEq, go'', hr, ha, ho, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
          · rw [go'] at rej; contradiction
          · contradiction
          · cases hEq; rw [go] at go''; cases go''
            exact ⟨_, .running ha hr ho tail⟩
          all_goals contradiction
        | call _ keep inst sys ready every tail =>
          rcases ag.lone_call instrs run alone inst sys (.run input) with rej | ⟨bad, _⟩ |
            ⟨_, _, hEq, go'', ha, ho, phase, regs, pending, number, values⟩ |
            ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
          · rw [go] at rej; contradiction
          · contradiction
          · cases hEq; rw [go] at go''; cases go''
            obtain ⟨task, found, user⟩ := run.user
            have stored := ((ag.tasks l.tid _ run.position).user found user).2.2.2.2.2
            exact ⟨_, .pending keep ⟨ha, pending, number, values, ho, stored ▸ ready, phase⟩ every tail⟩
          all_goals contradiction
    | reply answers =>
      have hrep : replyAfter acc0 (atPrefix l prev) (.reply answers) =
          acc0 ++ ReplyHistory y0.machine (.reply answers) := by
        rw [prior.physical.2]; rfl
      rw [hrep]
      obtain ⟨_, uZ, runZ, onlyZ, agZ, _, stepsZ⟩ := rankReply rank0 go
      exact ⟨_, .running agZ runZ onlyZ stepsZ⟩
    | resume u a =>
      have reject := engine_resume_notBlocked (s := y0.machine) (p := Machine.Profile.platform) u a (by
        intro task' looked e wait blocked
        cases rank0 with
        | running _ run alone _ =>
          obtain ⟨task, found, user⟩ := run.user
          obtain rfl := alone u task' looked
          rw [found] at looked; cases looked; rw [user] at blocked; contradiction
        | pending _ call _ _ =>
          obtain ⟨task, _, found, ph, _, _, _⟩ := call.pending.entry
          obtain rfl := call.alone u task' looked
          rw [found] at looked; cases looked; rw [ph] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | reapExternal pid =>
      rw [vm_reject (engine_reap_noExternalZombie pid cfY.zombies)] at go; contradiction
    | network id ev =>
      rw [vm_reject (engine_network_absent id ev (cfY.socketAbsent id))] at go; contradiction

/-! ## 2. `close` reply step (`CloseOutcome` on regular-file fd `≥ 3`) -/

private theorem closeOutcome_changeArgs {k dst : KernelData} {a a' : RawArguments}
    (h1 : a'.arg1 = a.arg1) (eff : CloseOutcome k a 0 dst) :
    CloseOutcome k a' 0 dst := by
  generalize hval : (0 : BitVec 64) = val at eff
  cases eff with
  | badf => contradiction
  | @closed task table entry htask htable hslot hfile hgap =>
    rw [← h1] at hslot hgap ⊢
    exact .closed htask htable hslot hfile hgap

private theorem closeRawFields {k dst args inode} (out : CloseOutcome k args 0 dst) (nk : NoKvm k)
    (file : DescriptorIs k (args.arg1.setWidth 32).toNat (.file inode)) :
    dst.sockets = k.sockets ∧ dst.notifyingChild = k.notifyingChild ∧
    dst.fsContexts = k.fsContexts ∧ dst.hostFacts = k.hostFacts ∧ dst.ttys = k.ttys := by
  obtain ⟨table, slot, f, selected, descriptor, opened, target⟩ := file
  cases out with
  | @closed task tab e taskAt tabAt atFd _ _ =>
    obtain rfl := Option.some.inj (tabAt.symm.trans selected)
    obtain rfl := Option.some.inj (atFd.symm.trans descriptor)
    let mid := k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat)
    have safe : NoKvm mid := ⟨nk.files, nk.vms⟩
    have seen : mid.openFiles.openFiles.get? e.openFileId = some f := opened
    by_cases held : mid.openFileHeld e.openFileId = true
    · simp only [closeKernel, show k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl, held, ite_true]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [closeKernel, show k.modifyFileTable task.fileTable (·.erase (args.arg1.setWidth 32).toNat) = mid from rfl, held]
      change (releasedFileResources mid e.openFileId).sockets = _ ∧ _
      simp only [releasedFileResources, releaseDriver_noKvm safe e.openFileId, seen, target, OpenTarget.testPipe]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Preserve `Facts` across raw `CloseOutcome` on a regular-file fd `≥ 3`. -/
private theorem facts_closeOutcome {l : Launch} {s : KernelState} {args : RawArguments} {dst : KernelData}
    {inode : FileId}
    (before : Facts l s) (cur : s.external.current = some l.tid)
    (hge3 : 3 ≤ (args.arg1.setWidth 32).toNat)
    (file : DescriptorIs s.external (args.arg1.setWidth 32).toNat (.file inode))
    (out : CloseOutcome s.external args 0 dst) :
    Facts l { s with external := dst } ∧ HeapMemStep s.external dst := by
  obtain ⟨safe, pipe, kf⟩ := before
  have nk := kf.noKvm
  obtain ⟨hcur, htasks, hspaces, hbacking⟩ := out.kept nk
  obtain ⟨hsocks, hnotify, hfsCtx, hhost, httys⟩ := closeRawFields out nk file
  obtain ⟨hprocs, hfs, _⟩ := close_outcome_resources nk out
  have hdesc := Cleanup.Close.descriptions nk file out
  have hselTask : dst.currentTask? = s.external.currentTask? := by
    unfold KernelData.currentTask? KernelData.task?; rw [hcur, htasks]
  have hmem : SameMem s.external dst := ⟨by
    unfold KernelData.currentSpace? KernelData.space?; rw [hselTask, hspaces], hbacking, hfs⟩
  have hsys0 : HeapSys s.external :=
    ⟨⟨kf.quiet.current, kf.noKvm, kf.noHandler⟩, kf.space, ⟨kf.allocatedFiles, kf.allocatedMappings⟩,
      kf.filesApart, kf.process⟩
  obtain ⟨hready, hprocEq, _⟩ := Cleanup.Close.afterClose out hsys0.ready
  have hsys := hmem.heapSys hsys0 hready hprocEq
  have hquiet : Quiet dst := kf.quiet.of_tasks htasks
  have hfsCtxEq : dst.currentFsContext? = s.external.currentFsContext? := by
    unfold KernelData.currentFsContext? KernelData.fsContext?; rw [hselTask, hfsCtx]
  have htableErased : dst.currentFileTable? = s.external.currentFileTable?.map (·.erase (args.arg1.setWidth 32).toNat) :=
    Musl.Stdio.Close.erased (Musl.Stdio.Close.readyOfFile file nk) out
  have hdescriptor (t : KernelState) (fd : Nat) :
      descriptorFile? t l.tid fd = (descriptionId? t l.tid fd).bind t.external.openFiles.openFiles.get? := by
    unfold descriptorFile? descriptionId?
    cases t.external.task? l.tid with
    | none => rfl
    | some u =>
      simp only [Option.bind_some, Option.bind_eq_bind]
      cases t.external.fileTable? u.fileTable with
      | none => rfl
      | some tab =>
        simp only [Option.bind_some]
        cases tab.descriptors.get? fd <;> rfl
  have hafterId (fd : Nat) :
      descriptionId? { s with external := dst } l.tid fd =
        if (args.arg1.setWidth 32).toNat = fd then none else descriptionId? s l.tid fd := by
    have hsel {t : KernelState} (hc : t.external.current = some l.tid) :
        descriptionId? t l.tid fd = (t.external.currentFileTable?.bind fun tab =>
          (tab.descriptors.get? fd).bind fun e => some e.openFileId) := by
      simp only [descriptionId?, KernelData.currentFileTable?, KernelData.currentTask?, hc, Option.bind_some]
      cases t.external.task? l.tid <;> rfl
    rw [hsel (hcur.trans cur), hsel cur, htableErased]
    cases s.external.currentFileTable? with
    | none => split <;> rfl
    | some table =>
      simp only [Option.map_some, Option.bind_some]
      change (((table.descriptors.erase _).get? fd).bind (fun e => some e.openFileId)) = _
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase, Std.compare_eq_iff_eq]
      split <;> rfl
  have hfdLt3 {d : Nat} (hlt : d < 3) {p : PipeId} {f : OpenFile}
      (hold : descriptorFile? s l.tid d = some f) (hp : f.target = .pipe p) :
      descriptorFile? { s with external := dst } l.tid d = some f ∧
      descriptionId? { s with external := dst } l.tid d = descriptionId? s l.tid d ∧
      dst.pipe? p = s.external.pipe? p := by
    have hne : (args.arg1.setWidth 32).toNat ≠ d := by omega
    have hid : descriptionId? { s with external := dst } l.tid d = descriptionId? s l.tid d := by
      rw [hafterId, ite_eq_right hne]
    rw [hdescriptor] at hold
    obtain ⟨id, chosen, found⟩ := Option.bind_eq_some_iff.mp hold
    refine ⟨?_, hid, hdesc.queue id f p found hp⟩
    rw [hdescriptor, hid, chosen, Option.bind_some]
    exact hdesc.pipe id f p found hp
  have h0 := hfdLt3 (by decide) pipe.stdin rfl
  have h1 := hfdLt3 (by decide) pipe.stdout rfl
  have h2 := hfdLt3 (by decide) pipe.stderr rfl
  have hpipe : PipeFrame l { s with external := dst } := by
    refine ⟨h0.1, h1.1, h2.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact h0.2.1.trans (pipe.identities 0 (by decide))
      · exact h1.2.1.trans (pipe.identities 1 (by decide))
      · exact h2.2.1.trans (pipe.identities 2 (by decide))
    · rw [h0.2.2]; exact pipe.source
    · rw [hdesc.writer]; exact pipe.closed
    · rw [h1.2.2]; exact pipe.sink
    · rw [hdesc.reader]; exact pipe.reader
  have hsafe : Safe l.initial { s with external := dst } l.tid l.ports := by
    refine ⟨?_, ⟨hfs.trans safe.files.1, fun p hp off hoff => by rw [hbacking]; exact safe.files.2 p hp off hoff⟩,
      ?_, ?_, ?_, ?_⟩
    · intro tid' u hu
      have hu' : s.external.task? tid' = some u := by unfold KernelData.task? at hu ⊢; rwa [htasks] at hu
      exact safe.completions tid' u hu'
    · intro d g hg
      change descriptorFile? { s with external := dst } l.tid d = some g at hg
      rw [hdescriptor, hafterId] at hg
      split at hg
      · contradiction
      · obtain ⟨id, chosen, found⟩ := Option.bind_eq_some_iff.mp hg
        obtain ⟨f, hfOld, hkeep⟩ := hdesc.before id g found
        have hdescOld : descriptorFile? s l.tid d = some f := by
          rw [hdescriptor, chosen]; exact hfOld
        have hold := safe.opened d f hdescOld
        have hstatic : (∃ p, f.target = .pipe p) ∨ (∃ i, f.target = .file i) := by
          rcases hold with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hf1 | hf2, _⟩
          · exact .inl ⟨_, hp⟩
          · exact .inl ⟨_, hp⟩
          · exact .inr ⟨_, hf1⟩
          · exact .inr ⟨_, hf2⟩
        rw [hkeep hstatic]; exact hold
    · intro t sp ht hsp
      have ht' : s.external.task? l.tid = some t := by unfold KernelData.task? at ht ⊢; rwa [htasks] at ht
      have hsp' : s.external.space? t.space = some sp := by unfold KernelData.space? at hsp ⊢; rwa [hspaces] at hsp
      exact safe.mapped t sp ht' hsp'
    · intro t; unfold ttyWritten KernelData.tty?; rw [httys]; exact safe.ttys t
    · unfold pipeBytes; rw [h1.2.2]; exact safe.bounded
  have htimers : ReachableTimersQuiet { s with external := dst } l.tid := by
    intro d g st dl hg htg
    rcases hsafe.opened d g hg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h | h, _⟩ <;> rw [htg] at h <;> cases h
  have hkf : KernelFacts l { s with external := dst } := by
    refine ⟨⟨hsys.ready.kvm, hsys.ready.noHandler, hsys.space, hsys.process,
        hsys.allocated.1, hsys.allocated.2, hsys.files⟩,
      Nat.le_trans (CloseOutcome.armedCount nk out) kf.armedBound,
      htimers, ?_, kf.dataLimit.of_currentProcess hprocEq, ?_, ?_, hfs.trans kf.fileSystem,
      ?_, ?_, ?_, ?_, hquiet⟩
    · intro task hit; apply kf.taskProcess task; unfold KernelData.task? at hit ⊢; rwa [htasks] at hit
    · change ∃ group limit, dst.currentProcess? = some group ∧ _; rw [hprocEq]; exact kf.nofileLimit
    · change ∃ ctx, dst.currentFsContext? = some ctx; rw [hfsCtxEq]; exact kf.fsContext
    · change dst.hostFacts.fileIdentitiesMapped = _; rw [hhost]; exact kf.idsMapped
    · intro id; change dst.socket? id = none; unfold KernelData.socket?; rw [hsocks]; exact kf.socketAbsent id
    · obtain ⟨task, group, one, status, signal⟩ := kf.staged
      refine ⟨task, group, ⟨?_, ?_, ?_, one.robust, one.outsideInit, ?_, one.modeled, one.external,
        hnotify.trans one.notifying, one.zombies.of_processes hprocs⟩, status, signal⟩
      · change dst.tasks.get? l.tid = _; rw [htasks]; exact one.found
      · change dst.processes.get? task.process = _; rw [hprocs]; exact one.group
      · change dst.tasks.toList = _; rw [htasks]; exact one.alone
      · unfold KernelData.childrenOf; rw [hprocs]; exact one.children
    · change LaunchState.LowPages (Memory.space dst); rw [hmem.mspace]; exact kf.low
  exact ⟨⟨hsafe, hpipe, hkf⟩, HeapMemStep.of_space_eq hmem.mspace (by rw [hbacking]; exact Nat.le_refl _)⟩

theorem closeReply_facts {l : Launch} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {y z : VM.State image}
    {answers : List Syscalls.Answer} {arg0 : RawArguments} {k0 : KernelData}
    {inode : FileId} {u : Thread KernelData}
    (pend : PendingCall y l.tid f site cont stack regs)
    (facts : Facts l y.machine)
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [])
    (runZ : Running z l.tid u)
    (comp : CallRecord.Completed l.tid 3 arg0.arg1 0 (y.machine, .reply answers))
    (hge3 : 3 ≤ (arg0.arg1.setWidth 32).toNat)
    (file : DescriptorIs y.machine.external (arg0.arg1.setWidth 32).toNat (.file inode))
    (eff0 : CloseOutcome y.machine.external arg0 0 k0) :
    Facts l z.machine ∧ HeapMemStep y.machine.external z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, _, hnum3, harg1, _⟩ := comp
  cases heqAns
  have quietY : CurrentQuiet y.machine.external := facts.2.2.quiet.current
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend quietY found0 phase0 hcomp
  have hCloseNum : (e0.context.get .rax &&& 0xffffffff) = Close.number := by
    apply BitVec.eq_of_toNat_eq; simpa [Close.number] using hnum.symm.trans hnum3
  have harg1Eq : (Engine.syscallArguments e0.context).arg1 = arg0.arg1 :=
    (congrArg RawArguments.arg1 hargs).symm.trans harg1
  have effCall : CloseOutcome y.machine.external (Engine.syscallArguments e0.context) 0 k0 :=
    closeOutcome_changeArgs harg1Eq eff0
  have hpkt := Close.packet effCall facts.2.2.noKvm answers profileCpu
  have hrun : Syscalls.execute y.machine.external Close.number (Engine.syscallArguments e0.context)
      answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    cases answers with
    | nil =>
      have hrej := pend.reply_input (K := instrs.knows) quietY
        (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
      rw [go] at hrej; contradiction
    | cons item rest =>
      cases item with
      | value n =>
        cases n with
        | zero =>
          cases rest with
          | nil => simpa only [↓reduceIte] using hpkt
          | cons _ _ =>
            have hrej := pend.reply_input (K := instrs.knows) quietY
              (by rw [← hnum0, hCloseNum, ← hargs0]; simpa only [List.cons_ne_nil, ↓reduceIte] using hpkt)
            rw [go] at hrej; contradiction
        | succ _ =>
          have hrej := pend.reply_input (K := instrs.knows) quietY
            (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
          rw [go] at hrej; contradiction
      | _ =>
        have hrej := pend.reply_input (K := instrs.knows) quietY
          (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
        rw [go] at hrej; contradiction
  have hranAll : ∀ t e, y.machine.external.task? l.tid = some t → t.phase = .syscall e →
      Syscalls.execute y.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    intro t e ht hp
    obtain rfl := Option.some.inj (ht.symm.trans found0)
    cases hp.symm.trans phase0
    rw [hCloseNum]; exact hrun
  obtain ⟨hcurK0, htasksK0, _, _⟩ := eff0.kept facts.2.2.noKvm
  have ⟨hmidFacts, hmidMs⟩ := facts_closeOutcome facts pend.current hge3 file eff0
  have ph := settled_phase pend quietY go hranAll hcurK0 htasksK0
  have hcurMid : k0.current = some l.tid := hcurK0.trans pend.current
  exact ⟨facts_of_phase_user hmidFacts hcurMid ph runZ.user,
    hmidMs.trans (HeapMemStep.of_phase hcurMid ph)⟩

/-! ## 3. Lightweight `LiteFacts` + `complete_prefix_memStep` for `LowPages.header` -/

private structure LiteFacts (s : KernelState) : Prop where
  ordered : Basic.Space.RegionsOk (Memory.space s.external)
  noKvm : NoKvm s.external
  quiet : Quiet s.external

/-- `HeapMemStep` strengthened with `noNewUnbacked`: none of `brk`/`mmap`/
    `mprotect`/`munmap` (or space-preserving steps) ever introduces a new
    mapping with `backing = none`. Together with `HeapMemStep.newFresh`, this
    shows page `0x400` cannot be unmapped and later regain its entry mapping
    without even knowing `mp₀.backing ≠ none` at entry. -/
private structure StrongMemStep (k dest : KernelData) : Prop extends HeapMemStep k dest where
  noNewUnbacked : ∀ page mp, (Memory.space dest).mapping? page = some mp → mp.backing = none →
    ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none

private theorem StrongMemStep.refl (k : KernelData) : StrongMemStep k k :=
  ⟨.refl k, fun _ mp hm hb => ⟨mp, hm, hb⟩⟩

private theorem StrongMemStep.trans {a b c : KernelData}
    (ab : StrongMemStep a b) (bc : StrongMemStep b c) : StrongMemStep a c :=
  ⟨ab.toHeapMemStep.trans bc.toHeapMemStep, fun page mp hm hb => by
    obtain ⟨mid, hm', hb'⟩ := bc.noNewUnbacked page mp hm hb
    exact ab.noNewUnbacked page mid hm' hb'⟩

private theorem StrongMemStep.of_space_eq {k dest : KernelData}
    (sp : Memory.space dest = Memory.space k) (np : k.backing.nextPage ≤ dest.backing.nextPage) :
    StrongMemStep k dest :=
  ⟨.of_space_eq sp np, fun _ mp hm hb => ⟨mp, sp ▸ hm, hb⟩⟩

private theorem StrongMemStep.of_phase {k dest : KernelData} {tid : Tid}
    (cur : k.current = some tid) (ph : PhaseChanged k dest tid) : StrongMemStep k dest := by
  have mem := ph.memory cur
  have sp : Memory.space dest = Memory.space k := congrArg (·.getD {}) mem.1
  exact .of_space_eq sp (Nat.le_of_eq (congrArg BackingStore.nextPage mem.2).symm)

private theorem noNewUnbacked_split {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) :
    ∀ page mp, (Memory.space (k.modifySpace task.space (·.splitRange first n))).mapping? page = some mp →
      mp.backing = none → ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have fr := Basic.Space.splitRange cur found first n ok.2
  intro page mp hm hb
  have at_ : (Memory.space (k.modifySpace task.space (·.splitRange first n))).mappingAt? (page * 4096) = some mp := by
    simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using hm
  have old := (fr.mappings (page * 4096) trivial).symm.trans at_
  exact ⟨mp, by simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using old, hb⟩

private theorem noNewUnbacked_unmap {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) :
    ∀ page mp, (Memory.space (k.unmapPages task.space first n)).mapping? page = some mp →
      mp.backing = none → ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.unmapPages task.space first n) = sp.unmapPages first n :=
    (Basic.Space.space_modify cur found _).1
  intro page mp hm hb
  rw [dst, ← get?_mappings, unmapPages_mapping sp first n page ok.1 ok.2] at hm
  split at hm
  · exact ⟨mp, src.symm ▸ (get?_mappings sp page).symm.trans hm, hb⟩
  · contradiction

private theorem noNewUnbacked_fresh {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) (perm : AddressSpace.Permissions) :
    ∀ page mp, (Memory.space (k.mapFreshPages task.space first n perm .privateAnonymous false)).mapping? page = some mp →
      mp.backing = none → ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.mapFreshPages task.space first n perm .privateAnonymous false) =
      sp.mapPages first k.backing.nextPage n perm .privateAnonymous false :=
    Basic.Space.fresh_space_eq cur found first n perm
  intro page mp hm hb
  rw [dst, ← get?_mappings, mapPages_mapping sp first k.backing.nextPage n perm .privateAnonymous page ok.1 ok.2 false] at hm
  split at hm
  · cases Option.some.inj hm; cases hb
  · exact ⟨mp, src.symm ▸ (get?_mappings sp page).symm.trans hm, hb⟩

private theorem noNewUnbacked_protect {k : KernelData} {task : Task} {sp : AddressSpace}
    (cur : k.currentTask? = some task) (found : k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk sp) (first n : Nat) (perm : AddressSpace.Permissions) :
    ∀ page mp, (Memory.space (k.modifySpace task.space (·.protectPages first n perm))).mapping? page = some mp →
      mp.backing = none → ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none := by
  have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, found]
  have dst : Memory.space (k.modifySpace task.space (·.protectPages first n perm)) =
      sp.protectPages first n perm := (Basic.Space.space_modify cur found _).1
  have rel := fun q => (Basic.Space.Regions.protectPages sp first n perm ok.2 q).2
  intro page mp hm hb
  rw [dst] at hm
  rcases rel page with eq | eq
  · exact ⟨mp, src.symm ▸ eq.symm.trans hm, hb⟩
  · rw [eq] at hm
    obtain ⟨old, hold, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨old, src.symm ▸ hold, hb⟩

private inductive BrkEdits' (sid : AddressSpaceId) : KernelData → KernelData → Prop where
  | same (k) : BrkEdits' sid k k
  | split (k a n) : BrkEdits' sid k (k.modifySpace sid (·.splitRange a n))
  | shrink (k a n) : BrkEdits' sid k (k.unmapPages sid a n)
  | grow (k a n) : BrkEdits' sid k (k.mapFreshPages sid a n ⟨true, true, false⟩)
  | setBreak (k br) : BrkEdits' sid k (k.modifySpace sid fun sp => { sp with programBreak := br })
  | trans {a b c} : BrkEdits' sid a b → BrkEdits' sid b c → BrkEdits' sid a c

private theorem BrkEdits'.memOnly {sid a b} (h : BrkEdits' sid a b) : MemoryOnly a b := by
  induction h with
  | trans _ _ ha hb => exact ha.trans hb
  | _ => rfl

private theorem BrkEdits'.noNewUnbacked {task k out} (path : BrkEdits' task.space k out)
    (cur : k.currentTask? = some task) (present : ∃ sp, k.space? task.space = some sp)
    (ok : Basic.Space.RegionsOk (Memory.space k)) :
    (∀ page mp, (Memory.space out).mapping? page = some mp → mp.backing = none →
      ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none) ∧
    out.currentTask? = some task ∧ (∃ sp, out.space? task.space = some sp) ∧
    Basic.Space.RegionsOk (Memory.space out) := by
  induction path with
  | same => exact ⟨fun _ mp hm hb => ⟨mp, hm, hb⟩, cur, present, ok⟩
  | trans _ _ ab bc =>
    obtain ⟨u1, cur1, pres1, ok1⟩ := ab cur present ok
    obtain ⟨u2, cur2, pres2, ok2⟩ := bc cur1 pres1 ok1
    exact ⟨fun p mp hm hb => let ⟨mid, hm', hb'⟩ := u2 p mp hm hb; u1 p mid hm' hb', cur2, pres2, ok2⟩
  | split k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have dst := (Basic.Space.space_modify cur sel (·.splitRange a n)).1
    exact ⟨noNewUnbacked_split cur sel okSp a n, cur, ⟨_, Musl.Mman.modify_space_some sel _⟩, dst.symm ▸ okSp.splitRange a n⟩
  | shrink k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have dst : Memory.space (k.unmapPages task.space a n) = sp.unmapPages a n := (Basic.Space.space_modify cur sel _).1
    exact ⟨noNewUnbacked_unmap cur sel okSp a n, cur, ⟨_, Musl.Mman.modify_space_some sel _⟩,
      dst.symm ▸ ⟨unmapPages_regions_positive sp a n okSp.1 okSp.2, unmapPages_regions_ordered sp a n okSp.1 okSp.2⟩⟩
  | grow k a n =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have sel' := (Musl.InitTls.mapFresh_current cur sel a n (⟨true, true, false⟩ : AddressSpace.Permissions)).1
    have cur' : (k.mapFreshPages task.space a n ⟨true, true, false⟩).currentTask? = some task := cur
    have dst := Basic.Space.fresh_space_eq cur sel a n ⟨true, true, false⟩
    exact ⟨noNewUnbacked_fresh cur sel okSp a n ⟨true, true, false⟩, cur',
      ⟨_, by simpa only [KernelData.currentSpace?, cur', Option.bind_some] using sel'⟩,
      dst.symm ▸ ⟨mapPages_regions_positive sp a _ n _ _ okSp.1 okSp.2, mapPages_regions_ordered sp a _ n _ _ okSp.1 okSp.2⟩⟩
  | setBreak k br =>
    obtain ⟨sp, sel⟩ := present
    have okSp : Basic.Space.RegionsOk sp := by simpa [Memory.space, KernelData.currentSpace?, cur, sel] using ok
    have src : Memory.space k = sp := by simp [Memory.space, KernelData.currentSpace?, cur, sel]
    have dst : Memory.space (k.modifySpace task.space fun sp => { sp with programBreak := br }) =
        { sp with programBreak := br } := (Basic.Space.space_modify cur sel _).1
    exact ⟨fun _ mp hm hb => ⟨mp, by rw [dst] at hm; exact src.symm ▸ hm, hb⟩, cur,
      ⟨_, Musl.Mman.modify_space_some sel _⟩, dst.symm ▸ okSp⟩

private def BrkFollows' {α} (sid : AddressSpaceId) (body : SysM α) : Prop :=
  ∀ ctx v out, body.run ctx = .ok (v, out) → BrkEdits' sid ctx.kernel out.kernel ∧ out.events = ctx.events

private theorem brkBind' {α β sid} {op : SysM α} {fn : α → SysM β}
    (first : BrkFollows' sid op) (rest : ∀ v, BrkFollows' sid (fn v)) : BrkFollows' sid (op >>= fn) := by
  intro ctx value out ran
  rw [StateT.run_bind] at ran
  cases read : op.run ctx with
  | error e => rw [read] at ran; contradiction
  | ok pair =>
    obtain ⟨v, m⟩ := pair
    rw [read] at ran
    obtain ⟨p, one⟩ := first _ _ _ read
    obtain ⟨q, two⟩ := rest _ _ _ _ ran
    exact ⟨.trans p q, two.trans one⟩

private theorem brkPure' {α sid} (v : α) : BrkFollows' sid (pure v) := fun _ _ _ ran => by cases ran; exact ⟨.same _, rfl⟩
private theorem brkThrow' {α sid} (e : Stop) : BrkFollows' sid (throw e : SysM α) := fun _ _ _ ran => by cases ran
private theorem brkGet' {sid} : BrkFollows' sid (get : SysM Context) := fun _ _ _ ran => by cases ran; exact ⟨.same _, rfl⟩
private theorem brkAnswer' {sid} : BrkFollows' sid readAnswer := by
  intro ctx _ _ ran; cases ctx; rename_i a _ _ _; cases a <;> cases ran; exact ⟨.same _, rfl⟩
private theorem brkMod' {sid} (f : KernelData → KernelData) (valid : ∀ k, BrkEdits' sid k (f k)) :
    BrkFollows' sid (modifyKernel f) := fun _ _ _ ran => by cases ran; exact ⟨valid _, rfl⟩
private theorem brkIf' {α sid} (p : Prop) [Decidable p] {a b : SysM α}
    (ha : BrkFollows' sid a) (hb : BrkFollows' sid b) : BrkFollows' sid (if p then a else b) := by
  split <;> assumption

private theorem brkTask' {α} {body : Task → SysM α} (path : ∀ t, BrkFollows' t.space (body t))
    {ctx t v out} (cur : ctx.kernel.currentTask? = some t)
    (ran : (getCurrentTask >>= body).run ctx = .ok (v, out)) :
    BrkEdits' t.space ctx.kernel out.kernel ∧ out.events = ctx.events := by
  have read : getCurrentTask.run ctx = .ok (t, ctx) := by
    simp [getCurrentTask, StateT.run_bind, StateT.run_get, cur]; rfl
  rw [StateT.run_bind, read] at ran
  exact path t _ _ _ ran

set_option maxHeartbeats 2600000 in
private theorem brkEditsPath' {ctx t v out} (a : Brk.Arguments) (cur : ctx.kernel.currentTask? = some t)
    (ran : (Brk.execute a).run ctx = .ok (v, out)) :
    BrkEdits' t.space ctx.kernel out.kernel ∧ out.events = ctx.events := by
  unfold Brk.execute at ran
  apply brkTask' (ctx := ctx) (v := v) (out := out) _ cur ran
  intro task
  unfold getAddressSpace getProcess
  unfold_brk_data_checks
  repeat' first
   | apply brkIf'
   | exact brkGet'
   | exact brkAnswer'
   | apply brkPure'
   | apply brkThrow'
   | exact brkMod' _ (fun _ => .split ..)
   | exact brkMod' _ (fun _ => .shrink ..)
   | exact brkMod' _ (fun _ => .grow ..)
   | exact brkMod' _ (fun _ => .setBreak ..)
   | (apply brkBind'; rotate_left; intro; rotate_left)
   | dsimp (config := { failIfUnchanged := true }) only
   | split

private theorem brkNoNewUnbacked {k dest : KernelData} {task sp raw answers cpu val}
    (cur : k.currentTask? = some task) (sel : k.currentSpace? = some sp) (clean : NoKvm k)
    (ok : Basic.Space.RegionsOk (Memory.space k))
    (ran : Syscalls.execute k Brk.number raw answers cpu = .ok ⟨.returns val, dest, []⟩) :
    ∀ page mp, (Memory.space dest).mapping? page = some mp → mp.backing = none →
      ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none := by
  let body := Brk.execute ⟨raw.arg1⟩
  let ctx : Context := ⟨k, answers, [], none, cpu⟩
  change runOutcome k answers (withDriverReleaseOnReturn (Outcome.returns <$> body)) cpu = _ at ran
  cases h : body.run ctx with
  | error e =>
    have bad : (Outcome.returns <$> body).run ctx = .error e := by rw [StateT.run_map, h]; rfl
    rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction
  | ok pair =>
    obtain ⟨v, ⟨next, left, ev, growths, cpu'⟩⟩ := pair
    obtain ⟨path, events⟩ := brkEditsPath' _ (ctx := ctx) cur h
    change ev = [] at events; subst ev
    have found : k.space? task.space = some sp := by simpa only [KernelData.currentSpace?, cur, Option.bind_some] using sel
    obtain ⟨unb, present, _, _⟩ := path.noNewUnbacked cur ⟨_, found⟩ ok
    have good : (Outcome.returns <$> body).run ctx = .ok (.returns v, ⟨next, left, [], growths, cpu'⟩) := by
      rw [StateT.run_map, h]; rfl
    rcases runOutcome_release_every
        (fun _ u => ∀ page mp, (Memory.space u).mapping? page = some mp → mp.backing = none →
          ∃ old, (Memory.space k).mapping? page = some old ∧ old.backing = none)
        unb good (path.memOnly.noKvm clean).allKvmReferenced (by rw [present]; rfl) with
      ⟨_, bad⟩ | ⟨_, _, post, eq⟩
    · rw [ran] at bad; contradiction
    · rw [ran] at eq; cases eq; exact post

private theorem liteFacts_heapReply {l : Launch} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {x y : VM.State image}
    {answers : List Syscalls.Answer} {u : Thread KernelData} {sel : Option Tid}
    (ag : Agrees instrs.lifting x) (pend : PendingCall x l.tid f site cont stack regs)
    (lite : LiteFacts x.machine)
    (reply : HeapReply sel (x.machine, .reply answers))
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y [])
    (runY : Running y l.tid u) :
    LiteFacts y.machine ∧ StrongMemStep x.machine.external y.machine.external := by
  obtain ⟨task, sp, curTask, curSp⟩ := pending_space ag pend
  obtain ⟨saved, sys, found, pending, _⟩ := pend.entry
  have finish {num check val dest}
      (replied : Musl.CallReplied x.machine (.reply answers) num check val dest)
      (transfer : ∀ raw, check raw →
        Syscalls.execute x.machine.external num raw answers profileCpu = .ok ⟨.returns val, dest, []⟩ →
        MemoryOnly x.machine.external dest ∧
        Basic.Space.RegionsOk (Memory.space dest) ∧
        StrongMemStep x.machine.external dest) :
      LiteFacts y.machine ∧ StrongMemStep x.machine.external y.machine.external := by
    obtain ⟨raw, ok, execute⟩ := raw_of_record pend replied
    obtain ⟨mem, okDest, ms⟩ := transfer raw ok (execute saved sys found pending).2
    obtain ⟨_, _, phase⟩ := settled_memory pend go runY lite.quiet.current (fun t e h p => (execute t e h p).1) mem
    have curDest : dest.current = some l.tid := mem.fields.1.trans pend.current
    have spEq : Memory.space y.machine.external = Memory.space dest :=
      congrArg (·.getD {}) (phase.memory curDest).1
    have nkDest : NoKvm dest := mem.noKvm lite.noKvm
    have qDest : Quiet dest := lite.quiet.of_tasks mem.fields.2.1
    have msFinal : StrongMemStep x.machine.external y.machine.external :=
      ms.trans (StrongMemStep.of_phase curDest phase)
    obtain ⟨task', ph', found', _, _, hz⟩ := phase
    refine ⟨⟨spEq.symm ▸ okDest, ?_, ?_⟩, msFinal⟩
    · rw [hz]; exact ⟨nkDest.files, nkDest.vms⟩
    · rw [hz]; exact qDest.setTask l.tid ((qDest l.tid task' found').withPhase ph')
  have hfoundSp : x.machine.external.space? task.space = some sp := by
    simpa only [KernelData.currentSpace?, curTask, Option.bind_some] using curSp
  have hsrcSp : Memory.space x.machine.external = sp := by simp [Memory.space, curSp]
  have hokSp : Basic.Space.RegionsOk sp := hsrcSp ▸ lite.ordered
  obtain ⟨v, k, b | m | p | u_⟩ := reply.returnedAtSite
  · exact finish b fun _ _ ran =>
      let ⟨ms, hokD⟩ := brkMemStep curTask curSp lite.noKvm lite.ordered ran
      let unb := brkNoNewUnbacked curTask curSp lite.noKvm lite.ordered ran
      ⟨brkFrame curTask lite.noKvm ran, hokD, ⟨ms, unb⟩⟩
  · exact finish m fun _ args ran => by
      have ms := mmapMemStep curTask curSp lite.noKvm args lite.ordered ran
      have ⟨hokD, unb⟩ : Basic.Space.RegionsOk (Memory.space k) ∧
          (∀ page mp, (Memory.space k).mapping? page = some mp → mp.backing = none →
            ∃ old, (Memory.space x.machine.external).mapping? page = some old ∧ old.backing = none) := by
        rcases Basic.Space.mmapAnon_every x.machine.external task sp _ answers profileCpu curTask curSp lite.noKvm args.2.1 with
          ⟨_, bad⟩ | ⟨ch, done_⟩
        · rw [ran] at bad; contradiction
        rw [ran] at done_; cases done_
        obtain ⟨_, _, sharing, down⟩ := Basic.Space.anon_flags args.2.1
        unfold Mmap.effect; split
        · exact ⟨lite.ordered, fun _ mp hm hb => ⟨mp, hm, hb⟩⟩
        cases ch with
        | failed _ _ =>
          simp only [Mmap.Choice.resolve, Effect.returning]; split
          · exact ⟨(Basic.Space.space_modify curTask hfoundSp _).1.symm ▸ hokSp.splitRange _ _,
              noNewUnbacked_split curTask hfoundSp hokSp _ _⟩
          · exact ⟨lite.ordered, fun _ mp hm hb => ⟨mp, hm, hb⟩⟩
        | failedAfterUnmap _ _ _ =>
          simp only [Mmap.Choice.resolve]; split
          · exact ⟨lite.ordered, fun _ mp hm hb => ⟨mp, hm, hb⟩⟩
          · exact ⟨(Basic.Space.space_modify curTask hfoundSp _).1.symm ▸
              ⟨unmapPages_regions_positive sp _ _ hokSp.1 hokSp.2, unmapPages_regions_ordered sp _ _ hokSp.1 hokSp.2⟩,
              noNewUnbacked_unmap curTask hfoundSp hokSp _ _⟩
        | allocated addr =>
          simp only [Mmap.Choice.resolve]; split
          · exact ⟨lite.ordered, fun _ mp hm hb => ⟨mp, hm, hb⟩⟩
          · simp only [Mmap.install, sharing, down, Bool.false_eq_true, ite_false, Effect.returning]
            exact ⟨(Basic.Space.fresh_space_eq curTask hfoundSp _ _ _).symm ▸
              ⟨mapPages_regions_positive sp _ _ _ _ _ hokSp.1 hokSp.2,
               mapPages_regions_ordered sp _ _ _ _ _ hokSp.1 hokSp.2⟩,
              noNewUnbacked_fresh curTask hfoundSp hokSp _ _ _⟩
      exact ⟨anonFrame curTask curSp lite.noKvm args.2.1 ran, hokD, ⟨ms, unb⟩⟩
  · exact finish p fun raw page ran => by
      have ms := mprotectMemStep curTask curSp lite.noKvm page lite.ordered ran
      have ⟨hokD, unb⟩ : Basic.Space.RegionsOk (Memory.space k) ∧
          (∀ page' mp, (Memory.space k).mapping? page' = some mp → mp.backing = none →
            ∃ old, (Memory.space x.machine.external).mapping? page' = some old ∧ old.backing = none) := by
        let a := Mprotect.Arguments.decode raw
        have nx : a.permissions.execute = false := by
          change (raw.arg3 &&& PROT_EXEC != 0) = false; rw [page.protection]; decide
        by_cases supported : Mprotect.supported sp a = true
        · obtain ⟨_, bad⟩ | ⟨choice, eff, eqn, done_⟩ :=
            Basic.Space.mprotect_every x.machine.external task sp raw answers profileCpu curTask curSp lite.noKvm nx supported
          · rw [ran] at bad; contradiction
          subst eff; rw [ran] at done_; cases done_
          have positive : (a.length == 0) = false := by
            have : a.length = 4096 := page.length; rw [this]; rfl
          cases valid : Mprotect.validate a with
          | some _ =>
            change Basic.Space.RegionsOk (Memory.space (Mprotect.effect x.machine.external task.space sp a choice).kernel) ∧ _
            unfold Mprotect.effect; rw [valid]
            exact ⟨lite.ordered, fun _ mp hm hb => ⟨mp, hm, hb⟩⟩
          | none =>
            obtain ⟨n, split_, _, eqn', _⟩ := Basic.Space.mprotect_normal (eff := Mprotect.effect x.machine.external task.space sp a choice) rfl valid positive
            change Basic.Space.RegionsOk (Memory.space (Mprotect.effect x.machine.external task.space sp a choice).kernel) ∧ _
            rw [eqn']
            have okP : Basic.Space.RegionsOk (sp.protectPages (a.address.toNat / BackingStore.pageSize) n a.permissions) :=
              hokSp.protectPages _ _ _
            have at_ := Basic.Space.space_modify curTask hfoundSp (·.protectPages (a.address.toNat / BackingStore.pageSize) n a.permissions)
            have unbP := noNewUnbacked_protect curTask hfoundSp hokSp (a.address.toNat / BackingStore.pageSize) n a.permissions
            cases split_ with
            | false => exact ⟨at_.1.symm ▸ okP, unbP⟩
            | true =>
              have cur' : (Mprotect.protect x.machine.external task.space a n).currentTask? = some task := curTask
              have found' : (Mprotect.protect x.machine.external task.space a n).space? task.space =
                  some (sp.protectPages (a.address.toNat / BackingStore.pageSize) n a.permissions) :=
                Musl.Mman.modify_space_some hfoundSp _
              have unbS := noNewUnbacked_split cur' found' okP
              refine ⟨(Basic.Space.space_modify cur' found' _).1.symm ▸ okP.splitRange _ _, fun q mp hm hb => ?_⟩
              obtain ⟨mid, hm', hb'⟩ := unbS _ _ q mp hm hb
              exact unbP q mid hm' hb'
        · have apic := Basic.Space.apicOverlaps_noKvm lite.noKvm task.space a.address.toNat (Range.byteLength a.length)
          have bad : (Outcome.returns <$> Mprotect.execute a).run ⟨x.machine.external, answers, [], none, profileCpu⟩ = .error .unsupported := by
            simp [Mprotect.execute, KernelData.driverProtects, apic, nx, supported, getCurrentTask, getAddressSpace,
              curTask, curSp, StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
              Except.bind, Except.pure, Functor.map, StateT.map]; rfl
          change runOutcome x.machine.external answers (withDriverReleaseOnReturn (Outcome.returns <$> Mprotect.execute a)) profileCpu = _ at ran
          rw [runOutcome_release_error _ _ _ _ bad] at ran; contradiction
      exact ⟨protectFrame curTask curSp lite.noKvm page.protection ran, hokD, ⟨ms, unb⟩⟩
  · exact finish u_ fun raw _ ran => by
      have ms := munmapMemStep curTask curSp lite.noKvm lite.ordered ran
      have ⟨hokD, unb⟩ : Basic.Space.RegionsOk (Memory.space k) ∧
          (∀ page' mp, (Memory.space k).mapping? page' = some mp → mp.backing = none →
            ∃ old, (Memory.space x.machine.external).mapping? page' = some old ∧ old.backing = none) := by
        rcases Musl.Mman.Unmap.execute_every x.machine.external task sp raw profileCpu curTask curSp lite.noKvm answers with
          ⟨_, bad⟩ | ⟨ch, good⟩
        · rw [ran] at bad; contradiction
        rw [ran] at good; cases good
        let a := Munmap.Arguments.decode raw
        cases ch with
        | released =>
          change Basic.Space.RegionsOk (Memory.space (Musl.Mman.Unmap.eff x.machine.external task a .released).kernel) ∧ _
          dsimp only [Musl.Mman.Unmap.eff, Munmap.effect]
          by_cases valid : Munmap.valid a = true
          · rw [ite_eq_left valid]
            exact ⟨(Basic.Space.space_modify curTask hfoundSp _).1.symm ▸
              ⟨unmapPages_regions_positive sp _ _ hokSp.1 hokSp.2, unmapPages_regions_ordered sp _ _ hokSp.1 hokSp.2⟩,
              noNewUnbacked_unmap curTask hfoundSp hokSp _ _⟩
          · rw [ite_eq_right valid]; exact ⟨lite.ordered, fun _ mp hm hb => ⟨mp, hm, hb⟩⟩
        | failed _ _ =>
          change Basic.Space.RegionsOk (Memory.space (Musl.Mman.Unmap.eff x.machine.external task a (.failed _ _)).kernel) ∧ _
          dsimp only [Musl.Mman.Unmap.eff, Munmap.effect]
          by_cases valid : Munmap.valid a = true
          · rw [ite_eq_left valid]
            exact ⟨(Basic.Space.space_modify curTask hfoundSp _).1.symm ▸ hokSp.splitRange _ _,
              noNewUnbacked_split curTask hfoundSp hokSp _ _⟩
          · rw [ite_eq_right valid]; exact ⟨lite.ordered, fun _ mp hm hb => ⟨mp, hm, hb⟩⟩
      exact ⟨unmapFrame curTask curSp lite.noKvm ran, hokD, ⟨ms, unb⟩⟩

private theorem liteFacts_closeReply {l : Launch} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {y z : VM.State image}
    {answers : List Syscalls.Answer} {arg0 : RawArguments} {k0 : KernelData}
    (pend : PendingCall y l.tid f site cont stack regs) (lite : LiteFacts y.machine)
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [])
    (comp : CallRecord.Completed l.tid 3 arg0.arg1 0 (y.machine, .reply answers))
    (eff0 : CloseOutcome y.machine.external arg0 0 k0) :
    LiteFacts z.machine ∧ StrongMemStep y.machine.external z.machine.external := by
  obtain ⟨ans', call, heqAns, hcomp, _, hnum3, harg1, _⟩ := comp
  cases heqAns
  obtain ⟨task0, e0, found0, phase0, hnum0, hargs0, _⟩ := pend.entry
  obtain ⟨hnum, hargs⟩ := completedSyscall_extract pend lite.quiet.current found0 phase0 hcomp
  have hCloseNum : (e0.context.get .rax &&& 0xffffffff) = Close.number := by
    apply BitVec.eq_of_toNat_eq; simpa [Close.number] using hnum.symm.trans hnum3
  have effCall := closeOutcome_changeArgs ((congrArg RawArguments.arg1 hargs).symm.trans harg1) eff0
  have hpkt := Close.packet effCall lite.noKvm answers profileCpu
  have hrun : Syscalls.execute y.machine.external Close.number (Engine.syscallArguments e0.context)
      answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    cases answers with
    | nil =>
      have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
        (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
      rw [go] at hrej; contradiction
    | cons item rest =>
      cases item with
      | value n =>
        cases n with
        | zero =>
          cases rest with
          | nil => simpa only [↓reduceIte] using hpkt
          | cons _ _ =>
            have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
              (by rw [← hnum0, hCloseNum, ← hargs0]; simpa only [List.cons_ne_nil, ↓reduceIte] using hpkt)
            rw [go] at hrej; contradiction
        | succ _ =>
          have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
            (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
          rw [go] at hrej; contradiction
      | _ =>
        have hrej := pend.reply_input (K := instrs.knows) lite.quiet.current
          (by rw [← hnum0, hCloseNum, ← hargs0]; exact hpkt)
        rw [go] at hrej; contradiction
  have hranAll : ∀ t e, y.machine.external.task? l.tid = some t → t.phase = .syscall e →
      Syscalls.execute y.machine.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns 0, k0, []⟩ := by
    intro t e ht hp
    obtain rfl := Option.some.inj (ht.symm.trans found0)
    cases hp.symm.trans phase0
    rw [hCloseNum]; exact hrun
  obtain ⟨hcurD, htasksD, hspacesD, hbkD⟩ := eff0.kept lite.noKvm
  have hnkD : NoKvm k0 := by
    cases eff0 with
    | @closed t_ tbl_ ent_ _ _ _ _ _ => exact (closeKernel_releaseKept lite.noKvm t_ _ ent_.openFileId).noKvm
  have hspD : Memory.space k0 = Memory.space y.machine.external := by
    have hsel : k0.currentTask? = y.machine.external.currentTask? := by
      unfold KernelData.currentTask? KernelData.task?; rw [hcurD, htasksD]
    have hcs : k0.currentSpace? = y.machine.external.currentSpace? := by
      unfold KernelData.currentSpace? KernelData.space?; rw [hsel, hspacesD]
    exact congrArg (·.getD {}) hcs
  have ph := settled_phase pend lite.quiet.current go hranAll hcurD htasksD
  have hcurMid : k0.current = some l.tid := hcurD.trans pend.current
  have hspZ : Memory.space z.machine.external = Memory.space k0 :=
    congrArg (·.getD {}) (ph.memory hcurMid).1
  have hmsYZ : StrongMemStep y.machine.external z.machine.external :=
    (StrongMemStep.of_space_eq hspD (by rw [hbkD]; exact Nat.le_refl _)).trans
      (StrongMemStep.of_phase hcurMid ph)
  obtain ⟨task', ph', found', _, _, hz⟩ := ph
  have hqD : Quiet k0 := lite.quiet.of_tasks htasksD
  refine ⟨⟨hspZ.symm ▸ hspD.symm ▸ lite.ordered, ?_, ?_⟩, hmsYZ⟩
  · rw [hz]; exact ⟨hnkD.files, hnkD.vms⟩
  · rw [hz]; exact hqD.setTask l.tid ((hqD l.tid task' found').withPhase ph')

private theorem callsObserved_replyHistory (rs : List (KernelState × Decision)) :
    callsObserved ReplyHistory rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simpa only [callsObserved, List.flatMap_cons, ReplyHistory, List.singleton_append] using
      congrArg (List.cons r) ih

private theorem writes_space_nextPage (ws : List Write) (s : KernelState) :
    Memory.space (applyWrites s ws).external = Memory.space s.external ∧
    (applyWrites s ws).external.backing.nextPage = s.external.backing.nextPage := by
  induction ws generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons w tail ih =>
    rw [applyWrites_cons]
    have ⟨hsp, hnp⟩ := ih (Write.apply s w)
    rcases w with ⟨dst, v⟩
    cases dst <;> first
      | exact ⟨hsp, hnp⟩
      | exact ⟨hsp.trans (KeptBytes.store _ _ _).space, hnp.trans (nextPage_memStore _ _ _)⟩

private theorem op_space_nextPage {n} (op : OpOn KernelData n) {code args old result new_}
    (ev : op.eval code args old = some (result, new_)) :
    Memory.space new_ = Memory.space old ∧ new_.backing.nextPage = old.backing.nextPage := by
  cases op <;> simp only [OpOn.eval] at ev
  all_goals first
    | contradiction
    | (cases ev; exact ⟨rfl, rfl⟩)
    | (split at ev <;> cases ev; first | exact ⟨rfl, rfl⟩ |
        exact ⟨(writes_space_nextPage _ _).1.trans (by rw [Op.state_external_kernel]),
               (writes_space_nextPage _ _).2.trans (by rw [Op.state_external_kernel])⟩)

private theorem finish_strongMemStep {n} (body : Body KernelData n) {code scope old new_}
    (hts : transferStore (body.eval (dialect code) scope old) = some new_) :
    StrongMemStep old new_ := by
  induction body generalizing old with
  | terminate term =>
    rw [terminator_store _ _ _ _ _ hts]
    exact .refl old
  | letOp op ops body ih =>
    simp only [Block.eval, dialect_eval] at hts
    split at hts
    · rename_i v k hev
      have ⟨hsp, hnp⟩ := op_space_nextPage op hev
      exact (StrongMemStep.of_space_eq hsp (Nat.le_of_eq hnp.symm)).trans (ih hts)
    · contradiction

private theorem ret_strongMemStep {n} (body : Body KernelData n) {code scope old o}
    (ev : body.eval (dialect code) scope old = .returned o) :
    StrongMemStep old o.store :=
  finish_strongMemStep body (by rw [ev]; rfl)

private theorem complete_prefix_memStep {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {outer : List (Frame KernelData)} {n : Nat} {acc : List (KernelState × Decision)}
    {t : Thread KernelData} {x : VM.State image}
    (walk : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c outer) n acc t)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (lite : LiteFacts x.machine)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stepReply : ∀ {o rs}, S.post c o rs → ∀ {f site cont stack regs y z answers u'},
      (y.machine, Decision.reply answers) ∈ rs →
      Agrees instrs.lifting y → PendingCall y l.tid f site cont stack regs →
      LiteFacts y.machine → (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u' →
      LiteFacts z.machine ∧ StrongMemStep y.machine.external z.machine.external) :
    ∃ o rs, S.post c o rs ∧ acc <+: rs ∧ StrongMemStep x.machine.external o.store := by
  induction walk generalizing x with
  | stop endAt =>
    rcases endAt with ⟨_, o, rs, _, _, _, outEq, post, hist⟩ | ⟨_, rs, exit, _⟩
    · rw [List.nil_append, callsObserved_replyHistory] at hist
      have hms : StrongMemStep x.machine.external o.store := by
        rw [← (running_relation ag run).store]
        exact ret_strongMemStep _ outEq
      exact ⟨o, rs, post, hist ▸ List.prefix_refl _, hms⟩
    · exact (noExit _ rs exit).elim
  | @step n acc_ th u next more ih =>
    obtain ⟨y, go, run', ag'⟩ := instrs.run_step next ag run {}
    rcases ag.lone_running instrs run only next (.run {}) with bad | ⟨bad, _⟩ |
      ⟨i, z, eqn, step, _, _, solo, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
    · rw [go] at bad; contradiction
    · contradiction
    · cases eqn; rw [go] at step; cases step
      have hst := thread_step_store next
      have hnp := Llama2c.Main.BuildTokenizerSampler.threadNextPage next
      rw [(running_relation ag run).store, (running_relation ag' run').store] at hst hnp
      have hsp : Memory.space y.machine.external = Memory.space x.machine.external := by rw [hst]; rfl
      have hlite' : LiteFacts y.machine := by
        refine ⟨hsp.symm ▸ lite.ordered, ?_, ?_⟩
        · rw [hst]; exact ⟨lite.noKvm.files, lite.noKvm.vms⟩
        · rw [hst]; exact lite.quiet
      obtain ⟨o, rs, post, hpre, hms⟩ := ih ag' run' solo hlite'
      exact ⟨o, rs, post, hpre, (StrongMemStep.of_space_eq hsp (Nat.le_of_eq hnp.symm)).trans hms⟩
    all_goals contradiction
  | @call n acc_ th args m f F site cont stack P stable next syscall ready reply more ih =>
    obtain ⟨y, go, ag', phase, regs, pending, num, live⟩ := ag.run_call instrs run next syscall {}
    obtain ⟨task, hit, user⟩ := run.user
    have store := ((ag.tasks l.tid _ run.position).user hit user).2.2.2.2.2
    have atCall : CallAt instrs.lifting l.tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag', pending, num, live, TaskAlone.phaseChanged only phase, store ▸ ready, phase⟩
    have replies := reply _ _ _ atCall
    obtain ⟨answers, z, ok⟩ := replies.some
    rcases replies.every answers with rejected | ⟨z', u', step, hr, solo, _, _⟩
    · rw [ok] at rejected; contradiction
    · rw [ok] at step; cases step
      have hliteY : LiteFacts y.machine := by
        have hspY : Memory.space y.machine.external = Memory.space x.machine.external :=
          congrArg (·.getD {}) (phase.memory run.current).1
        obtain ⟨t0, ph0, found0, _, _, hy⟩ := phase
        exact ⟨hspY.symm ▸ lite.ordered, by rw [hy]; exact ⟨lite.noKvm.files, lite.noKvm.vms⟩,
          by rw [hy]; exact lite.quiet.setTask l.tid ((lite.quiet l.tid t0 found0).withPhase ph0)⟩
      have hmsXY : StrongMemStep x.machine.external y.machine.external := StrongMemStep.of_phase run.current phase
      obtain ⟨suffix0, final0, end0⟩ := complete_prefix (more _ _ _ answers z u' atCall ok hr)
        (ag'.of_step instrs.runRule ok) hr solo
      rcases end0 with ⟨_, o0, rs0, _, _, _, _, post0, hist0⟩ | ⟨_, rs0, exit0, _⟩
      · rw [List.nil_append, callsObserved_replyHistory] at hist0
        have hmem0 : (y.machine, Decision.reply answers) ∈ rs0 := by
          rw [← hist0]; simp [ReplyHistory]
        have ⟨hliteZ, hmsYZ⟩ := stepReply post0 hmem0 ag' pending hliteY ok hr
        obtain ⟨o, rs, post, hpre, hmsZO⟩ := ih _ _ _ answers z u' atCall ok hr
          (ag'.of_step instrs.runRule ok) hr solo hliteZ
        exact ⟨o, rs, post, (List.prefix_append _ _).trans hpre, (hmsXY.trans hmsYZ).trans hmsZO⟩
      · exact (noExit _ rs0 exit0).elim

/-! ## 4. Header page `0x400` preservation across `HeapReply` via `UnmappedAt400` -/

private def UnmappedAt400 (k0 k : KernelData) : Prop :=
  k0.backing.nextPage ≤ k.backing.nextPage ∧
  ∀ mp, (Memory.space k).mapping? 0x400 = some mp →
    ∃ p, mp.backing = some p ∧ k0.backing.nextPage ≤ p

private theorem StrongMemStep.preserves_unmappedAt400 {k0 k dest : KernelData}
    (step : StrongMemStep k dest) (h : UnmappedAt400 k0 k) : UnmappedAt400 k0 dest := by
  refine ⟨Nat.le_trans h.1 step.nextPage, fun mp hm => ?_⟩
  cases hb : mp.backing with
  | none =>
    obtain ⟨old, hm', hb'⟩ := step.noNewUnbacked 0x400 mp hm hb
    obtain ⟨p, hp, _⟩ := h.2 old hm'
    rw [hb'] at hp; cases hp
  | some p =>
    rcases step.newFresh 0x400 mp p hm hb with ⟨old, hm', hb'⟩ | fresh
    · obtain ⟨p', hp', hle⟩ := h.2 old hm'
      rw [hb'] at hp'; cases hp'
      exact ⟨p, rfl, hle⟩
    · exact ⟨p, rfl, Nat.le_trans h.1 fresh⟩

private theorem heapPost_header_eq {l : Launch} {c : HeapCall} {o : CFG.Output Value KernelData Reg.count}
    {H' : HeapState} {depth : Nat} {req : Option Nat}
    (env : c.E = heapEnv l) (old : HeapWF c.E c.H) (post : HeapPost c o H' depth req) :
    (Memory.space o.store).mapping? 0x400 = (Memory.space c.call.mem).mapping? 0x400 := by
  have header : ((0x400000 : BitVec 64), 0x190) ∈ c.E.foreign := by rw [env]; exact List.mem_cons_self
  have away : OffHeap c.H H' 0x400000 := by
    intro r hr ⟨lo, hi⟩
    have sep := (List.mem_append.mp hr).elim (fun m => old.regionsForeign r m _ header)
      (fun m => post.inv.1.regionsForeign r m _ header)
    change r.base.toNat + r.len ≤ 0x400000 ∨ 0x400000 + 0x190 ≤ r.base.toNat at sep
    omega
  simpa [AddressSpace.mappingAt?, BackingStore.pageSize] using post.frame.mappings 0x400000 away

private theorem descriptorIs_of_timers_phase {k mid dst : KernelData} {tid : Tid} {fd : Nat} {inode : FileId}
    (desc : DescriptorIs k fd (.file inode))
    (exp : TimersExpired k mid) (ph : PhaseChanged mid dst tid) (cur : dst.current = some tid) :
    DescriptorIs dst fd (.file inode) := by
  have curMid : mid.current = some tid := ph.current.symm.trans cur
  have htbl : dst.currentFileTable? = k.currentFileTable? :=
    (Close.phase_table ph curMid).trans (expiredSelection exp).1
  obtain ⟨table, entry, f, selected, slot, seen, target⟩ := desc
  refine ⟨table, entry, f, htbl.trans selected, slot, ?_, target⟩
  have opened : dst.openFiles = mid.openFiles := by
    simpa using congrArg KernelData.openFiles ph.eq_tasks
  rw [opened]
  exact expiredRegular exp seen target

private theorem fclose_heap_header_eq {l : Launch} {a : Fclose.Context} {o : Fclose.Out}
    {rs : List (KernelState × Decision)}
    (env : a.E = heapEnv l) (old : HeapWF a.E a.H)
    (post : (fcloseTraceSpec l.tid).post a o rs) :
    (Memory.space o.store).mapping? 0x400 = (Memory.space a.caller.mem).mapping? 0x400 := by
  obtain ⟨_, _, _, _, inner, out2, H', _, _, _, hpost, hspInner, hspO⟩ := post
  rw [hspO, heapPost_header_eq env old hpost, hspInner]

private theorem header_mapped_of_heapReply {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {outer : List (Frame KernelData)} {k' : Nat} {acc' : List (KernelState × Decision)}
    {y z : VM.State image} {uZ : Thread KernelData} {answers : List Syscalls.Answer}
    {entryMem : KernelData}
    (walkZ : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c outer) k' acc' uZ)
    (hmemZ : (y.machine, Decision.reply answers) ∈ acc')
    (agZ : Agrees instrs.lifting z) (runZ : Running z l.tid uZ) (onlyZ : OnlyTask z.machine l.tid)
    (liteZ : LiteFacts z.machine)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stepReplyLite : ∀ {o rs}, S.post c o rs → ∀ {f site cont stack regs x' z' ans' u'},
      (x'.machine, Decision.reply ans') ∈ rs →
      Agrees instrs.lifting x' → PendingCall x' l.tid f site cont stack regs →
      LiteFacts x'.machine → (linuxUserVM image instrs.knows).step x' (.reply ans') = .next z' [] →
      Running z' l.tid u' →
      LiteFacts z'.machine ∧ StrongMemStep x'.machine.external z'.machine.external)
    (hhdr0 : (Memory.space entryMem).mapping? 0x400 ≠ none)
    (halloc0 : ∀ a p off, Memory.location (Memory.space entryMem) a = some (p, off) →
      p < entryMem.backing.nextPage)
    (hnp : entryMem.backing.nextPage ≤ z.machine.external.backing.nextPage)
    (headerPost : ∀ {o rs}, S.post c o rs → (y.machine, Decision.reply answers) ∈ rs →
      (Memory.space o.store).mapping? 0x400 = (Memory.space entryMem).mapping? 0x400) :
    (Memory.space z.machine.external).mapping? 0x400 ≠ none := by
  intro hnone
  have hunmZ : UnmappedAt400 entryMem z.machine.external :=
    ⟨hnp, fun _ hm => by rw [hnone] at hm; cases hm⟩
  obtain ⟨o, rs, post, hpre, hmsZO⟩ :=
    complete_prefix_memStep walkZ agZ runZ onlyZ liteZ noExit stepReplyLite
  have hunmO := hmsZO.preserves_unmappedAt400 hunmZ
  cases hmap0 : (Memory.space entryMem).mapping? 0x400 with
  | none => exact (hhdr0 hmap0).elim
  | some mp₀ =>
    have hmapO : (Memory.space o.store).mapping? 0x400 = some mp₀ :=
      (headerPost post (hpre.subset hmemZ)).trans hmap0
    obtain ⟨p₀, hbk₀, hge⟩ := hunmO.2 mp₀ hmapO
    have hloc : Memory.location (Memory.space entryMem) 0x400000 = some (p₀, 0) := by
      simp [Memory.location, AddressSpace.resolve, AddressSpace.mappingAt?, BackingStore.pageSize, hmap0, hbk₀]
    have hlt := halloc0 0x400000 p₀ 0 hloc
    exact Nat.not_lt.mpr hge hlt

private theorem heapReply_facts {l : Launch} {S : CallsSpec false} {c : S.Ctx}
    {outer : List (Frame KernelData)} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs}
    {y z : VM.State image} {answers : List Syscalls.Answer} {uZ : Thread KernelData}
    {sel : Option Tid} {k' : Nat} {acc' : List (KernelState × Decision)} {entryMem : KernelData}
    (agY : Agrees instrs.lifting y) (pend : PendingCall y l.tid f site cont stack regs)
    (facts : Facts l y.machine) (reply : HeapReply sel (y.machine, .reply answers))
    (go : (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [])
    (agZ : Agrees instrs.lifting z) (runZ : Running z l.tid uZ) (onlyZ : OnlyTask z.machine l.tid)
    (walkZ : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c outer) k' acc' uZ)
    (hmemZ : (y.machine, Decision.reply answers) ∈ acc')
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stepReplyLite : ∀ {o rs}, S.post c o rs → ∀ {f' site' cont' stack' regs' x' z' ans' u'},
      (x'.machine, Decision.reply ans') ∈ rs →
      Agrees instrs.lifting x' → PendingCall x' l.tid f' site' cont' stack' regs' →
      LiteFacts x'.machine → (linuxUserVM image instrs.knows).step x' (.reply ans') = .next z' [] →
      Running z' l.tid u' →
      LiteFacts z'.machine ∧ StrongMemStep x'.machine.external z'.machine.external)
    (hhdr0 : (Memory.space entryMem).mapping? 0x400 ≠ none)
    (halloc0 : ∀ a p off, Memory.location (Memory.space entryMem) a = some (p, off) →
      p < entryMem.backing.nextPage)
    (hnpY : entryMem.backing.nextPage ≤ y.machine.external.backing.nextPage)
    (headerPost : ∀ {o rs}, S.post c o rs → (y.machine, Decision.reply answers) ∈ rs →
      (Memory.space o.store).mapping? 0x400 = (Memory.space entryMem).mapping? 0x400) :
    Facts l z.machine := by
  obtain ⟨safe, pipe, kf⟩ := facts
  have hordY : Basic.Space.RegionsOk (Memory.space y.machine.external) := by
    obtain ⟨sp, hsp, hok⟩ := kf.space
    change Basic.Space.RegionsOk (Option.getD _ {})
    rw [hsp]; exact hok
  have sf : SpaceFacts l.ports.model y.machine.external :=
    ⟨RegionFiles.ofMapped safe.mapped pend.current (kf.space.imp fun _ x => x.1),
      hordY, ⟨kf.allocatedFiles, kf.allocatedMappings⟩⟩
  obtain ⟨mp, upd, apart, safeZ, pipeZ, msYZ, hasSpZ⟩ :=
    heapReplyCore agY pend safe pipe sf kf.filesApart kf.quiet.current kf.noKvm reply go runZ
  have hliteZ : LiteFacts z.machine := by
    have hnoKvmZ : NoKvm z.machine.external := by
      obtain ⟨t_, ph_, _, eq_⟩ := mp
      exact ⟨fun id d hd => kf.noKvm.files id d (by
        have hopen : z.machine.external.openFiles = y.machine.external.openFiles := by
          simpa [KernelData.setTask] using congrArg KernelData.openFiles eq_
        rwa [← hopen]), by
        have hvms : z.machine.external.drivers = y.machine.external.drivers := by
          simpa [KernelData.setTask] using congrArg KernelData.drivers eq_
        rw [hvms]; exact kf.noKvm.vms⟩
    have hquietZ : Quiet z.machine.external := by
      obtain ⟨t_, ph_, found_, eq_⟩ := mp
      have htasks : z.machine.external.tasks = (y.machine.external.setTask l.tid { t_ with phase := ph_ }).tasks := by
        simpa using congrArg KernelData.tasks eq_
      exact (kf.quiet.setTask l.tid ((kf.quiet l.tid t_ found_).withPhase ph_)).of_tasks htasks
    exact ⟨upd.ordered, hnoKvmZ, hquietZ⟩
  have hhdr : (Memory.space z.machine.external).mapping? 0x400 ≠ none :=
    header_mapped_of_heapReply walkZ hmemZ agZ runZ onlyZ hliteZ noExit stepReplyLite
      hhdr0 halloc0 (Nat.le_trans hnpY msYZ.nextPage) headerPost
  have hlowZ : LaunchState.LowPages (Memory.space z.machine.external) :=
    ⟨hhdr, msYZ.preserves_nonStack kf.low.nonStack⟩
  exact ⟨safeZ, pipeZ, kernelFacts_of_memoryPhase kf pend.current mp upd apart hasSpZ hlowZ⟩

private theorem interior_nextPage_mono {C : Interior.Closure} {l : Launch} {f : Sym}
    {S : CallsSpec false} {c : S.Ctx} {ds : List Decision} {args : Regs} {t0 : Thread KernelData}
    {x : VM.State image} {outer : List (Frame KernelData)}
    (w : Walked C l ds x outer)
    (contract : SatisfiesCalls image f S)
    (pre : S.pre c args x.machine.external)
    (enter : Thread.enterFn image f args x.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting x) (run0 : Running x l.tid t0)
    (only0 : OnlyTask x.machine l.tid)
    (ranked : GenericRankedReturnLogged l ds x outer S c)
    (lite0 : LiteFacts x.machine)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stepReplyLite : ∀ {o rs}, S.post c o rs → ∀ {f' site cont stack regs y z answers u'},
      (y.machine, Decision.reply answers) ∈ rs →
      Agrees instrs.lifting y → PendingCall y l.tid f' site cont stack regs →
      LiteFacts y.machine → (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u' →
      LiteFacts z.machine ∧ StrongMemStep y.machine.external z.machine.external) :
    ∀ {now y}, AllocatorInterior l instrs ds x outer now y →
      LiteFacts y.machine ∧ StrongMemStep x.machine.external y.machine.external := by
  intro now y inside
  induction inside with
  | entryState _ _ => exact ⟨lite0, .refl _⟩
  | @step prev y0 z d prior before go ih =>
    obtain ⟨liteY, msY⟩ := ih
    have agY := w.agrees prior
    have onlyY := w.onlyTask prior
    have cfY := w.callFacts prior
    obtain ⟨p, hp⟩ := Walked.prefix_of_interior prior
    obtain ⟨acc, log⟩ : ∃ acc, NativeReplies l ds prev acc :=
      hp ▸ nativeReplies_exists_aux l ds ds p .start
    obtain ⟨k, rank⟩ := scopedRank_of_interior w contract pre enter ag0 run0 only0 ranked noExit prior log
    cases d with
    | externalPipeEnd _ => exact (engine_externalPipeEnd_ne_next (step_next go).1).elim
    | schedule chosen =>
      cases rank with
      | running ag run alone _ =>
        obtain ⟨task, found, user⟩ := run.user
        by_cases htid : chosen = l.tid
        · subst chosen; rw [ag.schedule_current run.current found (.inl user)] at go; cases go
          exact ⟨liteY, msY⟩
        · have absent : y0.machine.external.task? chosen = none := by
            cases h : y0.machine.external.task? chosen with
            | none => rfl
            | some _ => exact (htid (alone _ _ h)).elim
          rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
      | pending _ call _ _ =>
        obtain ⟨task, e, found, ph, _, _, _⟩ := call.pending.entry
        by_cases htid : chosen = l.tid
        · subst chosen; rw [call.agrees.schedule_current call.pending.current found (.inr ⟨e, ph⟩)] at go; cases go
          exact ⟨liteY, msY⟩
        · have absent : y0.machine.external.task? chosen = none := by
            cases h : y0.machine.external.task? chosen with
            | none => rfl
            | some _ => exact (htid (call.alone _ _ h)).elim
          rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | trigger file answers =>
      rcases agY.trigger_every file answers with reject | ⟨_, st, dl, tm, _, _, _, fired, _⟩
      · rw [reject] at go; contradiction
      rw [fired] at go; cases go
      refine ⟨⟨liteY.ordered, noKvm_expiredKernel liteY.noKvm file st dl tm,
        liteY.quiet.of_tasks rfl⟩, msY.trans (StrongMemStep.of_space_eq rfl (Nat.le_refl _))⟩
    | run input =>
      cases rank with
      | pending _ call _ _ =>
        rcases call.pending.any call.agrees (.run input) with rej | ⟨bad, _⟩ | ⟨_, bad⟩ |
          ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ <;>
          first | contradiction | (rw [go] at rej; contradiction)
      | running ag run _ walkY0 =>
        cases walkY0 with
        | stop endAt =>
          rcases endAt with ⟨F, o, rs, hf, last, stk, outEq, _, _⟩ | ⟨_, rs, exit, _⟩
          · exact (before ⟨input, _, o, rfl, run, ⟨F, hf, last, stk, outEq⟩⟩).elim
          · exact (noExit _ rs exit).elim
        | step next _ =>
          obtain ⟨z', hgo, run', ag'⟩ := instrs.run_step next ag run input
          rw [go] at hgo; cases hgo
          have hst := thread_step_store next
          have hnp := Llama2c.Main.BuildTokenizerSampler.threadNextPage next
          rw [(running_relation ag run).store, (running_relation ag' run').store] at hst hnp
          have hsp : Memory.space z.machine.external = Memory.space y0.machine.external := by rw [hst]; rfl
          refine ⟨⟨hsp.symm ▸ liteY.ordered,
            by rw [hst]; exact ⟨liteY.noKvm.files, liteY.noKvm.vms⟩,
            by rw [hst]; exact liteY.quiet⟩,
            msY.trans (StrongMemStep.of_space_eq hsp (Nat.le_of_eq hnp.symm))⟩
        | call _ _ next syscall _ _ _ =>
          obtain ⟨z', hgo, _, phase, _, _, _, _⟩ := ag.run_call instrs run next syscall input
          rw [go] at hgo; cases hgo
          have hspZ : Memory.space z.machine.external = Memory.space y0.machine.external :=
            congrArg (·.getD {}) (phase.memory run.current).1
          have hmsStep : StrongMemStep y0.machine.external z.machine.external :=
            StrongMemStep.of_phase run.current phase
          obtain ⟨t0', ph0, found0, _, _, hz⟩ := phase
          refine ⟨⟨hspZ.symm ▸ liteY.ordered, by rw [hz]; exact ⟨liteY.noKvm.files, liteY.noKvm.vms⟩,
            by rw [hz]; exact liteY.quiet.setTask l.tid ((liteY.quiet l.tid t0' found0).withPhase ph0)⟩,
            msY.trans hmsStep⟩
    | reply answers =>
      obtain ⟨o, rs, post, hmem⟩ := rankReplyPost noExit rank go
      obtain ⟨_, uZ, runZ, _, _, _, _⟩ := rankReply rank go
      cases rank with
      | running _ run _ _ =>
        obtain ⟨t_, f_, u_⟩ := run.user
        rw [vm_reject (engine_reply_user answers run.current f_ u_)] at go; contradiction
      | pending _ call _ _ =>
        have ⟨liteZ, msYZ⟩ := stepReplyLite post hmem agY call.pending liteY go runZ
        exact ⟨liteZ, msY.trans msYZ⟩
    | resume u a =>
      have reject := engine_resume_notBlocked (s := y0.machine) (p := Machine.Profile.platform) u a (by
        intro task' looked e wait blocked
        cases rank with
        | running _ run alone _ =>
          obtain ⟨task, found, user⟩ := run.user
          obtain rfl := alone u task' looked
          rw [found] at looked; cases looked; rw [user] at blocked; contradiction
        | pending _ call _ _ =>
          obtain ⟨task, _, found, ph, _, _, _⟩ := call.pending.entry
          obtain rfl := call.alone u task' looked
          rw [found] at looked; cases looked; rw [ph] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | reapExternal pid =>
      rw [vm_reject (engine_reap_noExternalZombie pid cfY.zombies)] at go; contradiction
    | network id ev =>
      rw [vm_reject (engine_network_absent id ev (cfY.socketAbsent id))] at go; contradiction

/-! ## 5. `stepInv`, `PipeRow`, `Observed`, and `replyArmed` for `fclose` -/

private theorem callOk_v5_of_v4 {tid : Tid} {before : KernelState} {c : Ladder.Syscall}
    (h : Spec.Llama2c.TtyCallOk tid before c) : Spec.Llama2c.CallOk tid before c := by
  refine ⟨h.1, ?_, h.2.2⟩
  have ha := h.2.1
  unfold Spec.Llama2c.ttyArgsOk at ha
  unfold Spec.Llama2c.argsOk
  simp only [Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_close,
    Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_munmap,
    Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_ioctl, Spec.Llama2c.SYS_readv, Spec.Llama2c.SYS_writev,
    Spec.Llama2c.SYS_arch_prctl, Spec.Llama2c.SYS_set_tid_address, Spec.Llama2c.SYS_exit_group,
    Spec.Llama2c.fdIn, Spec.Llama2c.mmapOk, Spec.Llama2c.openFlagsRO, Spec.Llama2c.SEEK_CUR, Spec.Llama2c.SEEK_END,
    Spec.Llama2c.PROT_READ, Spec.Llama2c.PROT_NONE, Spec.Llama2c.PROT_RW, Spec.Llama2c.MAP_PRIVATE,
    Spec.Llama2c.MAP_PRIVATE_ANON, Spec.Llama2c.MAP_PRIVATE_ANON_FIXED, Spec.Llama2c.fdNone,
    Spec.Llama2c.TIOCGWINSZ, Spec.Llama2c.ARCH_SET_FS,
    Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open, Spec.Llama2c.SYS_close,
    Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect, Spec.Llama2c.SYS_munmap,
    Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_ioctl, Spec.Llama2c.SYS_readv, Spec.Llama2c.SYS_writev,
    Spec.Llama2c.SYS_arch_prctl, Spec.Llama2c.SYS_set_tid_address, Spec.Llama2c.SYS_exit_group,
    Spec.Llama2c.fdIn, Spec.Llama2c.mmapOk, Spec.Llama2c.openFlagsRO, Spec.Llama2c.SEEK_CUR, Spec.Llama2c.SEEK_END,
    Spec.Llama2c.PROT_READ, Spec.Llama2c.PROT_NONE, Spec.Llama2c.PROT_RW, Spec.Llama2c.MAP_PRIVATE,
    Spec.Llama2c.MAP_PRIVATE_ANON, Spec.Llama2c.MAP_PRIVATE_ANON_FIXED, Spec.Llama2c.fdNone,
    Spec.Llama2c.TIOCGWINSZ, Spec.Llama2c.ARCH_SET_FS] at ha ⊢
  by_cases h8 : c.number = 8
  · simp only [h8, ↓reduceIte, show (8 : Nat) ≠ 0 by decide, show (8 : Nat) ≠ 1 by decide,
      show (8 : Nat) ≠ 2 by decide, show (8 : Nat) ≠ 3 by decide] at ha ⊢
    rw [Bool.or_eq_true]; exact .inl ha
  · simp only [h8, ↓reduceIte] at ha ⊢
    exact ha

private theorem not_pipeCall_of_number {e : SyscallEntry}
    (hne : pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
      pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev) :
    ¬ PipeCall e := by
  rintro (⟨h | h, _⟩ | h | h)
  · exact hne.1 h
  · exact hne.2.1 h
  · exact hne.2.2.1 h
  · exact hne.2.2.2 h

private theorem pipeNumber_ne_of_heapReply {l : Launch} {f : Sym} {site cont : Nat}
    {stack : List (Frame KernelData)} {regs : Regs} {y : VM.State image}
    {answers : List Syscalls.Answer} {t : Task} {e : SyscallEntry} {sel : Option Tid}
    (pend : PendingCall y l.tid f site cont stack regs)
    (ht : y.machine.external.task? l.tid = some t) (hph : t.phase = .syscall e)
    (hr : HeapReply sel (y.machine, .reply answers)) :
    pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
      pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev := by
  obtain ⟨_, _, b | m | p | u⟩ := hr.returnedAtSite
  all_goals
    obtain ⟨_, _, ⟨tid', ref, look, hn, _⟩, _, heq, _⟩ := ‹Musl.CallReplied _ _ _ _ _ _›
    cases heq
    obtain rfl := Option.some.inj (pend.current.symm.trans ref.selected)
    obtain ⟨r, look', _, hentry⟩ := pendingSyscall?_of pend.current ht hph
    obtain rfl := Option.some.inj (look'.symm.trans look)
    rw [hentry, syscallNumber_eq] at hn
    have hpn : pipeNumber e = (e.context.get .rax &&& 0xffffffff).toNat := rfl
    rw [hpn, hn]
    decide

/-- The pending call inside `fclose` is not a `read`, `readv`, `write` or `writev`. -/
theorem fclose_pendingNumber {l : Launch} {a : Fclose.Context} {outer : List (Frame KernelData)}
    {y : VM.State image} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (fcloseTraceSpec l.tid) a outer k acc y)
    (kf : KernelFacts l y.machine) {t : Task} {e : SyscallEntry}
    (ht : y.machine.external.task? l.tid = some t) (hph : t.phase = .syscall e) :
    pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
      pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev := by
  cases rank with
  | running _ run _ _ =>
    obtain ⟨_, found, user⟩ := run.user
    rw [found] at ht; cases ht; rw [user] at hph; cases hph
  | pending keep call every tail =>
    obtain ⟨answers, z, go⟩ := (every _ _ _ call).some
    obtain ⟨o, rs, post, hmem⟩ :=
      rankReplyPost (S := fcloseTraceSpec l.tid) (fun _ _ h => h.elim) (.pending keep call every tail) go
    obtain ⟨mid, records, heapCalls, sel, _, _, _, rfl, closed, htrace, _, _, _⟩ := post
    have hnumNe : pipeNumber e ≠ SYS_read ∧ pipeNumber e ≠ SYS_readv ∧
        pipeNumber e ≠ SYS_write ∧ pipeNumber e ≠ SYS_writev := by
      rcases List.mem_append.mp hmem with hrec | hheap
      · obtain ⟨e0, rfl, hc⟩ := closed.record
        obtain rfl := List.mem_singleton.mp hrec
        obtain ⟨_, c, heq, hcomp, _, hcn, _, _⟩ := hc; cases heq
        obtain ⟨hce, _⟩ := completedSyscall_extract call.pending kf.quiet.current ht hph hcomp
        rw [show pipeNumber e = 3 from hce.symm.trans hcn]; decide
      · exact pipeNumber_ne_of_heapReply call.pending ht hph (htrace.replies _ hheap)
    exact hnumNe

theorem fclose_pipes {l : Launch} {a : Fclose.Context} {outer : List (Frame KernelData)}
    {y : VM.State image} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (fcloseTraceSpec l.tid) a outer k acc y)
    (pipe : PipeFrame l y.machine) (kf : KernelFacts l y.machine) :
    PipeRow l y.machine := by
  cases rank with
  | running _ run _ _ => exact PipeRow.ofUser pipe run.user
  | pending keep call every tail =>
    refine ⟨pipe, fun e ⟨_, ⟨t, ht, hph⟩, hpc⟩ => ?_⟩
    exact (not_pipeCall_of_number
      (fclose_pendingNumber (.pending keep call every tail) kf ht hph) hpc).elim

/-- No pending call inside `fclose` is a `read` or `readv`. -/
theorem fclose_reads {l : Launch} {a : Fclose.Context} {outer : List (Frame KernelData)}
    {y : VM.State image} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (fcloseTraceSpec l.tid) a outer k acc y)
    (pipe : PipeFrame l y.machine) (kf : KernelFacts l y.machine) :
    PendingReadOpen y.machine l.tid :=
  PendingReadOpen.of_pipeFrame_other pipe fun _ ⟨_, ht, hph⟩ _ =>
    have ne := fclose_pendingNumber rank kf ht hph
    ⟨ne.1, ne.2.1⟩

/-- A pending call inside `fclose` meets the rules: it is the `close` or the allocator's memory
    call, each recorded by the contract's post. -/
theorem fclose_calls {l : Launch} {a : Fclose.Context} {outer : List (Frame KernelData)}
    {y : VM.State image} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (fcloseTraceSpec l.tid) a outer k acc y)
    (kf : KernelFacts l y.machine) :
    PendingCallAllowed y.machine l.tid := by
  cases rank with
  | running _ run _ _ =>
    obtain ⟨_, found, user⟩ := run.user
    exact PendingCallAllowed.of_user found user
  | pending keep call every tail =>
    obtain ⟨answers, z, go⟩ := (every _ _ _ call).some
    obtain ⟨o, rs, post, hmem⟩ :=
      rankReplyPost (S := fcloseTraceSpec l.tid) (fun _ _ h => h.elim) (.pending keep call every tail) go
    obtain ⟨mid, records, heapCalls, sel, _, _, _, rfl, closed, htrace, _, _, _⟩ := post
    rcases List.mem_append.mp hmem with hrec | hheap
    · obtain ⟨e0, rfl, hc⟩ := closed.record
      obtain rfl := List.mem_singleton.mp hrec
      exact FopenFcloseHandoff.pendingCallAllowed_of_record kf.quiet.current hc
    · exact BuildTokenizerSampler.heapReplyCalls (htrace.replies _ hheap)

theorem fclose_stepInv {l : Launch} {a : Fclose.Context} {ds : List Decision} {args : Regs}
    {t0 : Thread KernelData}
    {x : VM.State image} {outer : List (Frame KernelData)} {p : List Decision}
    {y z : VM.State image} {d : Decision} {k : Nat} {acc : List (KernelState × Decision)}
    (w : Walked fcloseClosure l ds x outer)
    (pre : (Fclose.Timer.spec l.tid).pre a args x.machine.external)
    (enter : Thread.enterFn image "fclose" args x.machine.external outer = some t0)
    (ag0 : Agrees instrs.lifting x) (run0 : Running x l.tid t0)
    (only0 : OnlyTask x.machine l.tid)
    (ranked : GenericRankedReturnLogged l ds x outer (fcloseTraceSpec l.tid) a)
    (env : a.E = heapEnv l) (inv0 : HeapInv (heapEnv l) x.machine.external a.H)
    (kf0 : KernelFacts l x.machine) (preEq : a.caller.mem = x.machine.external)
    (readyA : Fclose.Timer.Ready a)
    (inside : AllocatorInterior l instrs ds x outer (ds ++ p) y)
    (rank : ScopedRank l (fcloseTraceSpec l.tid) a outer k acc y)
    (facts : Facts l y.machine)
    (retOk : ∀ {t out}, Running y l.tid t → ReturnThread image outer out t → ∃ v, Thread.ret image outer out = .next v)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Facts l z.machine := by
  have stepReplyLite : ∀ {o rs}, (fcloseTraceSpec l.tid).post a o rs →
      ∀ {f site cont stack regs x' z' ans' u'},
        (x'.machine, Decision.reply ans') ∈ rs →
        Agrees instrs.lifting x' → PendingCall x' l.tid f site cont stack regs →
        LiteFacts x'.machine → (linuxUserVM image instrs.knows).step x' (.reply ans') = .next z' [] →
        Running z' l.tid u' →
        LiteFacts z'.machine ∧ StrongMemStep x'.machine.external z'.machine.external := by
    intro o rs post f site cont stack regs x' z' ans' u' hmem agX pend liteX goX runX
    obtain ⟨mid, records, heapCalls, sel, _, _, _, rfl, closed, htrace, _, _, _⟩ := post
    rcases List.mem_append.mp hmem with hrec | hheap
    · obtain ⟨e0, rfl, hcomp⟩ := closed.record
      obtain rfl := List.mem_singleton.mp hrec
      obtain ⟨_, cb, _, _, _, hclosePost⟩ := closed.calls
      obtain ⟨_, _, _, hnom, _, _⟩ := hclosePost
      obtain ⟨_, _, _, _, _, arg0, k0, _, logEq, _, _, _, hargEq, _, heff0, _, _, _, _, _, _, _, _, _⟩ := hnom
      cases logEq
      exact liteFacts_closeReply pend liteX goX (hargEq.symm ▸ hcomp) heff0
    · exact liteFacts_heapReply agX pend liteX (htrace.replies _ hheap) goX runX
  cases d with
  | reply answers =>
    obtain ⟨_, uZ, runZ, onlyZ, agZ, _, walkZ⟩ := rankReply rank go
    obtain ⟨o, rs, post, hmem⟩ := rankReplyPost (S := fcloseTraceSpec l.tid) (fun _ _ h => h.elim) rank go
    cases rank with
    | running _ run _ _ =>
      obtain ⟨t_, f_, u_⟩ := run.user
      rw [vm_reject (engine_reply_user answers run.current f_ u_)] at go; contradiction
    | pending _ call _ _ =>
      have hmemZ : (y.machine, Decision.reply answers) ∈ acc ++ ReplyHistory y.machine (.reply answers) := by
        simp [ReplyHistory]
      have hord0 : Basic.Space.RegionsOk (Memory.space x.machine.external) := by
        obtain ⟨sp, hsp, hok⟩ := kf0.space
        change Basic.Space.RegionsOk (Option.getD _ {})
        rw [hsp]; exact hok
      have lite0 : LiteFacts x.machine := ⟨hord0, kf0.noKvm, kf0.quiet⟩
      have hnpY : x.machine.external.backing.nextPage ≤ y.machine.external.backing.nextPage :=
        (interior_nextPage_mono w (fcloseTraceContract l.tid) pre enter ag0 run0 only0 ranked lite0
          (fun _ _ h => h.elim) stepReplyLite inside).2.nextPage
      have oldWF : HeapWF a.E a.H := env.symm ▸ inv0.1
      obtain ⟨mid, records, heapCalls, sel, _, _, _, rfl, closed, htrace, _, _, _⟩ := post
      rcases List.mem_append.mp hmem with hrec | hheap
      · obtain ⟨e0, rfl, hcomp⟩ := closed.record
        obtain rfl := List.mem_singleton.mp hrec
        obtain ⟨f_, cb, hfl, hcl, _, hclosePost⟩ := closed.calls
        have readyClose := readyA.close f_ cb hfl hcl
        obtain ⟨stC, _, expC, hnom, _, _⟩ := hclosePost
        obtain ⟨_, _, _, _, tid', arg0, k0, _, logEq, hcurTid, phB, _, hargEq, _, heff0, _, _, _, _, _, _, _, _, _⟩ := hnom
        cases logEq
        obtain rfl := Option.some.inj (hcurTid.symm.trans call.pending.current)
        have hdescSaved : DescriptorIs (Close.saved cb) (a.cb cb).fd.toNat (.file a.inode) := by
          obtain ⟨table, entry, fi, sel_, slot_, seen_, targ_⟩ := readyClose.live
          obtain ⟨_, heqS⟩ := (Close.spillFrame cb).eq
          refine ⟨table, entry, fi, ?_, slot_, ?_, targ_⟩
          · rw [heqS]; exact sel_
          · rw [heqS]; exact seen_
        have hdesc := descriptorIs_of_timers_phase hdescSaved expC phB call.pending.current
        have hfd32 : (arg0.arg1.setWidth 32).toNat = (a.cb cb).fd.toNat := by
          rw [hargEq]
          change (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.ofNat 32 a.kind.fd))).toNat =
            (BitVec.ofNat 32 a.kind.fd).toNat
          rcases readyA.regular with hk | hk <;> rw [hk] <;> decide
        have hge3 : 3 ≤ (arg0.arg1.setWidth 32).toNat := by
          rw [hfd32]
          change 3 ≤ (BitVec.ofNat 32 a.kind.fd).toNat
          rcases readyA.regular with hk | hk <;> rw [hk] <;> decide
        exact (closeReply_facts call.pending facts go runZ (hargEq.symm ▸ hcomp) hge3
          (hfd32.symm ▸ hdesc) heff0).1
      · have hrep := htrace.replies _ hheap
        exact heapReply_facts call.agrees call.pending facts hrep go agZ runZ onlyZ walkZ hmemZ
          (fun _ _ h => h.elim) stepReplyLite kf0.low.header kf0.allocatedMappings hnpY (fun post' _ => by
            rw [← preEq]; exact fclose_heap_header_eq env oldWF post')
  | _ => exact rankStep fcloseClosureWrites w inside rank (fun _ _ h => h.elim) facts retOk (fun _ h => by cases h) go

theorem fclose_replyArmed {l : Launch} {a : Fclose.Context} {outer : List (Frame KernelData)}
    {y z : VM.State image} {ans : List Syscalls.Answer} {k : Nat} {acc : List (KernelState × Decision)}
    (rank : ScopedRank l (Fclose.Timer.spec l.tid) a outer k acc y)
    (go : (linuxUserVM image instrs.knows).step y (.reply ans) = .next z []) :
    armedCount z.machine.external ≤ armedCount y.machine.external :=
  rankReplyArmed rank go

theorem fclose_observeOther {l : Launch} {a : Fclose.Context} {ds : List Decision}
    {x : VM.State image} {outer : List (Frame KernelData)} {p : List Decision}
    {y z : VM.State image} {d : Decision} {k : Nat} {acc : List (KernelState × Decision)}
    (walk : Walked fcloseClosure l ds x outer)
    (inside : AllocatorInterior l instrs ds x outer (ds ++ p) y)
    (rank : ScopedRank l (Fclose.Timer.spec l.tid) a outer k acc y)
    (go : (linuxUserVM image instrs.knows).step y d = .next z []) :
    Observed l y.machine d := by
  cases d with
  | run input => exact fcloseRunObserved walk inside go
  | reply answers =>
    obtain ⟨o, rs, post, hmem⟩ := rankReplyPost (S := Fclose.Timer.spec l.tid) (fun _ _ h => h.elim) rank go
    refine ⟨?_, by simp [Composition.decodeAt]⟩
    intro q hq
    simp only [Composition.callAt] at hq
    cases hc : Ladder.completedSyscall Spec.P y.machine answers with
    | none => rw [hc] at hq; cases hq
    | some c =>
      rw [hc] at hq
      obtain rfl := List.mem_singleton.mp hq
      obtain ⟨_, recs, hcs, _, _, _, _, rfl, closed, _, _, _, _, _, _, hrule⟩ := post.2.2.2
      rcases List.mem_append.mp hmem with hrec | hheap
      · obtain ⟨e0, rfl, hcomp⟩ := closed.record
        obtain rfl := List.mem_singleton.mp hrec
        obtain ⟨ans', c', heq, hcomp', hok, _, _, _⟩ := hcomp
        cases heq
        rw [hc] at hcomp'; cases hcomp'
        exact callOk_v5_of_v4 hok
      · exact callOk_v5_of_v4 (hrule _ hheap answers rfl c hc).1
  | schedule _ | trigger _ _ | resume _ _ | reapExternal _ | network _ _ | externalPipeEnd _ =>
    exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩

end ProvableZdr.Llama2c.Parts.Checkpoint.FcloseObligations.FcloseReplies
