import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SeedCredsImageRun

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath

theorem pending_history {s tid xs} (svc : ChildService) (post : svc.region = .post)
    (call : KernelData.PendingSyscall s.external tid) (ip : call.entry.returnPoint.rip.toNat = svc.wrapper.sys + 2)
    (old : Positions s tid xs) : ∃ k, service k = svc ∧ Word s tid k ∧ Good tid xs k.val := by
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have row := old _ saved
  change At s tid xs _ (place call.entry.returnPoint.rip.toNat) at row
  rw [ip,wrapper_ret_place _ post] at row
  obtain ⟨k,svc,word,good⟩ := row
  rw [ite_eq_right (by rintro ⟨_,h⟩; cases h)] at good
  exact ⟨k,svc,word,good⟩

theorem returned_history {s u tid xs r k} (svc : ChildService) (post : svc.region = .post)
    (kind : service k = svc) (word : Word s tid k) (ker : KernelPath s u tid)
    (shown : taskResume? u tid = some r) (pc : r.pc = svc.wrapper.sys + 2) (resumed : r.pending = false)
    (advance : After tid xs k r) : At u tid xs r (place r.pc) := by
  rw [pc,wrapper_ret_place _ post]
  exact ⟨k,kind,LimitWords.bytes_transfer (ker.reads _ shown) word,by rw [ite_eq_left ⟨pc,resumed⟩]; exact advance⟩

private def limitIndex : LimitCall → Index
  | .stack => 2 | .core => 3 | .nofile => 4 | .addressSpace => 5 | .data => 6

private def lowByte (v : Nat) := (leBytes 8 v)[0]'(by simp [leBytes])

/-- Each return continuation has a distinct low byte, so both proofs reading
the child's stack slot select the same prlimit64 call. -/
private theorem limit_index {s tid k} (c : LimitCall) (word : Word s tid k)
    (physical : taskBytes s tid 0x4479c8 (leBytes 8 c.ret)) : k = limitIndex c := by
  have eq : lowByte (callPc k + 5) = lowByte c.ret :=
    Option.some.inj ((word 0 (by simp [leBytes])).symm.trans (physical 0 (by simp [leBytes])))
  have unique (a : LimitCall) : ∀ i : Index, lowByte (callPc i + 5) = lowByte a.ret → i = limitIndex a := by
    cases a <;> decide +kernel
  exact unique c k eq

theorem mark_limit {s u tid p j xs k ans es raw} (frame : SetupFrame s tid p)
    (held : Holds rules tid p (.setup j) s) (rows : LimitWords.Rows s tid) (word : Word s tid k)
    (call : KernelData.PendingSyscall s.external tid) (ip : call.entry.returnPoint.rip.toNat = 0x400138)
    (seen : (Edge.mk s (.reply ans) u es).call = some ⟨tid,302,raw,some 0⟩)
    (old : Good tid xs k.val) : Good tid (xs ++ [⟨s,.reply ans,u,es⟩]) (k.val+1) := by
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have inWrap : (entryView call.entry).pc ∈ ChildService.limit.wrapper.pcs := by change call.entry.returnPoint.rip.toNat ∈ _; rw [ip]; decide
  obtain ⟨c,bytes,at_⟩ := (rows _ saved).wrapper inWrap
  have caller := at_.caller saved
  have slot := (caller.arguments call ip).1
  have sp := (frame.path.stack _ saved).1
  change call.entry.context.get .rsp = setupSp call.entry.returnPoint.rip.toNat at sp
  rw [ip] at sp
  change call.entry.context.get .rsp = 0x4479c8 at sp
  rw [sp] at slot
  have eq := limit_index c word slot
  subst k
  have measured : Measured tid ⟨s,.reply ans,u,es⟩ (.limit c) :=
    ⟨⟨raw,seen⟩,LimitWords.site_of_caller c frame held caller bytes rfl seen⟩
  have extend := Seen.mark old measured
  cases c <;> exact extend

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack Sub.ChildExecPath

theorem reply_handler {s u tid answers es} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ result, Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result ∧
      Engine.completeSyscall P s tid result = .next u es := by
  have allow : Engine.seccompVerdict s.external call = .allow := by
    simp [Engine.seccompVerdict,mi.seccomp tid call.task (Option.get_mem call.present)]
  simp only [Engine.step,call.selected,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,allow] at step
  cases run : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
  | ok result => rw [run] at step; exact ⟨result,rfl,step⟩
  | error stop => rw [run] at step; cases stop <;> contradiction

/-- A positive fallthrough of a measured setter implies that the handler and
the actual syscall edge returned zero. Its caller supplies the next history row. -/
theorem setter_reply {s u tid p j xs answers es result val} (svc : ChildService) (post : svc.region = .post)
    (mi : MachineInv s) (frame : SetupFrame s tid p) (ker : KernelPath s u tid)
    (held : Holds rules tid p (.setup j) s) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (num : (Engine.syscallNumber call.entry.context).toNat = svc.wrapper.nr)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (out : result.outcome = .returns val) (done_ : Engine.completeSyscall P s tid result = .next u es) (sign : SetterResult val)
    (mark : ∀ k, service k = svc → Word s tid k → Good tid xs k.val →
      (Edge.mk s (.reply answers) u es).call = some ⟨tid,svc.wrapper.nr,Engine.syscallArguments call.entry.context,some 0⟩ →
      Good tid (xs ++ [⟨s,.reply answers,u,es⟩]) (k.val + 1)) :
    Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have ip := (pending_post svc post held frame.saved.dupNumber call num).2.1
  obtain ⟨k,which,word,good⟩ := pending_history svc post call ip old
  intro r shown
  obtain ⟨resumed,ax,seen⟩ := surviving_return mi call pending ran out done_ shown
  apply returned_history svc post which word ker shown ((kernel_pc ker shown call clean).trans ip) resumed
  intro _ ok
  rw [ax] at ok
  rcases sign with rfl | neg
  · apply mark k which word good
    simpa only [num,show (0 : BitVec 64).toInt = 0 by decide] using seen
  · rw [neg] at ok; contradiction

theorem credential_position {s u tid p j xs answers es result} (kind : Setresid.Kind)
    (mi : MachineInv s) (frame : SetupFrame s tid p) (ker : KernelPath s u tid)
    (held : Holds rules tid p (.setup j) s) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = setresNumber kind)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.completeSyscall P s tid result = .next u es) : Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  obtain ⟨val,out,sign⟩ := credential_sign kind (number ▸ ran)
  apply setter_reply (credentialService kind) (by cases kind <;> rfl) mi frame ker held clean old call pending
    (by rw [number]; cases kind <;> rfl) ran out done_ sign
  intro k svc _ good seen
  cases kind with
  | group =>
    have which := (by decide +kernel : ∀ i : Index, service i = .gid → i = 0) _ svc
    subst k
    exact Seen.mark good (show Measured tid _ .gid from ⟨answers,_,rfl,seen⟩)
  | user =>
    have which := (by decide +kernel : ∀ i : Index, service i = .uid → i = 1) _ svc
    subst k
    exact Seen.mark good (show Measured tid _ .uid from ⟨answers,_,rfl,seen⟩)

theorem limit_position {s u tid p j xs answers es result} (mi : MachineInv s)
    (frame : SetupFrame s tid p) (ker : KernelPath s u tid) (held : Holds rules tid p (.setup j) s)
    (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (rows : LimitWords.Rows s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = 302)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.completeSyscall P s tid result = .next u es) : Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have num : (Engine.syscallNumber call.entry.context).toNat = ChildService.limit.wrapper.nr := by rw [number]; rfl
  have ip := (pending_post .limit rfl held frame.saved.dupNumber call num).2.1
  let view := entryView call.entry
  have saved : taskResume? s tid = some view :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  let args := Prlimit64.Arguments.decode (Engine.syscallArguments call.entry.context)
  have pair : args.newLimit = 0x447bb0 := (frame.path.limits view saved).pair (.inr ⟨rfl,ip⟩)
  have zero : args.oldLimit = 0 := (frame.path.limits view saved).output (.inr ⟨rfl,ip⟩)
  obtain ⟨val,out,sign⟩ := limit_sign zero (fun _ => by change VM.AccessOk _ .read args.newLimit.toNat 16; rw [pair]; exact limit_pair_readable frame.path.storage.memory call) (number ▸ ran)
  apply setter_reply .limit rfl mi frame ker held clean old call pending num ran out done_ sign
  exact fun _ _ word good seen => mark_limit frame held rows word call ip seen good

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation.ExecReplyPathProof

private theorem dup_position {s u tid p j xs answers es}
    (held : Holds rules tid p (.setup j) s) (ker : KernelPath s u tid)
    (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 33) :
    Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have ip := (pending_dup_registers held call nr).1
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have good := old _ saved
  change At s tid xs _ (place call.entry.returnPoint.rip.toNat) at good
  rw [ip] at good
  have q : Quiet tid ⟨s,.reply answers,u,es⟩ := by
    intro c hit who
    subst tid
    obtain ⟨other,look,n,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl hit
    cases Option.some.inj (look.symm.trans pending)
    rw [n,nr]; decide
  intro r shown
  rw [(kernel_pc ker shown call clean).trans ip]
  exact Seen.quiet (show Good tid xs 0 from good) q

private theorem exec_position {h s u w tid p j xs answers es result}
    (inv : Invariant installed h s w) (mi : MachineInv s) (other : tid ≠ pid1)
    (frame : SetupFrame s tid p) (ker : KernelPath s u tid) (next : ¬ Outside u tid)
    (held : Holds rules tid p (.setup j) s) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (old : Positions s tid xs) (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok result)
    (done_ : Engine.completeSyscall P s tid result = .next u es) : Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have num : (Engine.syscallNumber call.entry.context).toNat = ChildService.exec.wrapper.nr := by rw [nr]; rfl
  have ip := (pending_post .exec rfl held frame.saved.dupNumber call num).2.1
  obtain ⟨k,which,word,_⟩ := pending_history .exec rfl call ip old
  have eq := (by decide +kernel : ∀ i : Index, service i = .exec → i = 7) _ which
  subst k
  cases out : result.outcome with
  | executes _ _ => exact (next (executes_outside inv mi other frame.path call nr ran out done_)).elim
  | exits => exact (next (exits_outside out done_)).elim
  | blocked => exact (not_blocked call mi nr ran out).elim
  | restores ctx fp => exact ((KernelFrame.childExecveFilesFilters mi call nr ran).2 ctx fp out).elim
  | returns val =>
    intro r shown
    have resumed := (surviving_return mi call pending ran out done_ shown).1
    exact returned_history .exec rfl which word ker shown ((kernel_pc ker shown call clean).trans ip) resumed
      (fun lt => (by decide : ¬ (7 : Index).val < 7) lt |>.elim)

theorem child_reply_position {h s u w tid p j xs answers es}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (index : outstandingChild h = some tid) (inside : ¬ Outside s tid) (next : ¬ Outside u tid)
    (frame : SetupFrame s tid p) (clean : ∀ t en code, s.external.task? tid = some t → t.phase ≠ .interrupted en code)
    (held : Holds rules tid p (.setup j) s) (old : Positions s tid xs) (rows : LimitWords.Rows s tid)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (step : Engine.step P s (.reply answers) = .next u es) : Positions u tid (xs ++ [⟨s,.reply answers,u,es⟩]) := by
  have kernel := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index inside held step trivial
    Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth
  have ker := kernel.resolve_left next
  obtain ⟨result,ran,done_⟩ := reply_handler src.machine call pending step
  have gate : childExecutable s tid ≠ some 4 := fun h => inside (fun _ _ => .inl h)
  have nums := setup_call_numbers src.machine other held gate call
  simp only [List.mem_cons,List.not_mem_nil,or_false] at nums
  rcases nums with d | uid | gid | limit | exec
  · exact dup_position held ker clean old call pending (BitVec.eq_of_toNat_eq d)
  · exact credential_position .user src.machine frame ker held clean old call pending (BitVec.eq_of_toNat_eq uid) ran done_
  · exact credential_position .group src.machine frame ker held clean old call pending (BitVec.eq_of_toNat_eq gid) ran done_
  · exact limit_position src.machine frame ker held clean old rows call pending (BitVec.eq_of_toNat_eq limit) ran done_
  · exact exec_position inv src.machine other frame ker next held clean old call pending (BitVec.eq_of_toNat_eq exec) ran done_

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
open ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath Sub.ExecIsolation

private theorem born_positions {pre f tid p} (src : SourceFacts pre f.before)
    (birth : Birth pre f tid p) : Positions f.after tid [] := by
  obtain ⟨call,_,nr,t,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have pc := (src.extra.pendingFork _ _ row phase nr).2.1
  intro r shown
  simp only [taskResume?,found,Option.bind_eq_bind,Option.bind_some,parked] at shown
  cases Option.some.inj shown
  change At _ _ [] _ (place call.entry.returnPoint.rip.toNat)
  rw [pc]
  exact Seen.nil

/-- Actual kernel replies and physical child instructions determine the entire
ordered setter history, from a positive fork to any surviving setup point. -/
theorem positions_along {h s w pre f tail tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (spill : ForkWordSrc 0x447a98 0x44e008) (engine : ForkWordSrc 0x44e018 pathAddress)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (inside : ¬ Outside s tid) : Positions s tid tail := by
  obtain ⟨_,forkSrc⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  have atBirth := LimitWords.born_rows forkSrc birth
  refine (setup_history inv src other spill engine cut birth live walk inside
    (fun xs v => Positions v tid xs ∧ LimitWords.Rows v tid) ⟨born_positions forkSrc birth,atBirth⟩ ?_).1
  intro xs k n v e before facts index prior next frame clean held _ ran old
  obtain ⟨s,d,u,es⟩ := e
  obtain ⟨pos,rows⟩ := old
  constructor
  · by_cases own : ∃ a, d = .reply a ∧ (s.external.pendingSyscall? tid).isSome = true
    · obtain ⟨a,rfl,ready⟩ := own
      obtain ⟨call,pending⟩ := Option.isSome_iff_exists.mp ready
      exact child_reply_position before facts other index prior next frame clean held pos rows call pending ran
    · apply quiet_position before facts other index prior next frame clean held pos _ ran
      intro a eq
      cases found : s.external.pendingSyscall? tid with
      | none => rfl
      | some call => exact (own ⟨a,eq,Option.isSome_of_eq_some found⟩).elim
  · intro r shown
    rcases setup_action before facts other index prior next ⟨r,shown⟩ frame held ran with ⟨i,eq,ref⟩ | ⟨same,bytes⟩ | ⟨_,ker⟩
    · exact LimitWords.self_run_rows frame held ref rows (eq ▸ ran) r shown
    · exact (rows _ (same ▸ shown)).reads bytes
    · exact rows.kernel held ker clean r shown

/-- The unique physical caller of the pending exec has completed both
credential setters and all five exact resource-limit setters in order. -/
theorem seen_at_exec {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (spill : ForkWordSrc 0x447a98 0x44e008) (engine : ForkWordSrc 0x44e018 pathAddress)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    {pre f tail p} (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ n ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take n) = some tid)
    (walk : Walk rules tid p f.after tail (.setup 3) s) : Seen tid tail setters := by
  have other : tid ≠ pid1 := fun h => (by decide : ¬ 1 < pid1.val) (h ▸ birth.2.1)
  have saved : taskResume? s tid = some (entryView call.entry) :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have inside := CredentialConfig.inside_of_resume src.machine other walk.last saved
  have positions := positions_along inv src other spill engine cut birth live walk inside
  have frame := (SetupFrame.along_of_exec inv src other spill engine CompleteNoGrowthProof.execNoGrowth
    (Sub.SealSite.ChildGate.outsideKept) cut birth live walk).resolve_left inside
  have ip := (pending_post .exec rfl walk.last frame.saved.dupNumber call (by rw [nr]; rfl)).2.1
  obtain ⟨k,which,_,good⟩ := pending_history .exec rfl call ip positions
  have eq := (by decide +kernel : ∀ i : Index, service i = .exec → i = 7) _ which
  subst k; exact good

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.ImageHistory
