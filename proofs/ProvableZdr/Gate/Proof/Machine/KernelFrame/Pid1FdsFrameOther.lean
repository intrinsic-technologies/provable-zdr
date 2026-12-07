import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1Fds
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Resume
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Handler
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorHandler

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs ForkHistory

/-- Descriptor entries survive a retry, and its file frame traces a surviving
description back to its original status and target. The live init task retains its table. -/
theorem pid1Fds_resume {h s w u tid answers es} (inv : Invariant installed h s w)
    (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Pid1FdsEq s.external u.external := by
  have frame := resume mi step
  obtain ⟨_, _, actor, _, _, _, _, actorFound, _, retried, _⟩ := frame.trace
  obtain ⟨init, found, _, alive, _⟩ := (Fields.Pid1.step_resume inv mi step).pid1Process.task
  have table : ∀ t, s.external.task? pid1 = some t → init.fileTable = t.fileTable := by
    intro t hit
    by_cases same : tid = pid1
    · subst tid
      cases Option.some.inj (hit.symm.trans actorFound)
      exact (retried.self init found).2.1
    · obtain ⟨old, was, kept⟩ := retried.others pid1 init (Ne.symm same) found
      cases Option.some.inj (hit.symm.trans was)
      exact kept.2.1
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  obtain ⟨_, _, body, kernel⟩ := Resume.run_value ran
  obtain ⟨_, _, _, _, rows⟩ := Fields.PeerPages.Retry.growing_descriptors mi.peerPages
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) mi.pid1.noKvm
    mi.sockets (facts.waits tid) body
  rw [← kernel] at rows
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t hit
    exact ⟨init, found, table t hit, fun _ => by simp [Task.holdsResources, alive]⟩
  · intro t tbl hit table
    exact ⟨tbl, by simpa only [KernelData.fileTable?, rows.passive.tables] using table, rfl, rfl⟩
  · intro t tbl fd e f hit table slot opened
    obtain ⟨_, _, _, present⟩ := rows.entries t.fileTable fd e
      ⟨tbl, table, slot, Option.isSome_of_eq_some opened⟩
    obtain ⟨after, now⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨before, was, status, target⟩ := frame.files.opened _ after now
    obtain rfl := Option.some.inj (opened.symm.trans was)
    exact ⟨after, now, status, target⟩
  · intro t tbl fd e f hit table slot now
    exact frame.files.opened _ f now

/-- The child's handler preserves PID 1's table and resources. Matching every
source entry to a surviving file, and tracing each result file back, completes the frame. -/
theorem pid1Fds_peer_files {s tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (entries : ∀ init, s.external.task? pid1 = some init → ∀ fd e,
      TableEntry s.external init.fileTable fd e → TableEntry r.kernel init.fileTable fd e)
    (files : FilesKept s.external r.kernel) : Pid1FdsEq s.external r.kernel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro init hit
    obtain ⟨after, now, same, _⟩ := Sub.GenModel.CallerTable.child_handler_callerTable mi call child ran hit
    exact ⟨after, now, same, Sub.GenModel.CallerTable.child_handler_pid1Resources mi call child ran hit now⟩
  · intro init tbl hit tab
    obtain ⟨_, _, _, preserved⟩ := Sub.GenModel.CallerTable.child_handler_callerTable mi call child ran hit
    exact preserved tab
  · intro init tbl fd e f hit tab slot opened
    obtain ⟨_,_,_,present⟩ := entries init hit fd e ⟨tbl,tab,slot,Option.isSome_of_eq_some opened⟩
    obtain ⟨after,now⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨old,was,status,target⟩ := files.opened _ after now
    cases Option.some.inj (was.symm.trans opened)
    exact ⟨after,now,status,target⟩
  · intro init tbl fd e f hit tab slot now
    exact files.opened _ f now

/-- The descriptor walks cover transfer, memory and process calls. -/
theorem pid1Fds_peer_ordinary {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers)
    (neClose : (Engine.syscallNumber call.entry.context).toNat ≠ 3)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsEq s.external r.kernel := by
  have casesAt : ∀ n ∈ closedReplyNumbers, n ≠ 3 → n ∈ descriptorMemoryCalls ∨
      n ∈ [0,1,19,20] ∨ n ∈ [8,9,42,61,62,230] := by decide
  have desc : DescriptorOps s.external r.kernel := by
    rcases casesAt _ member neClose with n | n | n
    · exact descriptor_memory mi call n ran
    · exact descriptor_transfer mi call n ran
    · exact descriptor_process_calls inv mi call n ran
  apply pid1Fds_peer_files mi call child ran (fun t _ => desc.entries t.fileTable)
  exact (Handlers.closed (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions)
    mi.sockets (callerTargets mi call) (ioctlSite mi call) member ran).1.replied.files

/-- Editing a peer table may release a description. The checked release keeps every
description that PID 1 still holds in its own table. -/
private theorem peer_edit_release {s : KernelState} {tid owner u}
    (mi : MachineInv s) (child : tid ≠ pid1) (actor : s.external.task? tid = some owner)
    (edit : FileTable → FileTable)
    (effect : u = s.external.modifyFileTable owner.fileTable edit ∨
      ∃ file events, (s.external.modifyFileTable owner.fileTable edit).releaseOpenFileCheckedE file =
        .ok (u,events)) : Pid1FdsEq s.external u ∧ VM.NoKvm u := by
  have table := Pid1FdsEq.modifyFileTable_other
    (fun init hit => Ne.symm (mi.childFds.own tid owner init child actor hit)) edit
  have free : VM.NoKvm (s.external.modifyFileTable owner.fileTable edit) :=
    ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩
  rcases effect with rfl | ⟨file,events,release⟩
  · exact ⟨table,free⟩
  · have kept := Pid1FdsEq.releaseOpenFileChecked free (fun id sock h => mi.sockets id sock h) release
    exact ⟨table.trans kept.1,kept.2.1⟩

/-- Close erases the peer slot; dup2 replaces one peer slot. Both may release
the displaced description and both finish with the driver sweep. -/
theorem pid1Fds_peer_close_dup {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (number : Engine.syscallNumber call.entry.context = 3 ∨ Engine.syscallNumber call.entry.context = 33)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsEq s.external r.kernel := by
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  have actor {t} (hit : s.external.currentTask? = some t) : s.external.task? tid = some t := by
    simpa only [KernelData.currentTask?,cur,Option.bind_some] using hit
  rcases number with n | n
  · rw [n] at ran
    obtain ⟨_,last,space,post,body,_,sweep,eq⟩ := Files.dispatch_return
      (body := fun a => Syscalls.Files.Close.execute (.decode a)) rfl ran
    have frame : Pid1FdsEq s.external last.kernel ∧ VM.NoKvm last.kernel := by
      rcases Files.close_run_selected _ body with same | ⟨owner,f,es,selected,release⟩
      · rw [same]; exact ⟨.refl _,mi.pid1.noKvm⟩
      · exact peer_edit_release mi child (actor selected) _ (.inr ⟨f,es,release⟩)
    change Kvm.releaseUnheld space last = .ok ((),post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ frame.2.allKvmReferenced] at sweep
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    exact eq ▸ frame.1
  · rw [n] at ran
    obtain ⟨_,last,space,post,body,_,sweep,eq⟩ := Files.dispatch_return
      (body := fun a => Syscalls.Files.Dup2.execute (.decode a)) rfl ran
    have frame : Pid1FdsEq s.external last.kernel ∧ VM.NoKvm last.kernel := by
      rcases Installs.dup2_run _ body with same | ⟨_,owner,d,_,selected,_,effect⟩
      · rw [same]; exact ⟨.refl _,mi.pid1.noKvm⟩
      · exact peer_edit_release mi child (actor selected) _ effect
    change Kvm.releaseUnheld space last = .ok ((),post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ frame.2.allKvmReferenced] at sweep
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    exact eq ▸ frame.1

open LinuxUser.Syscalls LinuxUser.Syscalls.Files in
private theorem open_other_effect {k rs req} (choice : Open.Choice k rs req)
    (other : ∀ init, k.task? pid1 = some init → init.fileTable ≠ rs.fileTableId) :
    Pid1FdsEq k (Open.effect k rs req choice).kernel := by
  have install {m : KernelData} (tasks : m.tasks = k.tasks) (tables : m.fileTables = k.fileTables)
      (opened : m.openFiles = k.openFiles) (fd f flag) :
      Pid1FdsEq k (m.installOpenFile rs.fileTableId fd f flag) :=
    (Pid1FdsEq.of_tables tasks tables opened).trans (Pid1FdsEq.installOpenFile_other
      (fun t hit => other t (by simpa only [KernelData.task?,tasks] using hit)) _ _ _)
  cases choice with
  | openedExisting res _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split
    · have rows := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
        ProvableZdr.Gate.Proof.ForkHistory.truncateFile_fields) next file 0 rs.credentials
      exact install rows.1 rows.2.1 rows.2.2.1 _ _ _
    · exact install rfl rfl rfl _ _ _
  | created reservation _ _ parent name md _ inode _ =>
    have created (fs : FileSystem) (fd f flag) :
        Pid1FdsEq k (({k with fileSystem := fs} : KernelData).installOpenFile rs.fileTableId fd f flag) :=
      install (m := {k with fileSystem := fs}) rfl rfl rfl fd f flag
    exact created _ _ _ _
  | failed err why =>
    simp only [Open.effect]
    cases why <;> first | exact Pid1FdsEq.of_tables rfl rfl rfl | skip
    all_goals rename_i state
    all_goals cases state <;> first | exact Pid1FdsEq.of_tables rfl rfl rfl | skip
    all_goals
      apply Pid1FdsEq.of_tables
      all_goals first
        | exact ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
            ProvableZdr.Gate.Proof.ForkHistory.truncateFileContents_fields) k _ 0).1
        | exact ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
            ProvableZdr.Gate.Proof.ForkHistory.truncateFileContents_fields) k _ 0).2.1
        | exact ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
            ProvableZdr.Gate.Proof.ForkHistory.truncateFileContents_fields) k _ 0).2.2.1

open LinuxUser.Syscalls LinuxUser.Syscalls.Files in
theorem pid1Fds_peer_open {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    Pid1FdsEq s.external r.kernel := by
  rw [number] at ran
  obtain ⟨v,last,space,post,body,_,sweep,result⟩ := Files.dispatch_return
    (body := fun raw => growingStacks (Open.execute (Open.Arguments.decode raw))) rfl ran
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [result]
  obtain ⟨cur,found,_⟩ := pendingSyscall_lookup call
  apply growing_result (P := fun k => Pid1FdsEq s.external k ∧ k.tasks = s.external.tasks ∧
    k.current = s.external.current) (Q := fun _ k => Pid1FdsEq s.external k) _ _ ⟨.refl _,rfl,rfl⟩ body
  · intro k id a n perm kind h
    refine ⟨h.1.trans (Pid1FdsEq.grow ..), ?_⟩
    unfold StackGrowth.grow
    split <;> exact h.2
  · intro ctx last val ⟨frame,tasks,current⟩ inner
    obtain ⟨rs,choice,⟨_,read⟩,actual,_⟩ := Files.open_run_effect inner
    obtain ⟨_,owner,selected,_,id,_,_,_⟩ := Files.open_resources_of_ok read
    rw [actual]
    apply frame.trans (open_other_effect choice ?_)
    intro init lookup
    rw [id]
    exact Ne.symm (mi.childFds.own tid owner init child
      (by simpa only [KernelData.currentTask?,current,cur,Option.bind_some,KernelData.task?,tasks] using selected)
      (by simpa only [KernelData.task?,tasks] using lookup))

/-- The child census leaves just execve and exit_group outside the descriptor,
ordinary and arch_prctl frames. Completion preserves the same table. -/
theorem pid1Fds_peer_completed {h s w tid answers r u es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s tid r = .next u es)
    (ready : Files.DeliveryReady r.kernel) (noRestore : ∀ ctx fp, r.outcome ≠ .restores ctx fp)
    (lifetime : (Engine.syscallNumber call.entry.context).toNat ∈ [59,231] →
      Pid1FdsEq s.external r.kernel) : Pid1FdsEq s.external u.external := by
  refine Pid1FdsEq.trans ?_ (Pid1FdsEq.TablesOpenEq.completeSyscall ready noRestore completed).toPid1FdsEq
  have casesAt : ∀ n ∈ childGateNumbers ++ Llama2c.allowedNumbers,
      (n ∈ closedReplyNumbers ∧ n ≠ 3) ∨ n = 3 ∨ n = 33 ∨ n = 2 ∨ n = 158 ∨ n ∈ [59,231] := by decide
  rcases casesAt _ (mi.childCalls.pending_number child call) with ord | close | dup | opened | arch | tail
  · exact pid1Fds_peer_ordinary inv mi call child ord.1 ord.2 ran
  · exact pid1Fds_peer_close_dup mi call child (.inl (BitVec.eq_of_toNat_eq close)) ran
  · exact pid1Fds_peer_close_dup mi call child (.inr (BitVec.eq_of_toNat_eq dup)) ran
  · exact pid1Fds_peer_open mi call child (BitVec.eq_of_toNat_eq opened) ran
  · obtain ⟨_,rfl | rfl⟩ := Procs.arch_result mi call (BitVec.eq_of_toNat_eq arch) ran
    · exact .refl _
    · apply Pid1FdsEq.setTask
      exact fun same => (child same).elim
  · exact lifetime tail

/-- Both lifetime handlers maintain descriptor backing. Together with the exact parent
table, that supplies the forward file lookup even when the child retires its table. -/
theorem pid1Fds_peer_lifetime_of_backed {s tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (backed : AllEntriesBacked s.external)
    (numbers : (Engine.syscallNumber call.entry.context).toNat ∈ [59,231]) :
    Pid1FdsEq s.external r.kernel := by
  obtain ⟨_,facts⟩ := mi.procs
  have pair : AllEntriesBacked r.kernel ∧ FilesKept s.external r.kernel := by
    rcases List.mem_cons.mp numbers with nr | last
    · have n : Engine.syscallNumber call.entry.context = 59 := BitVec.eq_of_toNat_eq nr
      exact ⟨(Procs.ExecCall.dispatch_descriptors mi facts call n ran).2.backed backed,
        (childExecveFiles mi call n ran).1.2.2⟩
    · have n : Engine.syscallNumber call.entry.context = 231 :=
        BitVec.eq_of_toNat_eq (List.mem_singleton.mp last)
      exact ⟨(Procs.ExitGroupCall.dispatch_with_descriptors mi facts call n ran).2.2 backed,
        (childExitGroupDeparts mi call n ran).1.files⟩
  apply pid1Fds_peer_files mi call child ran _ pair.2
  rintro init hit fd e ⟨tbl,tab,slot,_⟩
  obtain ⟨_,_,_,table⟩ := Sub.GenModel.CallerTable.child_handler_callerTable mi call child ran hit
  obtain ⟨tbl',tab',descs,_⟩ := table tab
  have slot' : tbl'.descriptors.get? fd = some e := descs ▸ slot
  exact ⟨tbl',tab',slot',pair.1 _ tbl' tab' fd e slot'⟩

/-- A completed syscall of another task preserves PID 1's descriptors. -/
theorem pid1Fds_peer_completed_of_backed {h s w tid answers r u es}
    (inv : Invariant installed h s w) (mi : MachineInv s) (backed : AllEntriesBacked s.external)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (child : tid ≠ pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (completed : Engine.completeSyscall P s tid r = .next u es) : Pid1FdsEq s.external u.external := by
  obtain ⟨⟨_, ready, quiet⟩, _⟩ := handlerKept mi pending ran
  exact pid1Fds_peer_completed inv mi call child ran completed ready quiet
    (pid1Fds_peer_lifetime_of_backed mi call child ran backed)

end ProvableZdr.Gate.Proof.KernelFrame
