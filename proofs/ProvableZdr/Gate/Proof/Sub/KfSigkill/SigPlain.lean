import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigHandlers
import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.ProcessClock
import ProvableZdr.Gate.Proof.Machine.ProcessMappings
import ProvableZdr.Gate.Proof.Machine.ProcessConnect
import ProvableZdr.Gate.Proof.Machine.ProcessTaskCalls
import ProvableZdr.Gate.Proof.Machine.ProcessSeek
import ProvableZdr.Gate.Proof.Machine.ProcessIoctl
import ProvableZdr.Gate.Proof.Machine.ProcessArch
import ProvableZdr.Gate.Proof.Files.DupDispatch
import ProvableZdr.Gate.Proof.Machine.KernelFrame.LimitChange
import ProvableZdr.Gate.Proof.Machine.ChildHandlers

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open ProvableZdr.Gate.Proof

private theorem waits_growing {α : Type} {origin : KernelData} {body : SysM α}
    {ctx next v} (prior : Coverage.WaitsKept origin ctx.kernel)
    (keep : ∀ {ctx next v}, Coverage.WaitsKept origin ctx.kernel →
      body.run ctx = .ok (v,next) → Coverage.WaitsKept origin next.kernel)
    (ran : (growingStacks body).run ctx = .ok (v,next)) :
    Coverage.WaitsKept origin next.kernel := by
  apply Walk.retry_exit (P := fun u => Coverage.WaitsKept origin u)
    (grows := by
      intro g id start count perm kind h
      exact Coverage.WaitsKept.trans h (by
        unfold StackGrowth.grow
        split <;> exact .same rfl))
    (keep := keep) prior ran

private theorem waits_returning {origin : KernelData} {nr : BitVec 64}
    {body : RawArguments → SysM (BitVec 64)}
    (keep : ∀ raw, Files.WriteActions.KernelKeeps
      (fun u => Coverage.WaitsKept origin u) (body raw))
    {raw answers cpu r}
    (which : catalog.lookup nr = some (Handler.returning fun raw => growingStacks (body raw)))
    (done : Syscalls.execute origin nr raw answers cpu = .ok r) :
    Coverage.WaitsKept origin r.kernel := by
  obtain ⟨v,last,space,post,bodyRan,ret,sweep,eq⟩ := Files.dispatch_return which done
  rw [eq]
  exact (waits_growing (.same rfl) (fun prior run => keep raw prior run) bodyRan).trans
    (.same (Files.driver_tasks sweep))

private theorem waits_returning_plain {origin : KernelData} {nr : BitVec 64}
    {body : RawArguments → SysM (BitVec 64)}
    (keep : ∀ raw, Files.WriteActions.KernelKeeps
      (fun u => Coverage.WaitsKept origin u) (body raw))
    {raw answers cpu r}
    (which : catalog.lookup nr = some (Handler.returning (fun raw => body raw)))
    (done : Syscalls.execute origin nr raw answers cpu = .ok r) :
    Coverage.WaitsKept origin r.kernel := by
  obtain ⟨v,last,space,post,bodyRan,ret,sweep,eq⟩ := Files.dispatch_return which done
  rw [eq]
  exact (keep raw (.same rfl) bodyRan).trans (.same (Files.driver_tasks sweep))

private theorem waits_memory {k u : KernelData} (frame : Procs.MemoryFrame k u) :
    Coverage.WaitsKept k u := by
  cases frame
  exact .same rfl

private theorem waits_mmap_keep {origin : KernelData} (args : Memory.Mmap.Arguments) :
    Files.WriteActions.KernelKeeps (fun u => Coverage.WaitsKept origin u)
      (Memory.Mmap.execute args) :=
  Procs.MmapCall.body_preserves
    (fun h frame => Coverage.WaitsKept.trans h (waits_memory frame))
    (fun h file => Coverage.WaitsKept.trans h (Coverage.WaitsKept.same
      (congrArg (fun p => p.1) ((privconst% ProvableZdr.Gate.Proof.Files.OpenTables
        ProvableZdr.Gate.Proof.Files.sync) _ file)))) args

private theorem waits_prlimit_keep {origin : KernelData} (args : Prlimit64.Arguments) :
    Files.WriteActions.KernelKeeps (fun u => Coverage.WaitsKept origin u)
      (Prlimit64.execute args) :=
  KernelFrame.prlimit_body
    (copy := fun copied h => Coverage.WaitsKept.trans h
      (Coverage.WaitsKept.same (copyToUser_tasks copied)))
    (set_limit := fun _ _ _ _ h => Coverage.WaitsKept.trans h (.same rfl)) args

private theorem waits_mapping_keep {origin : KernelData} (args : Memory.Mprotect.Arguments) :
    Files.WriteActions.KernelKeeps (fun u => Coverage.WaitsKept origin u)
      (Memory.Mprotect.execute args) :=
  Procs.protect_body_preserves (memory := fun h frame =>
    Coverage.WaitsKept.trans h (waits_memory frame)) args

private theorem waits_unmap_keep {origin : KernelData} (args : Memory.Munmap.Arguments) :
    Files.WriteActions.KernelKeeps (fun u => Coverage.WaitsKept origin u)
      (Memory.Munmap.execute args) :=
  Procs.unmap_body_preserves (memory := fun h frame =>
    Coverage.WaitsKept.trans h (waits_memory frame)) args

private theorem waits_brk_keep {origin : KernelData} (args : Memory.Brk.Arguments) :
    Files.WriteActions.KernelKeeps (fun u => Coverage.WaitsKept origin u)
      (Memory.Brk.execute args) :=
  Procs.break_body_preserves (memory := fun h frame =>
    Coverage.WaitsKept.trans h (waits_memory frame)) args

private theorem waits_seek_keep {origin : KernelData} (args : Files.Lseek.Arguments) :
    Files.WriteActions.KernelKeeps (fun u => Coverage.WaitsKept origin u)
      (Files.Lseek.execute args) :=
  Procs.Seek.body_preserves
    (update := fun h _ _ => Coverage.WaitsKept.trans h (.same rfl)) args

private theorem setter_tid (ptr : BitVec 64) :
    SetterFrame.Action (SetTidAddress.execute ptr) := by
  unfold SetTidAddress.execute
  repeat' first
    | with_reducible exact SetterFrame.current
    | with_reducible apply SetterFrame.modify_current
      intro t
      rfl
    | signal_setter_step

private theorem sleep_waits {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 230 raw answers cpu = .ok r) :
    OthersWait owner k r.kernel := by
  let S := fun g : KernelData => g.current = some owner ∧ OthersWait owner k g
  have same {g u : KernelData} (old : S g) (tasks : u.tasks = g.tasks)
      (current : u.current = g.current) : S u :=
    ⟨current.trans old.1, OthersWait.trans old.2 (OthersWait.of_tasks tasks)⟩
  have change {g : KernelData} {q : Tid} (old : S g) (sel : g.current = some q)
      (t : Task) : S (g.setTask q t) := by
    obtain rfl : q = owner := Option.some.inj (sel.symm.trans old.1)
    exact ⟨old.1, OthersWait.trans old.2 (OthersWait.setOwner g t)⟩
  have handler : Execs.Outcomes S (fun _ => S) (Time.Nanosleep.execute (.decode raw)) := by
    refine Procs.sleep_outcomes (S := S) (T := fun _ => S) _ (fun _ _ old => old) ?_ ?_ ?_
    · intro ctx last v old run
      obtain ⟨_, _, sel, _, kernel⟩ := Contracts.Attempt.modifyCurrentTask_run run
      exact kernel ▸ change old sel _
    · intro clock ctx last v old run
      obtain ⟨time, kernel⟩ := Contracts.Sink.read_time_kernel run
      exact kernel ▸ same old rfl rfl
    · intro timer ctx last v old run
      obtain ⟨_, _, _, _, sel, _, _, kernel⟩ := Contracts.Attempt.block_run_frame run
      exact kernel ▸ change old sel _
  have which : catalog.lookup 230 = some (fun raw =>
      growingStacks (Time.Nanosleep.execute (.decode raw))) := rfl
  have initial : S k := ⟨selected, OthersWait.refl owner k⟩
  exact (Walk.dispatch_rel (R := S) (post := fun _ => True) which (fun body => ⟨
    Installs.retry_fields (P := S) (Q := S)
      (fun g a b c d e old => same old (Quiet.grow g a b c d e).tasks
        (Quiet.grow g a b c d e).current)
      handler initial body, trivial⟩)
    (fun old quiet => same old quiet.tasks quiet.current) ran).1.2

private theorem connect_waits {owner : Tid} {k : KernelData} {raw answers cpu r}
    (sockets : OnlyVsockSockets k) (selected : k.current = some owner)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) :
    OthersWait owner k r.kernel := by
  let S := fun g : KernelData => g.current = some owner ∧ OthersWait owner k g
  have returned : ∀ (_ : BitVec 64) {g : KernelData}, S g → S g := fun _ _ old => old
  have setState (id st) : Files.WriteActions.KernelKeeps S
      ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState) id st) := by
    rintro _ _ _ old ⟨⟩
    exact old
  have park (file) : Execs.Outcomes S (fun _ => S) (block (.socket (.vsock (.connect file)))) := by
    intro ctx last out old run
    obtain ⟨_, tid, t, en, sel, _, _, kernel⟩ := Contracts.Attempt.block_run_frame run
    have ownerEq : tid = owner := Option.some.inj (sel.symm.trans old.1)
    subst tid
    rw [kernel]
    exact ⟨old.1, OthersWait.trans old.2 (OthersWait.setOwner _ _)⟩
  have bodyKeep : Execs.Outcomes (fun g => S g ∧ OnlyVsockSockets g) (fun _ => S)
      (Socket.Connect.execute (Socket.Connect.Arguments.decode raw)) :=
    Procs.ConnectCall.body_preserves (S := S) (Q := fun _ g => S g) returned setState park
      (Socket.Connect.Arguments.decode raw)
  have which : catalog.lookup 42 = some (fun raw => growingStacks
      (Socket.Connect.execute (Socket.Connect.Arguments.decode raw))) := rfl
  have initial : S k := ⟨selected, OthersWait.refl owner k⟩
  exact (Walk.dispatch_rel (R := S) (post := fun _ => True) which (fun body => ⟨
    Walk.retry_exit (P := fun g => S g ∧ OnlyVsockSockets g) (Q := fun _ g => S g)
      (grows := by
        intro g id start count perm kind h
        unfold StackGrowth.grow
        split <;> exact ⟨⟨h.1.1, OthersWait.trans h.1.2 (OthersWait.of_tasks rfl)⟩, h.2⟩)
      (keep := fun prior run => bodyKeep prior run) ⟨initial, sockets⟩ body, trivial⟩)
    (fun {mid u} old quiet =>
      ⟨quiet.current.trans old.1, OthersWait.trans old.2 (OthersWait.of_tasks quiet.tasks)⟩) ran).1.2

private theorem credential_waits {owner : Tid} {k : KernelData} {nr : BitVec 64}
    {raw answers cpu r} (kind : Setresid.Kind)
    (which : catalog.lookup nr = some (Handler.returning (Setresid.execute kind)))
    (selected : k.current = some owner)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) :
    OthersWait owner k r.kernel := by
  have creds (f : Task → Credentials) : Files.WriteActions.KernelKeeps
      (fun g : KernelData => g.current = some owner ∧ OthersWait owner k g)
      (modifyCurrentTask fun t => {t with credentials := f t}) := by
    intro ctx next value old run
    obtain ⟨tid, t, sel, _, kernel⟩ := Contracts.Attempt.modifyCurrentTask_run run
    have ownerEq : tid = owner := Option.some.inj (sel.symm.trans old.1)
    subst tid
    rw [kernel]
    exact ⟨old.1, OthersWait.trans old.2 (OthersWait.setOwner _ _)⟩
  let S := fun g : KernelData => g.current = some owner ∧ OthersWait owner k g
  have initial : S k := ⟨selected, OthersWait.refl owner k⟩
  have bodyKeep : Files.WriteActions.KernelKeeps S (Setresid.execute kind raw) :=
    Procs.setresid_preserves (S := S) kind raw creds
  exact (Walk.dispatch_rel (R := S) (post := fun _ => True) which
    (fun {last out} body => by
      obtain ⟨_, accepted, _⟩ := Walk.returning_run body
      exact ⟨bodyKeep initial accepted, trivial⟩)
    (fun {mid u} old quiet =>
      ⟨quiet.current.trans old.1, OthersWait.trans old.2 (OthersWait.of_tasks quiet.tasks)⟩)
    ran).1.2

theorem handler_293_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 293 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.PipeCreate.dispatch ran
  have tasks := (privconst% ProvableZdr.Gate.Proof.Machine.CallPolicyParentWait
    ProvableZdr.Gate.Proof.CallPolicy.pipeDispatchTasks) ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_tasks tasks)

theorem handler_41_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (family : raw.arg1 = 40) (kind : raw.arg2 = 0x80001) (protocol : raw.arg3 = 0)
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 41 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.SocketCreate.dispatch family kind protocol ran
  have tasks := (privconst% ProvableZdr.Gate.Proof.Machine.CallPolicyParentWait
    ProvableZdr.Gate.Proof.CallPolicy.socketDispatchTasks) ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_tasks tasks)

theorem handler_318_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 318 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.Random.dispatch ran
  have waits : Coverage.WaitsKept k r.kernel := by
    obtain ⟨tasks,procs,_⟩ := Files.getrandom_dispatch_processes ran
    exact .same tasks
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_kept waits)

theorem handler_302_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 302 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.prlimit ran
  have waits : Coverage.WaitsKept k r.kernel :=
    waits_returning (origin := k) (nr := 302)
      (body := fun raw => Prlimit64.execute (Prlimit64.Arguments.decode raw))
      (fun raw => waits_prlimit_keep (Prlimit64.Arguments.decode raw)) rfl ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_kept waits)

theorem handler_9_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 9 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.MmapCall.dispatch ran
  have waits : Coverage.WaitsKept k r.kernel :=
    waits_returning_plain (origin := k) (nr := 9)
      (body := fun raw => Memory.Mmap.execute (Memory.Mmap.Arguments.decode raw))
      (fun raw => waits_mmap_keep (Memory.Mmap.Arguments.decode raw)) rfl ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_kept waits)

theorem handler_10_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 10 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.VirtualMemory.dispatch (.inl rfl) ran
  have waits : Coverage.WaitsKept k r.kernel :=
    waits_returning_plain (origin := k) (nr := 10)
      (body := fun raw => Memory.Mprotect.execute (Memory.Mprotect.Arguments.decode raw))
      (fun raw => waits_mapping_keep (Memory.Mprotect.Arguments.decode raw)) rfl ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_kept waits)

theorem handler_11_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 11 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.VirtualMemory.dispatch (.inr (.inl rfl)) ran
  have waits : Coverage.WaitsKept k r.kernel :=
    waits_returning_plain (origin := k) (nr := 11)
      (body := fun raw => Memory.Munmap.execute (Memory.Munmap.Arguments.decode raw))
      (fun raw => waits_unmap_keep (Memory.Munmap.Arguments.decode raw)) rfl ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_kept waits)

theorem handler_12_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 12 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.VirtualMemory.dispatch (.inr (.inr rfl)) ran
  have waits : Coverage.WaitsKept k r.kernel :=
    waits_returning_plain (origin := k) (nr := 12)
      (body := fun raw => Memory.Brk.execute (Memory.Brk.Arguments.decode raw))
      (fun raw => waits_brk_keep (Memory.Brk.Arguments.decode raw)) rfl ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_kept waits)

theorem handler_230_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 230 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.SleepCall.dispatch ran
  exact SigStep.of_setter_owner fr (sleep_waits selected ran)

theorem handler_42_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (sockets : OnlyVsockSockets k) (selected : k.current = some owner)
    (ran : Syscalls.execute k 42 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.VsockCall.dispatch sockets ran
  exact SigStep.of_setter_owner fr (connect_waits sockets selected ran)

theorem handler_34_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 34 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have which : catalog.lookup 34 = some (fun _ => Pause.execute) := rfl
  apply sig_dispatch which (done := ran)
  intro last out body
  obtain ⟨_, tid, t, en, sel, found, phase, kernel⟩ := Contracts.Attempt.block_run_frame body
  have ownerEq : tid = owner := Option.some.inj (sel.symm.trans selected)
  subst tid
  rw [kernel]
  exact SigStep.setOwner found _ rfl (fun _ mem => .inl mem)
    (fun _ w eq => by simp [Task.exitWork] at eq)
    (fun h => by simp [Task.exitWork, phase] at h)

theorem handler_33_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (sockets : OnlyVsockSockets k) (selected : k.current = some owner)
    (ran : Syscalls.execute k 33 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have placement : ∀ {ctx next : Context} {v},
      (Files.Dup2.execute (Files.Dup2.Arguments.decode raw)).run ctx = .ok (v,next) →
      next.kernel = ctx.kernel ∨ ∃ table fd entry,
        let installed := ctx.kernel.modifyFileTable table (·.insert fd entry)
        next.kernel = installed ∨ ∃ old es, installed.releaseOpenFileCheckedE old = .ok (next.kernel,es) := by
    intro ctx next v body
    exact Files.Dup.body _ body
  have frame := dup2_dispatch_from_placement placement sockets ran
  have tables := Files.dup2_dispatch sockets ran
  exact SigStep.of_setter_owner frame.1 (OthersWait.of_tasks tables.1.tasks)

theorem handler_117_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 117 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have frame : SetterFrame k r.kernel := by
    obtain ⟨processes, views, _, _⟩ := CredentialFrame.dispatch (.inl rfl) ran
    refine ⟨views, ?_⟩
    have eq := congrArg Prod.fst processes
    change r.kernel.processes = k.processes at eq
    intro q
    simpa only [KernelData.process?, eq]
  exact SigStep.of_setter_owner frame (credential_waits .user rfl selected ran)

theorem handler_119_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 119 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have frame : SetterFrame k r.kernel := by
    obtain ⟨processes, views, _, _⟩ := CredentialFrame.dispatch (.inr rfl) ran
    refine ⟨views, ?_⟩
    have eq := congrArg Prod.fst processes
    change r.kernel.processes = k.processes at eq
    intro q
    simpa only [KernelData.process?, eq]
  exact SigStep.of_setter_owner frame (credential_waits .group rfl selected ran)

theorem handler_2_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have tables := Files.open_dispatch_process_tables ran
  exact SigStep.of_tables tables.1 tables.2.2.2.1

theorem handler_3_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (sockets : OnlyVsockSockets k) (selected : k.current = some owner)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have same := (ProcOpen.close_dispatch_frames sockets ran).1
  have tasks : r.kernel.tasks = k.tasks := congrArg Prod.snd same
  have procs : r.kernel.processes = k.processes := congrArg (fun x => x.1.1) same
  exact SigStep.of_tables tasks procs

theorem handler_8_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 8 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.Seek.dispatch_all ran
  have waits : Coverage.WaitsKept k r.kernel :=
    waits_returning_plain (origin := k) (nr := 8)
      (body := fun raw => Files.Lseek.execute (Files.Lseek.Arguments.decode raw))
      (fun raw => waits_seek_keep (Files.Lseek.Arguments.decode raw)) rfl ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_kept waits)

theorem handler_218_sig {owner : Tid} {k : KernelData} {raw answers cpu r}
    (selected : k.current = some owner)
    (ran : Syscalls.execute k 218 raw answers cpu = .ok r) : SigStep owner k r.kernel := by
  have fr := SetterFrame.returning
    (k := k) (nr := 218) (raw := raw) (answers := answers) (cpu := cpu) (result := r)
    (body := fun a : RawArguments => SetTidAddress.execute a.arg1)
    (which := (show catalog.lookup 218 = some
      (Handler.returning (fun a : RawArguments => SetTidAddress.execute a.arg1)) from rfl))
    (footprint := setter_tid raw.arg1) ran
  have waits : Coverage.WaitsKept k r.kernel :=
    waits_returning_plain (origin := k) (nr := 218)
      (body := fun raw => SetTidAddress.execute raw.arg1)
      (fun raw => Procs.tid_address_preserves (S := fun u => Coverage.WaitsKept k u)
        raw.arg1 (fun h run => by
          obtain ⟨tid, t, _, found, kernel⟩ := Contracts.Attempt.modifyCurrentTask_run run
          rw [kernel]
          exact Coverage.WaitsKept.trans h (.setTask found (fun _ _ blocked => blocked)))) rfl ran
  exact SigStep.of_setter_owner fr.1 (OthersWait.of_kept waits)

end ProvableZdr.Gate.Proof.KfSigkill
