import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryRows
import LinuxUserProofs.VM.Close
import ProvableZdr.Gate.LinuxLemmas.Close

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

def pipeAt (files : OpenFileTable) (fd : OpenFileId) :=
  (files.openFiles.get? fd).any (fun opened => opened.target.testPipe matches .is _)

theorem pipeAt_epolls (files : OpenFileTable) (edit : Epoll.State → Epoll.State) (fd : OpenFileId) :
    pipeAt (files.mapEpolls edit) fd = pipeAt files fd := by
  simp only [pipeAt, OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases files.openFiles[fd]? with
  | none => rfl
  | some f => cases f with | mk target offset status => cases target <;> rfl

/-- Each blocked pipe operand holds its description in addition to any ordinary
descriptor referencing it. This excludes removing the pipe of a surviving waiter. -/
theorem held_by_wait {k : KernelData} {tid t e w fd} (row : k.task? tid = some t)
    (phase : t.phase = .blocked e w) (mem : fd ∈ w.references) : k.openFileHeld fd = true := by
  have waits : k.tasks.toList.any (fun pair => pair.2.heldWait.any (·.references.contains fd)) = true := by
    apply List.any_eq_true.mpr
    refine ⟨(tid, t), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row, ?_⟩
    simpa [Task.heldWait, phase] using mem
  exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr waits)))

/-- Other open descriptions may change or disappear; validity only reads the
pipe descriptions held by the blocked gate tasks. -/
theorem files_facts {k : KernelData} {child} (old : Facts k child) (files : OpenFileTable)
    (keeps : ∀ fd, k.openFileHeld fd = true → pipeAt files fd = pipeAt k.openFiles fd) :
    Facts {k with openFiles := files} child := by
  let u := {k with openFiles := files}
  change Facts u child
  refine ⟨old.domain.of_domains (fun _ m => m) (fun _ m => m), ?_, old.groups,
    old.fork.of_tables rfl rfl rfl, old.parents.of_processes rfl, old.leaders.of_tables rfl,
    old.noNotification, old.initParent.of_processes rfl, old.waits.of_tasks rfl⟩
  have v := old.tasks
  unfold KernelData.tasksValid at v ⊢
  refine Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp v).1, List.all_eq_true.mpr ?_⟩
  rintro ⟨tid,t⟩ mem
  have was := List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 (tid,t) mem
  have found : k.task? tid = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  have ok (e w) (phase : t.phase = .blocked e w) : u.taskWaitValid w = k.taskWaitValid w := by
    have held (fd) (inside : fd ∈ w.references) := keeps fd (held_by_wait found phase inside)
    have gate := old.waits tid t e w found phase
    cases w <;> first
      | rfl
      | contradiction
      | exact False.elim gate
      | exact held _ (List.mem_singleton_self _)
      | (change (pipeAt files _ && _ && _ && _) = (pipeAt k.openFiles _ && _ && _ && _); rw [held _ (List.mem_singleton_self _)])
  dsimp only at was ⊢
  cases phase : t.phase <;> simp only [phase] at was ⊢ <;> first | exact was | rwa [ok _ _ phase]

theorem epoll_facts {k : KernelData} {child} (old : Facts k child) (f : Epoll.State → Epoll.State) :
    Facts {k with openFiles := k.openFiles.mapEpolls f} child :=
  files_facts old _ (fun fd _ => pipeAt_epolls _ _ fd)

private theorem erased_facts {k : KernelData} {child} (old : Facts k child)
    {fd : OpenFileId} (unused : k.openFileHeld fd ≠ true) :
    Facts {k with openFiles := k.openFiles.erase fd} child := by
  apply files_facts old
  intro key held
  have ne : fd ≠ key := by rintro rfl; exact unused held
  unfold OpenFileTable.erase
  rw [pipeAt_epolls]
  simp [pipeAt, Std.TreeMap.getElem?_erase, ne]

private theorem resources {k : KernelData} {child fd} (old : Facts k child) (free : VM.NoKvm k)
    (unused : k.openFileHeld fd ≠ true) : Facts (VM.releasedFileResources k fd) child := by
  have erased := erased_facts old unused
  simp only [VM.releasedFileResources, VM.releaseDriver_noKvm free fd]
  have pipes (g : KernelData) (x : Facts g child) : Facts g.dropUnopenedPipes child :=
    ⟨x.domain.of_domains (fun _ m => m) (fun _ m => m), x.tasks, x.groups, x.fork.of_tables rfl rfl rfl,
      x.parents.of_processes rfl, x.leaders.of_tables rfl, x.noNotification, x.initParent.of_processes rfl,
      x.waits.of_tasks rfl⟩
  apply pipes
  repeat' split
  all_goals first | exact erased | exact epoll_facts (epoll_facts erased _) _

theorem release_file {k u : KernelData} {child fd es}
    (old : Facts k child) (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFileCheckedE fd = .ok (u, es)) : Facts u child ∧ VM.NoKvm u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact ⟨old, free⟩
  · rename_i unused
    have base := resources old free unused
    have noKvm := (VM.releasedFileResources_kept free fd).noKvm
    -- The release either erases the released description's socket or keeps the socket table.
    split
    all_goals first
      | exact ⟨base, noKvm⟩
      | exact ⟨⟨base.domain.of_domains (fun _ m => m) (fun _ m => m), base.tasks, base.groups,
          base.fork.of_tables rfl rfl rfl, base.parents.of_processes rfl, base.leaders.of_tables rfl,
          base.noNotification, base.initParent.of_processes rfl, base.waits.of_tasks rfl⟩,
          ⟨noKvm.files, noKvm.vms⟩⟩

theorem release_many {k u : KernelData} {child files es}
    (old : Facts k child) (free : VM.NoKvm k) (sockets : OnlyVsockSockets k)
    (ran : k.releaseOpenFilesChecked files = .ok (u, es)) : Facts u child ∧ VM.NoKvm u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  have all := KernelData.releaseFold_rec (fun g => Facts g child ∧ VM.NoKvm g ∧ OnlyVsockSockets g)
    ⟨old, free, sockets⟩ (fun g file v prior gap eq => by
      obtain ⟨facts, safe, socks⟩ := prior
      subst eq
      have run : g.releaseOpenFileCheckedE file =
          .ok (g.releaseOpenFile file, KernelData.releaseOutputs g (g.releaseOpenFile file)) :=
        (KernelData.releaseOpenFileCheckedE_of_gap gap).trans rfl
      obtain ⟨facts', safe'⟩ := release_file facts safe socks run
      -- A socket the released state holds was already there (`releaseOpenFile_socket?`).
      exact ⟨facts', safe', fun id sock found => socks id sock (KernelData.releaseOpenFile_socket? found)⟩) fold
  exact ⟨all.1, all.2.1⟩

end ProvableZdr.Gate.Proof.Procs.Retry
