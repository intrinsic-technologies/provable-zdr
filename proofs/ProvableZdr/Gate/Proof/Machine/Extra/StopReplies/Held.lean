import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.History
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Stores

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- The exit loop selects its owner temporarily at each iteration. Saved
entries and resources are observed between stages, when the CPU is idle. -/
def paused (s : KernelState) (k : KernelData) : KernelState :=
  {s with external := {k with current := none}}

structure Held (h : List Edge) (s : KernelState) (k : KernelData) : Prop where
  stop : KernelStop (h ++ [⟨s,.reply [],paused s k,[]⟩]) (paused s k)
  noStart : NoStarting k

private theorem memory {h s} {k : KernelData} (stop : KernelStop h s) (noStart : NoStarting s.external)
    (tasks : k.tasks = s.external.tasks) (groups : k.processes = s.external.processes)
    (files : k.openFiles = s.external.openFiles) (socks : k.sockets = s.external.sockets)
    (pipes : k.pipes = s.external.pipes) (ids : k.nextPidIdentity = s.external.nextPidIdentity)
    (exe : ∀ i, (k.space? i).bind (·.executable) = (s.external.space? i).bind (·.executable))
    (args : ∀ id t e w, waitArgs s id t e w → waitArgs {s with external := k} id t e w) : Held h s k := by
  have resources := (Resources.initial stop noStart).tables (u := (paused s k).external) tasks groups files socks pipes ids
  refine ⟨resources.stop stop exe (debug_of_saved (saved_tables (saved_of_stop stop) tasks)
    (fun _ _ _ _ on => by cases on)) ?_ ?_,fun id t c a row => (resources.rows id t row).start c a⟩
  · intro id t e row en
    have prior : s.external.task? id = some t := by simpa only [KernelData.task?,paused,tasks] using row
    exact issued_next (stop.issue _ _ _ prior en) _ ⟨_,prior,en⟩ ⟨_,row,en⟩
  · intro id old new e w _ _ _ _ space _ _ kept
    exact waitArgs_of_space (s := {s with external := k}) (u := paused s k) (congrArg k.space? space.symm) rfl
      (args id old e w kept)

theorem growth {h s k} (stop : KernelStop h s) (noStart : NoStarting s.external)
    (grows : KernelFrame.Grows s.external k) : Held h s k := by
  have frame := CopyGrowth.kernel_after_growth grows
  have quiet := grows.quiet
  exact memory stop noStart quiet.tasks quiet.processes (by rw [frame]) (by rw [frame])
    (by rw [frame]) rfl quiet.exe (fun _ _ _ _ args => CopyGrowth.waitArgs_after_growth grows args)

theorem Held.stores {h s k u} (held : Held h s k) (write : KernelFrame.StoreEdits k u) : Held h s u := by
  have quiet := storeQuiet write
  have frame := Procs.MemoryFrame.of_stores write
  have stop := memory (k := u) held.stop held.noStart quiet.tasks quiet.processes
    (by cases frame; rfl) (by cases frame; rfl) (by cases frame; rfl) (by cases frame; rfl) quiet.exe
    (fun id t e w args => waitArgs_stores (s := s) write (waitArgs_of_space (s := paused s k) rfl rfl args))
  exact ⟨collapse stop.stop,stop.noStart⟩

theorem Held.commit {h s k} (held : Held h s k) (pid : ProcessId) (proc : Process) (status : ExitStatus) :
    Held h s (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  let staged := VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)
  have initial := (Resources.initial held.stop held.noStart).tables (u := k) rfl rfl rfl rfl rfl rfl
  have res := initial.groupExit pid proc status
  have clear := group_saved k pid proc status (k.threadsInOrder pid) (saved_of_stop held.stop)
  have kept : ChildKept k staged := by
    let prepared := {k with pendingExecs := k.pendingExecs.filter fun t _ =>
      !((k.task? t).any (fun (member : Task) => member.process == pid))}
    let actual := proc.groupExit.getD status
    let marked := prepared.modifyProcess pid (fun p => {p with groupExit := some actual})
    have start : ChildKept k marked :=
      ChildKept.same rfl rfl rfl rfl rfl (fun none => execs_filter_isEmpty _ _ none)
    have rows := start.trans ((privconst% ProvableZdr.Gate.Proof.Machine.ChildKept
      ProvableZdr.Gate.Proof.ChildKept.group_threads) marked (k.threadsInOrder pid) actual)
    exact ⟨rows.exe,rows.tables,rows.files,rows.tasks,fun _ _ _ _ _ on => by cases on⟩
  have stored := KernelFrame.Stored.groupExit k pid proc status (k.threadsInOrder pid)
  refine ⟨collapse (m := paused s k) (a := []) (b := []) (es := []) (fs := [])
    (res.stop (u := paused s staged) held.stop kept.exe (debug_of_saved clear (fun _ _ _ _ on => by cases on))
      (fun _ _ _ row en => issue_of_task_rows held.stop _ _ kept.tasks row en) ?_),
    fun id t c a row => (res.rows id t row).start c a⟩
  intro id old new e w _ _ _ _ space _ _ args
  have disk := congrArg KernelData.fileSystem stored.fields
  apply waitArgs_of_space (s := paused s k) (u := paused s staged) _ disk args
  change staged.spaces.get? _ = k.spaces.get? _
  rw [show staged.spaces = k.spaces from stored.spaces,space]

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies
