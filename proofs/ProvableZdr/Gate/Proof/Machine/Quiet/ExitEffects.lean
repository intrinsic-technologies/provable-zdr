import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContextExit

namespace ProvableZdr.Gate.Proof.Quiet.ExitEffects
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Files.WriteActions KernelFrame

/-- Exit can store the robust-list and child-TID words, release the departing thread's
resources, and change its task or process accounting. Exec completion also installs a
loader image in a fresh space, on fresh backing; `loaded` is the image's file and ELF
interpreter. -/
inductive Edit : KernelData → KernelData → Prop where
  | tables {k u} : ExitNotify.resources u = ExitNotify.resources k → Edit k u
  | stores {k u} : StoreEdits k u → Edit k u
  | release {k u : KernelData} {t es} : k.releaseDepartedE [t] = .ok (u,es) → Edit k u
  | install {k u : KernelData} (layout : Loader.Layout) (exe : Loader.Executable) (input : Loader.Input)
      (choice : Loader.Choice) (loaded : Option FileId × Option Loader.Interpreter) (sid : AddressSpaceId) :
      u.fileSystem = k.fileSystem →
      u.backing = (layout.image exe input choice k.backing loaded.1 loaded.2).backing →
      u.spaces = k.spaces.insert sid (layout.image exe input choice k.backing loaded.1 loaded.2).space →
      u.openFiles = k.openFiles → u.drivers.kvm = k.drivers.kvm → u.pipes = k.pipes → Edit k u
  | trans {k m u} : Edit k m → Edit m u → Edit k u

abbrev Keeps (base : KernelData) {α} (body : SysM α) := KernelKeeps (Edit base) body

private theorem of_context_edit {k u} (edits : Pid1Entries.FsContextExit.Edit k u) : Edit k u := by
  induction edits with
  | tables eq => exact .tables (congrArg Prod.fst eq)
  | stores frame => exact .stores frame
  | release run => exact .release run
  | install layout exe input choice file sid fs backing spaces opened kvm pipes _ _ =>
    exact .install layout exe input choice file sid fs backing spaces opened kvm pipes
  | trans _ _ a b => exact a.trans b

private theorem of_context_walk {base : KernelData} {α : Type} {body : SysM α}
    (walk : ∀ k, Pid1Entries.FsContextExit.Keeps k body) : Keeps base body :=
  fun {ctx} _ _ old ran => old.trans (of_context_edit (walk ctx.kernel (.tables rfl) ran))

theorem retarget (k : KernelData) (tid t mask) :
    ExitNotify.resources (k.retargetSignals tid t mask) = ExitNotify.resources k :=
  congrArg Prod.fst (Pid1Entries.FsContextExit.retarget k tid t mask)

theorem beginThread (k : KernelData) (tid task status pf) :
    ExitNotify.resources (Exit.beginThread k tid task status pf) = ExitNotify.resources k :=
  congrArg Prod.fst (Pid1Entries.FsContextExit.beginThread k tid task status pf)

theorem advance (base : KernelData) (work : Task.ExitWork) (clear : Option Bool) : Keeps base (Exit.advance work clear) :=
  of_context_walk (fun k => Pid1Entries.FsContextExit.advance k work clear)

theorem stages (base : KernelData) (tid : Tid) (stages : List Task.ExitStage) (clear : Option Bool) :
    Keeps base (Exit.runStages tid stages clear) :=
  of_context_walk (fun k => Pid1Entries.FsContextExit.stages k tid stages clear)

theorem fatal (base : KernelData) (pid : ProcessId) (status : ExitStatus) : Keeps base (Exit.fatal pid status) :=
  of_context_walk (fun k => Pid1Entries.FsContextExit.fatal k pid status)

/-- `exit_group`: commit the group exit, then run every member's exit stages. -/
theorem group (base : KernelData) (status : BitVec 32) : Keeps base (Exit.group status) :=
  of_context_walk (fun k => Pid1Entries.FsContextExit.group k status)

/-- Exec completion: reparenting, exit cleanup, then a loader death or the image install and
the release of the old memory. -/
theorem execComplete (base : KernelData) (work : PendingExec) : Keeps base (Execve.complete work) :=
  of_context_walk (fun k => Pid1Entries.FsContextExit.execComplete k work)

/-- `finishExec` is stack growth around the exec completion of the pending exec. -/
theorem finishExec : ∃ body : SysM Outcome, Syscalls.finishExec = growingStacks body ∧ ∀ base, Keeps base body := by
  obtain ⟨body, eq, walk⟩ := Pid1Entries.FsContextExit.finishExec
  exact ⟨body, eq, fun _ => of_context_walk walk⟩

end ProvableZdr.Gate.Proof.Quiet.ExitEffects
