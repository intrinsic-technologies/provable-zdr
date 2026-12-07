import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildExitRead
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketClose

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs
open Sub.PhaseWindows.ChildExitRead Sub.PhaseWindows.ChildReadsIO

private def SpaceKept (base k : KernelData) : Prop :=
  k.space? ⟨0⟩ = base.space? ⟨0⟩ ∧ Space0Plain k ∧ Pid1Held k

private theorem spaceStage {base} : Extra.ExitGroupFrame.PreservesStage (SpaceKept base) := by
  intro child c last tid t work clear out a old off cur row ph run
  change SpaceKept base c.kernel at old
  change SpaceKept base last.kernel
  have held := (stage_step a old.2.2 off cur row ph run).held old.2.2
  suffices eq : last.kernel.space? ⟨0⟩ = c.kernel.space? ⟨0⟩ from
    ⟨eq.trans old.1,old.2.1.of_eq eq,held⟩
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,mid,next,stores,shape⟩ := exit_cleanup_stores a.handler.facts.waits cur row st run
    rw [shape]
    have same := stores_space0 old.2.1 stores
    exact same
  | release =>
    obtain ⟨_,events,run⟩ := exit_release_raw cur row st run
    let marked : KernelData := {c.kernel.modifyTask tid
      (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none}
    have spaces := release_spaces (k := marked) ⟨a.handler.noKvm.files,a.handler.noKvm.vms⟩
      (fun sid sock atSock => a.sockets sid sock atSock) run
    obtain ⟨parent,found,zero,live⟩ := old.2.2
    have atMarked : marked.task? pid1 = some parent := by
      change (c.kernel.modifyTask tid _).task? pid1 = _
      rw [LinuxUserProofs.task?_modifyTask,ite_eq_right off,found]
    rw [← zero]
    exact spaces.held pid1 parent atMarked live
  | notify =>
    obtain ⟨_,status,reported,events,ret,finish⟩ := exit_notify_exact a.handler.facts off cur row st run
    have choices := ret.finish_choices a.handler.facts a.init a.quiet a.handler.ready.actions off finish
    have spaces := (retire_storage c.kernel tid t.process).1
    rcases choices with eq | eq <;> rw [eq] <;> exact congrArg (fun tab => tab.get? ⟨0⟩) spaces

private theorem spaceCommit {base} : Extra.ExitGroupFrame.PreservesCommit (SpaceKept base) := by
  intro child k tid t a old off row p status
  change SpaceKept base k at old
  have held := (commit_step a off row p status).held old.2.2
  have spaces := (Stored.groupExit k t.process p status (k.threadsInOrder t.process)).spaces
  have eq := congrArg (fun tab => tab.get? (⟨0⟩ : AddressSpaceId)) spaces
  exact ⟨eq.trans old.1,old.2.1.of_eq eq,held⟩

/-- All three raw group-exit stages preserve PID 1's address-space row, including
copy-on-write stores and the erasure of the departing child's address space. -/
theorem exitGroup_rawSpace {c last : Context} {tid task status out child}
    (active : ExitGroupCall.Active child c.kernel) (pk : PrefixData c.kernel)
    (cur : c.kernel.current = some tid) (row : c.kernel.task? tid = some task) (off : tid ≠ pid1)
    (run : (Exit.group status).run c = .ok (out,last)) :
    out = .exits ∧ last.kernel.space? ⟨0⟩ = c.kernel.space? ⟨0⟩ := by
  obtain ⟨parent,hit,_,alive,_⟩ := active.init.task
  have start : SpaceKept c.kernel c.kernel := ⟨rfl,.of_prefix pk,
    ⟨parent,hit,pk.bssValid.pid1Space parent hit,by simp [Task.holdsResources,alive]⟩⟩
  obtain ⟨exits,kept⟩ := Extra.ExitGroupFrame.group (Q := SpaceKept c.kernel)
    spaceStage spaceCommit active start cur row off run
  exact ⟨exits,kept.1⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec
