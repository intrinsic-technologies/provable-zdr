import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitCleanupGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame
import ProvableZdr.Gate.Proof.Machine.PrefixExitExec

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGrowth
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Procs KernelFrame

private abbrev advanceFrame := @(privconst% ProvableZdr.Gate.Proof.Machine.PrefixExitExec
  ProvableZdr.Gate.Proof.PrefixExitExec.exitAdvance_peer)

/-- A child's cleanup accesses its own space. Release and notification cannot request growth. -/
theorem advance {c : Context} {tid t work clear a n rem} (pk : PrefixData c.kernel)
    (waits : GateWaits c.kernel) (cur : c.kernel.current = some tid) (found : c.kernel.task? tid = some t)
    (off : tid ≠ pid1) (apart : t.process ≠ .namespaceInit) :
    (Exit.advance work clear).run c ≠ .error (.input (.grewStack 0 a n rem)) := by
  intro fail
  have stage := ((advanceFrame (P := fun _ => True) pk cur found off apart).2 fail).2
  have actor : ∀ task, c.kernel.currentTask? = some task → task.space = t.space := by
    intro task atTask
    simpa only [KernelData.currentTask?,cur,Option.bind_some,found,Option.map_some,Option.some.injEq] using
      congrArg (fun opt => opt.map Task.space) atTask.symm
  have nz (eq : 0 = t.space.val) : False := pk.peer_space_ne_zero off found (congrArg AddressSpaceId.mk eq.symm)
  unfold Exit.advance at fail
  rcases KWalk.run_bind_error fail with bad | ⟨id,c1,getId,fail⟩
  · unfold getCurrent at bad; simp only [StateT.run_bind,StateT.run_get,pure_bind] at bad; split at bad <;> cases bad
  obtain ⟨rfl,sel⟩ := run_getCurrent getId
  obtain rfl : tid = id := Option.some.inj (cur.symm.trans sel)
  rcases KWalk.run_bind_error fail with bad | ⟨task,c2,getTask,fail⟩
  · unfold getCurrentTask at bad; simp only [StateT.run_bind,StateT.run_get,pure_bind] at bad; split at bad <;> cases bad
  obtain ⟨rfl,hit⟩ := run_getCurrentTask getTask
  obtain rfl : t = task := by simpa [KernelData.currentTask?,cur,found] using hit
  simp only [StateT.run_bind,StateT.run_get,pure_bind,stage] at fail
  cases store : work.childTidStore with
  | some addr =>
    simp only [store] at fail
    rcases KWalk.run_bind_error fail with bad | ⟨_,_,_,rest⟩
    · exact nz ((startupStore actor addr _).grew (.refl _) bad)
    · rcases KWalk.run_bind_error rest with bad | ⟨_,_,_,bad⟩
      · unfold modifyKernel setKernel at bad; simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind] at bad; cases bad
      · cases bad
  | none =>
    simp only [store] at fail
    cases pf : work.pfExiting with
    | false =>
      simp only [pf,Bool.not_false,↓reduceIte] at fail
      rcases KWalk.run_bind_error fail with bad | ⟨_,_,_,bad⟩
      · unfold modifyKernel setKernel at bad; simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind] at bad; cases bad
      · cases bad
    | true =>
      simp only [pf,Bool.not_true,Bool.false_eq_true,↓reduceIte] at fail
      rcases KWalk.run_bind_error fail with bad | ⟨_,_,_,rest⟩
      · exact nz ((cleanup actor waits _ _ _).grew (.refl _) bad)
      · rcases KWalk.run_bind_error rest with bad | ⟨_,_,_,bad⟩
        · unfold modifyKernel setKernel at bad; simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind] at bad; cases bad
        · cases bad

end ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGrowth
