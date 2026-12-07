import ProvableZdr.Gate.Proof.Sub.KfSigkill.SigReply
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch
import ProvableZdr.Gate.Proof.Machine.CallPolicyParentWait

/-! # `SigStep` through syscall handlers

A handler with a signal-view frame (`SetterFrame`) that keeps the waits of every task but its
caller is a `SigStep` for the caller (`SigStep.of_setter_owner`). `sig_dispatch` lifts a body's
`SigStep` through the catalog dispatch and the driver sweep. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- Every wait of a task other than `owner` in `u` was a wait in `k`. -/
def OthersWait (owner : Tid) (k u : KernelData) : Prop :=
  ∀ q e w, q ≠ owner → Coverage.WaitingAt u q e w → Coverage.WaitingAt k q e w

namespace OthersWait

theorem refl (owner : Tid) (k : KernelData) : OthersWait owner k k := fun _ _ _ _ h => h

theorem trans {owner : Tid} {a b c : KernelData} (ab : OthersWait owner a b) (bc : OthersWait owner b c) :
    OthersWait owner a c := fun q e w ne h => ab q e w ne (bc q e w ne h)

theorem of_kept {owner : Tid} {k u : KernelData} (kept : Coverage.WaitsKept k u) : OthersWait owner k u :=
  fun q e w _ h => kept q e w h

theorem of_tasks {owner : Tid} {k u : KernelData} (tasks : u.tasks = k.tasks) : OthersWait owner k u :=
  of_kept (.same tasks)

/-- Only the owner's row changes. -/
theorem of_rows {owner : Tid} {k u : KernelData} (rows : ∀ q, q ≠ owner → u.task? q = k.task? q) :
    OthersWait owner k u := by
  rintro q e w ne ⟨t, found, ph⟩
  exact ⟨t, (rows q ne).symm.trans found, ph⟩

theorem setOwner {owner : Tid} (k : KernelData) (t : Task) : OthersWait owner k (k.setTask owner t) :=
  of_rows fun q ne => by rw [task?_setTask, if_neg (Ne.symm ne)]

end OthersWait

/-- A step keeping every task and group signal view, and the waits of every task but the owner. -/
theorem SigStep.of_setter_owner {owner : Tid} {k u : KernelData} (fr : SetterFrame k u)
    (waits : OthersWait owner k u) : SigStep owner k u := by
  have presentG (pid) : (u.process? pid).isSome = (k.process? pid).isSome := by
    have := congrArg Option.isSome (fr.processes pid); simpa only [Option.isSome_map] using this
  have presentT (q) : (u.task? q).isSome = (k.task? q).isSome := by
    have := congrArg Option.isSome (fr.tasks q); simpa only [Option.isSome_map] using this
  refine ⟨?_, ?_, ?_, ?_, fun q e w ne h => .inl (waits q e w ne h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q t _ found i mem
    obtain ⟨old, was, _, _, pend, _, _⟩ := SigStep.view_back fr found
    exact .inl ⟨old, was, pend ▸ mem⟩
  · intro pid p _ found i mem
    obtain ⟨old, was, sh, _, _⟩ := fr.retained found
    exact .inl ⟨old, was, sh ▸ mem⟩
  · intro q t _ found wk
    obtain ⟨old, was, _, _, _, w, _⟩ := SigStep.view_back fr found
    exact .inl ⟨old, was, w ▸ wk⟩
  · intro q t old _ found was
    obtain ⟨old', was', _, _, _, _, b⟩ := SigStep.view_back fr found
    rw [was] at was'; cases was'; exact b
  · intro pid c h present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨old, was, _, g, _⟩ := fr.retained hp
    simpa only [hp, was, Option.bind_some, g] using h
  · intro q t old found was
    obtain ⟨old', was', pr, _⟩ := SigStep.view_back fr found
    rw [was] at was'; cases was'; exact pr
  · intro q t old found was h
    obtain ⟨old', was', pr, _⟩ := SigStep.view_back fr found
    rw [was] at was'; cases was'
    rw [pr, presentG]; exact h
  · intro q t old found was h
    obtain ⟨old', was', _, wk, _⟩ := SigStep.view_back fr found
    rw [was] at was'; cases was'
    rw [wk]; exact h
  · intro r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q t found i mem
      obtain ⟨old, was, _, _, pend, _, _⟩ := SigStep.view_back fr found
      exact r.pending q old was i (pend ▸ mem)
    · intro q t w found work
      obtain ⟨old, was, _, wk, _⟩ := SigStep.view_back fr found
      exact r.work q old w was (wk ▸ work)
    · intro pid p found i mem
      obtain ⟨old, was, sh, _, _⟩ := fr.retained found
      exact r.shared pid old was i (sh ▸ mem)
    · intro pid p st found g
      obtain ⟨old, was, _, g', _⟩ := fr.retained found
      exact r.group pid old st was (g'.trans g)
    · intro pid p st found l
      obtain ⟨old, was, _, _, l'⟩ := fr.retained found
      exact r.leader pid old st was (l'.trans l)
  · intro q h; rw [← presentT]; exact h
  · intro pid h; rw [← presentG]; exact h

/-- A body's `SigStep` through the catalog dispatch and the driver sweep. -/
theorem sig_dispatch {owner : Tid} {k : KernelData} {nr : BitVec 64} {raw answers cpu result}
    {handler : Handler} (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run { kernel := k, answers := answers, cpu := cpu } = .ok (out, last) →
      SigStep owner k last.kernel)
    (done : Syscalls.execute k nr raw answers cpu = .ok result) : SigStep owner k result.kernel :=
  (Walk.dispatch_rel (R := SigStep owner k) (post := fun _ => True) which (fun ran => ⟨body ran, trivial⟩)
    (fun old quiet => old.trans (SigStep.of_tables quiet.tasks quiet.processes)) done).1

end ProvableZdr.Gate.Proof.KfSigkill
