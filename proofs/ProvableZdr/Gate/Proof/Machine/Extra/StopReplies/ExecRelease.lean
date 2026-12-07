import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.Held
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- Closing the resources of the old image keeps every wait held by surviving tasks. -/
theorem release {h s k u dead events} (held : Held h s k) (net : OnlyVsockSockets k)
    (free : VM.NoKvm k) (ran : k.releaseDepartedE [dead] = .ok (u,events)) : Held h s u := by
  have stop := held.stop
  have tables : ReleaseTables k := ⟨stop.files,stop.ownership.1,stop.ownership.2,net,free⟩
  have frame := release_departed_files tables ran
  have spaces := KernelFrame.release_spaces free net ran
  have before {id t} (row : u.task? id = some t) : k.task? id = some t := by
    simpa only [KernelData.task?,frame.tasks] using row
  refine ⟨collapse (m := paused s k) (a := []) (b := []) (es := []) (fs := []) ?_,
    fun _ _ _ _ row => held.noStart _ _ _ _ (before row)⟩
  refine ⟨debug_of_saved (fun _ _ row => saved_of_stop stop _ _ (before row)) (fun _ _ _ _ on => by cases on),
    ?_,frame.tables.files,⟨?_,?_⟩,?_,?_,?_,fun _ _ row => stop.exitWork _ _ (before row),
    ⟨frame.tables.ownership,frame.tables.bound⟩⟩
  · intro id t e row en
    exact issued_next (stop.issue _ _ _ (before row) en) _ ⟨_,before row,en⟩ ⟨_,row,en⟩
  · apply List.all_eq_true.mpr
    rintro ⟨id,t⟩ member
    have row : u.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    cases hw : t.heldWait with
    | none => simp [hw]
    | some w =>
      have ok := List.all_eq_true.mp stop.sockets.1 (id,t) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (before row))
      cases w <;> simp only [hw] at ok ⊢ <;> try rfl
      case socket sw =>
        obtain ⟨v,rfl⟩ := wait_vsock net ok
        exact frame.vsock_valid tables (before row) v hw ok
  · intro id sock hit
    exact stop.sockets.2 _ _ (frame.sockets id sock hit)
  · intro id t w row hw fd mem
    obtain ⟨f,atFile,flags⟩ := stop.held _ _ _ (before row) hw fd mem
    exact ⟨f,(frame.files _ _ _ _ (before row) hw mem).trans atFile,flags⟩
  · intro id t e w row ph scope
    have sp := spaces.held id t (before row) (by simp [Task.holdsResources,Task.exitWork,ph])
    have exe : childExecutable (paused s u) id = childExecutable (paused s k) id := by
      have was : (paused s k).external.task? id = some t := before row
      simp only [childExecutable,row,was,Option.bind_some]
      exact congrArg (·.bind (·.executable)) sp
    obtain ⟨args,-,roles⟩ := stop.blocked _ _ _ _ (before row) ph (exe ▸ scope)
    -- lean-x86: `resetError` is `True` (a reset moves the socket to `.failed`).
    exact ⟨waitArgs_of_space (s := paused s k) (t := t) sp spaces.fs args,trivial,roles⟩
  · intro id t p row proc info queued
    have gp : k.process? t.process = some p := by
      change u.process? t.process = some p at proc
      simpa only [KernelData.process?,spaces.groups] using proc
    exact stop.signals _ _ _ (before row) gp _ queued

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
