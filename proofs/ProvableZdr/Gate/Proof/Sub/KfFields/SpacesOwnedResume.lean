import ProvableZdr.Gate.Proof.Sub.KfFields.SpacesOwnedControl
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Spaces.OwnerRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open KernelFrame Fields.File7 LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket
open Files.WriteActions.KernelKeeps

abbrev State (k : KernelData) := SpacesOwned k ∧ Files.DeliveryReady k ∧
  VM.NoKvm k ∧ OnlyVsockSockets k
abbrev Keeps {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps State op

private theorem owned_tables {k u : KernelData} (old : SpacesOwned k)
    (tasks : u.tasks = k.tasks) (spaces : u.spaces = k.spaces) : SpacesOwned u := by
  simpa only [SpacesOwned, KernelData.space?, KernelData.task?, spaces, tasks] using old

theorem tables {k u : KernelData} (h : State k)
    (tasks : u.tasks = k.tasks := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (ready : Files.DeliveryReady u := by exact ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩)
    (free : VM.NoKvm u := by first | exact ⟨h.2.2.1.files,h.2.2.1.vms⟩ | exact VM.noKvm_mapEpolls h.2.2.1 _)
    (sock : OnlyVsockSockets u := by exact h.2.2.2) : State u :=
  ⟨owned_tables h.1 tasks spaces, ready, free, sock⟩

private instance property : RetryWalk.Property SpacesOwned where
  tables old tasks spaces _ _ _ _ := owned_tables old tasks spaces
  task old row live space _ := owned_set old row space (fun _ => live)
  stores old edits := start_owned ⟨_, .refl, edits⟩ old
  queue id _ old := owned_modify old id _ (fun _ => rfl) (fun _ h => h)
  fatal pid proc status members old := owned_groupExit old pid proc status members
  reap {k} pid parent total old := by
    intro sid sp hit
    rcases old sid sp hit with zero | ⟨id, t, off, row, space, live⟩
    · exact .inl zero
    right
    change ∃ id t, id ≠ pid1 ∧ (k.reapProcess pid).task? id = some t ∧ t.space = sid ∧ t.holdsResources = true
    refine ⟨id, ?_⟩
    simp only [KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
    change k.tasks[id]? = some t at row
    rw [row, Option.map_some]
    refine ⟨_, off, rfl, ?_, ?_⟩
    all_goals repeat' first | rfl | exact space | exact live | split
  grow upper old := grows_owned (.grow .refl _ _ _ _ upper) old

theorem stores {k u : KernelData} (h : State k) (edits : StoreEdits k u) : State u :=
  RetryWalk.stores (F := SpacesOwned) h edits

theorem read {α : Type} {act : SysM α} (r : Reads act) : Keeps act :=
  RetryWalk.read (F := SpacesOwned) r

theorem block (w : Wait) : Keeps (Syscalls.block w) :=
  RetryWalk.block (F := SpacesOwned) w

theorem write {ctx last : Context} {addr bytes full value}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (value, last)) (held : State ctx.kernel) : State last.kernel :=
  RetryWalk.write (F := SpacesOwned) ran held

theorem doWait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage nohang) :=
  RetryWalk.doWait (F := SpacesOwned) target address usage nohang

theorem releaseOne {k u : KernelData} {file es} (h : State k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u,es)) : State u :=
  RetryWalk.releaseOne (F := SpacesOwned) h ran

theorem spacesOwned_resume {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (owned : SpacesOwned s.external) (step : Engine.step P s (.resume tid answers) = .next u es) :
    SpacesOwned u.external :=
  RetryWalk.preserve (F := SpacesOwned) mi owned step

end ProvableZdr.Gate.Proof.Sub.KfFields.Spaces.OwnerRetry
