import ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValidControl
import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk

namespace ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid.ValidRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open KernelFrame Fields.File7 LinuxUser.Syscalls Walk LinuxUser.Syscalls.Socket
open Files.WriteActions.KernelKeeps

abbrev State (k : KernelData) := SpacesValid k ∧ Files.DeliveryReady k ∧
  VM.NoKvm k ∧ OnlyVsockSockets k
abbrev Keeps {α : Type} (op : SysM α) := Files.WriteActions.KernelKeeps State op

private theorem valid_tables {k u : KernelData} (old : SpacesValid k)
    (_tasks : u.tasks = k.tasks) (spaces : u.spaces = k.spaces) : SpacesValid u :=
  old.of_spaces spaces

theorem tables {k u : KernelData} (h : State k)
    (tasks : u.tasks = k.tasks := by rfl) (spaces : u.spaces = k.spaces := by rfl)
    (ready : Files.DeliveryReady u := by exact ⟨h.2.1.root,h.2.1.init,h.2.1.actions⟩)
    (free : VM.NoKvm u := by first | exact ⟨h.2.2.1.files,h.2.2.1.vms⟩ | exact VM.noKvm_mapEpolls h.2.2.1 _)
    (sock : OnlyVsockSockets u := by exact h.2.2.2) : State u :=
  ⟨valid_tables h.1 tasks spaces, ready, free, sock⟩

private instance property : RetryWalk.Property SpacesValid where
  tables old tasks spaces _ _ _ _ := valid_tables old tasks spaces
  task old row live space _ := valid_set old row space (fun _ => live)
  stores old edits := start_valid ⟨_, .refl, edits⟩ old
  queue id _ old := valid_modify old id _ (fun _ => rfl) (fun _ h => h)
  fatal pid proc status members old := valid_groupExit old pid proc status members
  reap _ _ _ old := old.of_spaces rfl
  grow upper old := grows_valid (.grow .refl _ _ _ _ upper) old

theorem stores {k u : KernelData} (h : State k) (edits : StoreEdits k u) : State u :=
  RetryWalk.stores (F := SpacesValid) h edits

theorem read {α : Type} {act : SysM α} (r : Reads act) : Keeps act :=
  RetryWalk.read (F := SpacesValid) r

theorem block (w : Wait) : Keeps (Syscalls.block w) :=
  RetryWalk.block (F := SpacesValid) w

theorem write {ctx last : Context} {addr bytes full value}
    (ran : (writeUserBytes addr bytes full).run ctx = .ok (value, last)) (held : State ctx.kernel) : State last.kernel :=
  RetryWalk.write (F := SpacesValid) ran held

theorem doWait (target : WaitTarget) (address usage : BitVec 64) (nohang : Bool) : Keeps
    ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target address usage nohang) :=
  RetryWalk.doWait (F := SpacesValid) target address usage nohang

theorem releaseOne {k u : KernelData} {file es} (h : State k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u,es)) : State u :=
  RetryWalk.releaseOne (F := SpacesValid) h ran

theorem spacesValid_resume {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (owned : SpacesValid s.external) (step : Engine.step P s (.resume tid answers) = .next u es) :
    SpacesValid u.external :=
  RetryWalk.preserve (F := SpacesValid) mi owned step

end ProvableZdr.Gate.Proof.Sub.KfFields.SpaceValid.ValidRetry
