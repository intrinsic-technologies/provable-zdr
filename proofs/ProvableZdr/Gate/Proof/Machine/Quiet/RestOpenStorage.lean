import ProvableZdr.Gate.Proof.Machine.Quiet.RestHandlerLayout
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildMmapRead
import ProvableZdr.Gate.Proof.Files.OpenExecution

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Sub.PhaseWindows.ChildReadsIO Sub.PhaseWindows.ChildMmapRead

theorem ImageStorage.of_mapKeep {k u} (frame : MapKeep k u) : ImageStorage k u := by
  refine ⟨frame.cursor,?_,fun _ _ _ _ _ _ low _ bound => frame.bytes _ low _ bound,?_⟩
  · intro a m hit
    simpa only [KernelData.mappingAt?,frame.parent] using hit
  · intro old sp row
    exact old sp (frame.parent ▸ row)

/-- Truncating to zero drops every retained file byte. There is no partial
last page to clear. Synchronizing the inode keeps the file-free parent space. -/
private theorem truncate_zero {k : KernelData} (plain : Space0Plain k) (file : FileId) :
    MapKeep k (k.truncateFileContents file 0) := by
  unfold KernelData.truncateFileContents
  cases hit : k.fileSystem.contents.get? file with
  | none => exact .refl _
  | some contents =>
    have bytes : (contents.truncate k.backing 0).1 = k.backing := by
      cases contents <;> simp [FileContents.truncate] <;> split <;> rfl
    let mid : KernelData := {k with
      backing := (contents.truncate k.backing 0).1
      fileSystem := k.fileSystem.setContents file (contents.truncate k.backing 0).2}
    have storage : MapKeep k mid := ⟨rfl,rfl,bytes ▸ Nat.le_refl _,fun _ _ _ _ => by simp only [mid,bytes]⟩
    exact storage.trans (MapKeep.sync (plain.of_eq storage.parent) file)

private theorem truncate_open {k : KernelData} (plain : Space0Plain k) (file : FileId) (cred : Credentials) :
    MapKeep k (k.truncateFile file 0 cred) := by
  unfold KernelData.truncateFile
  cases k.fileSystem.contents.get? file with
  | none => exact .refl _
  | some _ => exact (truncate_zero plain file).trans ⟨rfl,rfl,Nat.le_refl _,fun _ _ _ _ => rfl⟩

private theorem open_effect {k rs req} (plain : Space0Plain k) (choice : LinuxUser.Syscalls.Files.Open.Choice k rs req) :
    ImageStorage k (LinuxUser.Syscalls.Files.Open.effect k rs req choice).kernel := by
  open LinuxUser.Syscalls.Files in
    cases choice with
    | openedExisting res path cop file md lookup after target next got =>
      obtain rfl := Proof.Files.open_target_kernel got
      simp only [Open.effect,Proof.Files.truncate_on_open_eq]
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
      split
      · exact (ImageStorage.of_mapKeep (truncate_open plain file rs.credentials)).trans (.same rfl rfl)
      · exact .same rfl rfl
    | created => exact .same rfl rfl
    | failed fd why =>
      simp only [Open.effect]
      run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
        `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.kernelAfterFailure))))
      cases why with
      | truncation _ _ _ file _ _ _ _ _ stage =>
        cases stage <;> first | exact .same rfl rfl | exact ImageStorage.of_mapKeep (truncate_zero plain file)
      | _ => exact .same rfl rfl

theorem open_storage {k : KernelData} {raw answers cpu r} (pk : PrefixData k) (noDevice : NoKvmDevice k)
    (ran : Syscalls.execute k 2 raw answers cpu = .ok r) : ImageStorage k r.kernel := by
  open LinuxUser.Syscalls.Files in
    obtain ⟨last,wrapped,_,_,release⟩ := Cleanup.OpenEvents.dispatch_outcome_release
      (body := Handler.returning fun a => growingStacks (Open.execute (.decode a))) rfl ran
    obtain ⟨_,actual,_⟩ := Walk.returning_run wrapped
    have frame := ImageStorage.growing_with (ctx := ⟨k,answers,[],none,cpu⟩)
      (op := Open.execute (.decode raw)) k.current rfl noDevice (fun _ _ _ _ _ old => NoKvmDevice.grow old)
      (fun data _ _ failed => PrefixSyscalls.openBody_grew (P := fun _ => True) data failed)
      (fun data _ noKvm executed => by
        obtain ⟨_,choice,_,post,_⟩ := Proof.Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) executed
        rw [post]
        have kept := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
          ProvableZdr.Gate.Proof.PrefixSyscalls.openEffect_avoid) (P := fun _ => True) noKvm choice
        exact ⟨open_effect (.of_prefix data) choice,(kept.2.1.prefixData data).noKvm⟩) pk actual
    exact (release frame.2) ▸ frame.1

theorem open_layout {h s w d u es c} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es)
    (seen : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 2) :
    ReturnLayout h ⟨s,d,u,es⟩ := by
  rcases Contracts.Attempt.call_cases seen with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · change d = .reply a at dec
    subst d
    apply reply_layout_of_storage inv src target step seen pid
    intro r ran
    rw [nr] at ran
    exact open_storage (src.extra.prefixData src.machine) src.extra.noKvmDevice ran
  · obtain ⟨_,_,en,_,found,blocked,num,_⟩ := Contracts.Attempt.call_resume dec seen
    have allowed := List.mem_map_of_mem (f := BitVec.toNat) (src.extra.stop.pid1_blocked_number (pid ▸ found) blocked)
    change (Engine.syscallNumber en.context).toNat ∈ ([0,1,20,34,42,61,230] : List Nat) at allowed
    rw [← num,nr] at allowed
    exact ((by decide : 2 ∉ ([0,1,20,34,42,61,230] : List Nat)) allowed).elim

end ProvableZdr.Gate.Proof.QuietRest
