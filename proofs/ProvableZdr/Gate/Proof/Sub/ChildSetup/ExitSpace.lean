import ProvableZdr.Gate.Proof.Machine.Extra.IoWritePages
import ProvableZdr.Gate.Proof.Sub.KfFields.CleanupStores
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Run

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs ChildExecPath KernelFrame Extra.KernelStop.IoFormation

/-- A retained space on the forked gate path is either the engine image or contains
no file-backed regions. The condition also covers a space erased at release. -/
def GateSpace (sid : AddressSpaceId) (k : KernelData) : Prop :=
  ∀ sp, k.space? sid = some sp → sp.executable ≠ some 4 → NoFileRegions sp

namespace GateSpace

theorem of_eq {sid k u} (old : GateSpace sid k) (eq : u.space? sid = k.space? sid) : GateSpace sid u :=
  fun sp hit => old sp (eq.symm.trans hit)

private theorem transfer {sid k u} (old : GateSpace sid k)
    (absent : k.space? sid = none → u.space? sid = none)
    (exe : (u.space? sid).bind (·.executable) = (k.space? sid).bind (·.executable))
    (keep : FileFree sid k → FileFree sid u) : GateSpace sid u := by
  intro sp hit gate
  cases prior : k.space? sid with
  | none => exact (nomatch hit.symm.trans (absent prior))
  | some prev =>
    have same : sp.executable = prev.executable := by simpa only [prior,hit,Option.bind_some] using exe
    obtain ⟨next,found,regions⟩ := keep ⟨prev,prior,old prev prior (fun engine => gate (same.trans engine))⟩
    cases Option.some.inj (hit.symm.trans found)
    exact regions

private theorem missing_modify {k : KernelData} {sid} (empty : k.space? sid = none)
    (id : AddressSpaceId) (f : AddressSpace → AddressSpace) : (k.modifySpace id f).space? sid = none := by
  rw [(privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Sealed
    ProvableZdr.Gate.Proof.Quiet.Handlers.space?_modifySpace)]
  simp [empty]

theorem grows {sid k u} (old : GateSpace sid k) (growth : Grows k u) : GateSpace sid u := by
  apply growth.induct_state (A := GateSpace sid) old
  intro v id start n stack upper was
  apply was.transfer _ ((Quiet.grow v id start n stack.permissions stack.kind).exe sid) (fun safe => safe.grow upper)
  intro empty
  by_cases zero : n = 0
  · subst n
    simpa [StackGrowth.grow] using empty
  rw [Quiet.Handlers.grow_eq _ _ _ _ _ _ zero]
  apply missing_modify
  apply missing_modify
  exact empty

theorem stores {sid k u} (old : GateSpace sid k) (edits : StoreEdits k u) : GateSpace sid u := by
  induction edits with
  | refl | backing => exact old
  | trans _ _ a b => exact b (a old)
  | @page k u id n copy =>
    have quiet := Quiet.cow_page k id n
    rw [copy] at quiet
    apply old.transfer _ (quiet.exe sid) (fun safe => (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoWritePages
      ProvableZdr.Gate.Proof.Extra.KernelStop.IoFormation.FileFree.stores) safe (.page copy))
    intro empty
    unfold KernelData.copyFilePage at copy
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at copy
    obtain ⟨_,_,⟨_,_⟩,_,rfl⟩ := copy
    apply missing_modify
    exact empty

theorem run {s u : KernelState} {sid i es} (old : GateSpace sid s.external) (mi : MachineInv s)
    (step : Engine.step P s (.run i) = .next u es) : GateSpace sid u.external := by
  suffices ∀ {k v}, RunEdits k v → GateSpace sid k → GateSpace sid v from this (run_edits mi step) old
  intro k v edits row
  induction edits with
  | generated changed =>
    rcases changed.changes with ⟨_,eq | ⟨_,_,_,_,_,_,eq⟩⟩ <;> exact eq ▸ row
  | repair repaired =>
    unfold Attempt.repairWrite? at repaired
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at repaired
    obtain ⟨_,_,_,_,_,_,_,_,mid,copy,rfl⟩ := repaired
    exact (show GateSpace sid mid from row.stores (.page copy))
  | growth grown =>
    obtain ⟨_,_,_,_,_,_,_,_,effect,rfl⟩ := growStack?_eq_some grown
    obtain ⟨_,upper,rfl,rfl⟩ := growth_source effect
    have kept := row.grows (.grow .refl _ _ _ _ upper)
    exact kept
  | syscall => exact row
  | @groupExit k pid proc signal _ _ =>
    exact row.of_eq (by simp only [KernelData.space?,(Stored.groupExit k pid proc
      (.killed signal true) (k.threadsInOrder pid)).spaces])
  | trans _ _ a b => exact b (a row)

/-- An exiting engine can release its address space. Any retained mappings keep
their executable and the gate's file-free regions through all three stages. -/
theorem exitStage {s u : KernelState} {sid tid task work answers r es} (old : GateSpace sid s.external)
    (mi : MachineInv s) (other : tid ≠ pid1) (selected : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : GateSpace sid u.external := by
  obtain ⟨_,facts⟩ := mi.procs
  cases stage : work.stage with
  | cleanup =>
    obtain ⟨out,mid,next,stores,_,kernel⟩ := KfFields.CleanupStores.cleanup_result facts.waits selected found stage ran
    rw [completed_exit out done_,kernel]
    obtain ⟨v,growth,edits⟩ := stores
    exact (show GateSpace sid mid from (old.grows growth).stores edits)
  | release =>
    obtain ⟨out,v,base,_,growth,baseEq,_,rows,_⟩ := exit_release_result mi.pid1.noKvm mi.sockets selected found stage ran
    rw [completed_exit out done_]
    intro sp hit
    have prior := rows.origin sid sp hit
    subst base
    exact old.grows growth sp prior
  | notify =>
    obtain ⟨out,post⟩ := exit_notify_result mi selected found phase stage ran
    obtain ⟨_,growth,spaces,_,_⟩ := post.storage other
    rw [completed_exit out done_]
    exact (old.grows growth).of_eq (by simp only [KernelData.space?,spaces])

end GateSpace
end ProvableZdr.Gate.Proof.Sub.ChildSetup
