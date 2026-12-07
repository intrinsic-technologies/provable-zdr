import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRaw
import ProvableZdr.Gate.Proof.Machine.ChildDescriptors

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem eraseDescriptor {tid k} (h : SoloRaw tid k) (table : FileTableId) (fd : DescriptorNumber) :
    SoloRaw tid (k.modifyFileTable table (·.erase fd)) := by
  have preserved := (Handled.eraseDescriptor k table fd).replied.tables
  refine ⟨⟨⟨h.1.1.owner,h.1.1.group⟩,h.1.2.1,h.1.2.2⟩,?_⟩
  intro task tab n slot f row new desc found
  obtain ⟨prior,before,«slots»⟩ := preserved _ _ new
  exact h.2 row before («slots» _ _ desc) found

/-- A close drops the actual selected slot. The selected slot names a nonsocket
description even if unrelated sockets exist. -/
theorem soloCloseBody {tid} (args : Close.Arguments) :
    ProvableZdr.Gate.Proof.Files.WriteActions.KernelKeeps (SoloRaw tid) (Close.execute args) := by
  intro ctx last val h actual
  rw [Close.execute_eq] at actual; unfold Close.executeE at actual
  have rest := Transfers.run_get_bind actual
  dsimp only at rest
  obtain ⟨tab,c1,tableRan,afterTable⟩ := run_bind_ok rest
  obtain ⟨e1,tableAt⟩ := Transfers.run_getFileTable tableRan
  subst c1
  obtain ⟨fd,c2,look,afterFd⟩ := run_bind_ok afterTable
  have kept := Walk.Reads.descriptor _ _ _ look
  cases fd with
  | none => cases afterFd; exact kept ▸ h
  | some d =>
    obtain ⟨t,c3,taskRan,afterCaller⟩ := run_bind_ok afterFd
    obtain ⟨e3,caller⟩ := run_getCurrentTask taskRan
    subst c3
    rw [kept] at caller
    have sel := caller
    unfold KernelData.currentTask? at sel
    obtain ⟨id,current,row⟩ := Option.bind_eq_some_iff.mp sel
    obtain rfl := (h.1.1.owner _ _ row).1
    simp only [KernelData.currentFileTable?,caller,Option.bind_some] at tableAt
    have kind := h.2 row tableAt d.descriptorPresent d.openFilePresent
    split at afterCaller <;> try contradiction
    obtain ⟨choice,c4,_,tail⟩ := run_bind_ok afterCaller
    cases choice
    cases effect : Close.effectE ctx.kernel t d .complete with
    | error err =>
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect] at tail
    | ok pair =>
      obtain ⟨eff,events⟩ := pair
      obtain ⟨next,rfl,release⟩ := (privconst% ProvableZdr.Gate.Proof.Files.SocketClose
        ProvableZdr.Gate.Proof.Files.close_effect_release) effect
      have base := eraseDescriptor h t.fileTable d.descriptor
      have plain : ∀ f, (ctx.kernel.modifyFileTable t.fileTable (·.erase d.descriptor)).openFiles.openFiles.get?
          d.entry.openFileId = some f → ∀ n, f.target ≠ .socket n := by
        intro f hit n
        cases Option.some.inj (d.openFilePresent.symm.trans hit)
        exact kind n
      have finish := base.quiet (Resume.releasePlain plain release)
      simp [liftM,monadLift,MonadLift.monadLift,StateT.lift,bind,StateT.bind,StateT.run,Except.bind,effect,
        applyEffect,setKernel,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,pure,StateT.pure,Except.pure] at tail
      obtain ⟨_,rfl⟩ := tail
      exact finish

theorem soloClose {tid k raw ans cpu r} (h : SoloRaw tid k)
    (ran : Syscalls.execute k 3 raw ans cpu = .ok r) : SoloRaw tid r.kernel ∧ ∃ v, r.outcome = .returns v :=
  h.returning (body := fun a => Close.execute (.decode a)) rfl (soloCloseBody _) ran

end ProvableZdr.Gate.Proof.Extra.EngineReplay
