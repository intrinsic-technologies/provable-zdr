import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsIO

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.WritePages
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack KernelFrame Sub.PhaseWindows Sub.ChildExecPath

private theorem storePages {k u} (edits : StoreEdits k u) : PageStep k u := by
  induction edits with
  | refl k => exact .refl _
  | page copied => exact .copyFilePage copied
  | backing _ written =>
    exact .of_frame (.of_tables rfl rfl (fun _ t row => ⟨t,row,rfl⟩)
      (Nat.le_of_eq (VM.writeBytes_nextPage written).symm))
  | trans _ _ a b => exact a.trans b

private theorem exitPages (k : KernelData) (pid proc status members) :
    PageStep k (VM.startGroupExitMembers k pid proc status members) := by
  have stored := Stored.groupExit k pid proc status members
  have spaces := congrArg KernelData.spaces stored.fields
  have files := congrArg KernelData.fileSystem stored.fields
  have bound := congrArg (fun q => q.backing.nextPage) stored.fields
  exact .of_frame (.of_tables spaces files
    ((privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)
      (fun _ t h => ⟨t,h,rfl⟩) pid proc _ _) (Nat.le_of_eq bound.symm))

private instance (base : KernelData) : ExactWalk.BodyCore (PageStep base) where
  tables h tasks spaces fs backing _ _ _ _ := h.trans (.of_frame (.of_tables spaces fs
    (fun _ t row => ⟨t,by simpa only [KernelData.task?,tasks] using row,rfl⟩)
    (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm)))
  task h row _ space _ _ := h.trans (.setTask _ _ _ row space.symm)
  stores h edits := h.trans (storePages edits)
  queue id info h := h.trans (.modifyTask _ id (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl))
  fatal pid proc status h _ _ _ := h.trans (exitPages _ pid proc status _)

private instance (base : KernelData) : ExactIO.RegularEdits (PageStep base) where
  tables h tasks spaces _ _ backing contents := h.trans (Sub.CatalogFrames.PageRows.contents_step tasks spaces backing contents)
  sync {k} file h := h.trans (fun alloc => (ParentFileMemory.sync k alloc file).pages alloc)
  written {k} file pos bytes h := h.trans (fun alloc => (ParentFileMemory.writeFile k alloc file pos bytes).pages alloc)

/-- The child I/O dispatcher cannot introduce an old private page into another mapping or file. -/
theorem handler {h s tid a r} (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external tid)
    (other : tid ≠ pid1) (nr : Engine.syscallNumber call.entry.context = 1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context)
      a (Engine.cpuInfo P) = .ok r) : PageStep s.external r.kernel :=
  ExactIO.dispatch_with src.machine (src.extra.prefixData src.machine) (PageStep.refl _) call other (by rw [nr]; decide)
    (fun _ _ boundary old => old.trans (.retryGrowth boundary)) ran

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate.WritePages
