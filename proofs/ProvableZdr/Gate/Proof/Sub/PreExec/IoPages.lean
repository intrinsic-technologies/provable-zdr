import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsIO

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame PhaseWindows ChildExecPath

/-- Page origins for each primitive used by a syscall wait, including its release. -/
private instance retryPages (base : KernelData) : KfFields.RetryWalk.Property (PageStep base) where
  tables h tasks spaces fs backing _ _ :=
    h.trans (CatalogFrames.PageRows.contents_step tasks spaces backing (congrArg FileSystem.contents fs))
  task h row _ space _ := h.trans (PageStep.setTask _ _ _ row space.symm)
  stores h edits := by
    apply h.trans
    clear h
    induction edits with
    | refl k => exact .refl k
    | page copied => exact .copyFilePage copied
    | backing _ written =>
      exact .of_frame (.of_tables rfl rfl (fun _ t row => ⟨t,row,rfl⟩)
        (Nat.le_of_eq (VM.writeBytes_nextPage written).symm))
    | trans _ _ left right => exact left.trans right
  queue id info h := h.trans (PageStep.modifyTask _ id
    (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl))
  fatal {k} pid proc status members h := by
    have store := Stored.groupExit k pid proc status members
    apply h.trans (.of_frame (.of_tables store.spaces _ _ (Nat.le_of_eq (congrArg BackingStore.nextPage store.backing).symm)))
    · have fs := congrArg KernelData.fileSystem store.fields
      exact fs
    · exact (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.startExitOrigin)
        (fun _ t hit => ⟨t,hit,rfl⟩) pid proc _ _

  reap {k} pid parent total h := by
    have origins : TaskSpaceOrigins k (k.reapProcess pid) := by
      intro id t hit
      simp only [KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at hit
      obtain ⟨b,was,rfl⟩ := Option.map_eq_some_iff.mp hit
      refine ⟨b,was,?_⟩
      repeat' first | rfl | split
    have gone : PageStep k (k.reapProcess pid) := .of_frame (.of_tables rfl rfl origins (Nat.le_refl _))
    exact h.trans (gone.trans (PageStep.modifyProcess _ parent _))
  grow upper h := h.trans (PageStep.retryGrowth upper)

private instance (base : KernelData) : ExactWalk.BodyCore (PageStep base) where
  tables h tasks spaces fs backing host groups _ _ := (retryPages base).tables h tasks spaces fs backing host groups
  task h row resources space proc _ := (retryPages base).task h row resources space proc
  stores := (retryPages base).stores
  queue := (retryPages base).queue
  fatal pid proc status h _ _ _ := (retryPages base).fatal pid proc status _ h

theorem resume_pages {s u tid answers es} (mi : MachineInv s) (step : Engine.step P s (.resume tid answers) = .next u es) :
    PageStep s.external u.external :=
  KfFields.RetryWalk.preserve mi (PageStep.refl s.external) step

private instance (base : KernelData) : ExactIO.RegularEdits (PageStep base) where
  tables h tasks spaces _ _ backing fs := h.trans (CatalogFrames.PageRows.contents_step tasks spaces backing fs)
  sync {k} file h := h.trans (fun alloc => (ParentFileMemory.sync k alloc file).pages alloc)
  written {k} file pos bytes h := h.trans (fun alloc => (ParentFileMemory.writeFile k alloc file pos bytes).pages alloc)

theorem transfer_pages {h s tid answers r} (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (number : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    PageStep s.external r.kernel :=
  ExactIO.dispatch_with src.machine (src.extra.prefixData src.machine) (PageStep.refl s.external) call child number
    (fun _ _ boundary old => old.trans (PageStep.retryGrowth boundary)) ran

end ProvableZdr.Gate.Proof.Sub.PreExec
