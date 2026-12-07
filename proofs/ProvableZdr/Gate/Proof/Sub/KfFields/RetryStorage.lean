import ProvableZdr.Gate.Proof.Sub.KfFields.RetryWalk
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Ownership
import ProvableZdr.Gate.Proof.Machine.Fields.Pid1

namespace ProvableZdr.Gate.Proof.Sub.KfFields
open Spec Spec.Gate LinuxUser LinuxUserProofs Fields.File7 KernelFrame

namespace RetryStorage

/-- Wait4 can remove the selected child's process. Any surviving init group
retains its file-size limit. The accepted retry independently supplies its presence. -/
private def Stable (base k : KernelData) : Prop :=
  k.fileSystem = base.fileSystem ∧
    ((k.process? .namespaceInit).isSome = true → Files.writerLimits k = Files.writerLimits base) ∧
    (OmitsModel base ⟨0⟩ → OmitsModel k ⟨0⟩)

private theorem of_tables {base k u : KernelData} (h : Stable base k)
    (sp : u.spaces = k.spaces := by rfl) (fs : u.fileSystem = k.fileSystem := by rfl)
    (host : u.hostFacts = k.hostFacts := by rfl) (groups : u.processes = k.processes := by rfl) :
    Stable base u := by
  refine ⟨fs.trans h.1, ?_, ?_⟩
  · simpa only [Files.writerLimits, KernelData.process?,host,groups] using h.2.1
  · simpa only [OmitsModel,KernelData.space?,sp] using h.2.2

private theorem stored {base k u} (h : Stable base k) (frame : Stored k u) : Stable base u := by
  have fs := congrArg KernelData.fileSystem frame.fields
  have someInit := congrArg Option.isSome (frame.limits .namespaceInit)
  simp only [Option.isSome_map] at someInit
  exact ⟨fs.trans h.1, fun hit => frame.writer.trans (h.2.1 (someInit ▸ hit)),
    by simpa only [OmitsModel,KernelData.space?,frame.spaces] using h.2.2⟩

private instance (base : KernelData) : RetryWalk.Property (Stable base) where
  tables h _ sp fs _ host groups := of_tables h sp fs host groups
  task h _ _ _ _ := of_tables h
  stores {k u} h changes := by
    have absent : OmitsModel base ⟨0⟩ → OmitsModel u ⟨0⟩ := fun a => changes.omits (h.2.2 a)
    cases Procs.MemoryFrame.of_stores changes
    exact ⟨h.1,h.2.1,absent⟩
  queue _ _ h := of_tables h
  fatal pid proc status members h := stored h (.groupExit _ pid proc status members)
  reap {k} pid parent total h := by
    have reaped : Stable base (k.reapProcess pid) := by
      refine ⟨h.1,fun hit => ?_, h.2.2⟩
      by_cases same : pid = .namespaceInit
      · subst pid
        simp [KernelData.reapProcess,KernelData.process?] at hit
      have group : (k.reapProcess pid).process? .namespaceInit = k.process? .namespaceInit := by
        simp only [KernelData.reapProcess,KernelData.process?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_erase]
        split
        · exact (same (Std.LawfulEqCmp.eq_of_compare (by assumption))).elim
        · rfl
      have written := h.2.1 (group ▸ hit)
      apply Eq.trans _ written
      exact Prod.ext rfl (congrArg (fun g : Option Process => g.bind (fun p => p.limits.get? RLIMIT_FSIZE)) group)
    exact stored reaped (.modifyGroup _ parent _ (fun _ => rfl))
  grow {k id a n m} upper h := by
    refine ⟨?_, ?_, fun prior => grows_omits (.grow .refl id a n m upper) (h.2.2 prior)⟩
    · unfold StackGrowth.grow; split <;> exact h.1
    · unfold StackGrowth.grow; split <;> exact h.2.1

end RetryStorage

/-- Every accepted retry preserves the filesystem, init's writer settings,
and the exclusion of the model mapping from address space zero. -/
theorem file7_retry_storage {h s w u tid answers es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    u.external.fileSystem = s.external.fileSystem ∧ Files.writerLimits u.external = Files.writerLimits s.external ∧
      (OmitsModel s.external ⟨0⟩ → OmitsModel u.external ⟨0⟩) := by
  have held := RetryWalk.preserve (F := RetryStorage.Stable s.external) mi ⟨rfl, fun _ => rfl, id⟩ step
  obtain ⟨p, row, _⟩ := (Fields.Pid1.step_resume inv mi step).pid1Process.group
  exact ⟨held.1, held.2.1 (Option.isSome_of_eq_some row), held.2.2⟩

end ProvableZdr.Gate.Proof.Sub.KfFields
