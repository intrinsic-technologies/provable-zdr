import ProvableZdr.Gate.Proof.Sub.ChildExecPath.FileWrites
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentWait
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault
import ProvableZdr.Gate.Proof.Machine.KernelFrame.PeerOpen

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files KernelFrame

namespace ParentFileMemory

theorem createRegular (k : KernelData) (parent : FileId) (name : List UInt8) (md : FileMetadata) (file : FileId) :
    ParentFileMemory k {k with fileSystem := k.fileSystem.createRegular parent name md file} := by
  have hsub : ∀ p ∈ (k.fileSystem.createRegular parent name md file).pages, p ∈ k.fileSystem.pages := by
    intro p mem
    unfold FileSystem.pages at mem ⊢
    simp only [List.mem_flatMap] at mem ⊢
    obtain ⟨⟨id, c⟩, hc, hp⟩ := mem
    have hget := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hc
    simp only [FileSystem.createRegular, FileSystem.setContents,
      Std.TreeMap.getElem?_insert] at hget
    split at hget
    · cases hget
      simp only [FileContents.pages, List.mem_map] at hp
      obtain ⟨⟨idx, q⟩, hq, _⟩ := hp
      have hidx := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hq
      simp at hidx
    · have hc' : k.fileSystem.contents[id]? = some c := hget
      exact ⟨(id, c), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hc', hp⟩
  exact storage rfl rfl (Nat.le_refl _) (fun p h => .inl (hsub p h)) (fun _ _ _ _ => rfl)

private theorem install (k : KernelData) (table fd opened flags) : ParentFileMemory k (k.installOpenFile table fd opened flags) :=
  of_parent (.of_tables (fun _ t row => ⟨t,row,rfl⟩))

private theorem effect {k rs req} (alloc : PageAlloc k) (choice : Open.Choice k rs req) :
    ParentFileMemory k (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting res path cop file md lookup after target next got =>
    obtain rfl := Files.open_target_kernel got
    simp only [Open.effect,Files.truncate_on_open_eq]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · exact (truncateFile _ alloc file 0 rs.credentials).trans (install ..) alloc
    · exact install ..
  | created =>
    exact (createRegular ..).trans (install ..) alloc
  | failed fd why =>
    simp only [Open.effect]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.kernelAfterFailure))))
    cases why with
    | createdAfterLookup => exact createRegular ..
    | truncation _ _ _ file _ _ _ _ _ st =>
      cases st <;> first | exact .refl _ | exact truncateContents k alloc file 0
    | _ => exact .refl _

end ParentFileMemory

/-- PID 1 may create or truncate a file, including on an unsuccessful open.
Both effects preserve the original child space and its private bytes. -/
theorem parent_open_handler {s : KernelState} {answers r} (mi : MachineInv s) (pk : ParentBssValid s.external)
    (call : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ParentFileMemory s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  rw [nr] at ran
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Open.execute (.decode a))) := rfl
  obtain ⟨_,last,space,post,body,_,sweep,result⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [result]
  have start := ParentState.start mi pk (pendingSyscall_lookup call).1
  apply stack_retries_with (S := ParentState s.external) (Q := fun _ k => ParentFileMemory s.external k) start _ _ body
  · intro c id a n rem stack h failure upper
    have path := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault
      ProvableZdr.Gate.Proof.Extra.ChildTrack.request_fault) (req := (Open.Arguments.decode raw).toRequest) failure
    cases (ParentAction.string (S := ParentState s.external) (fun st => st.caller) _ _).grew h path
    exact h.grow upper
  · intro c d v held accepted
    obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) accepted
    rw [actual]
    exact (ParentFileMemory.of_parent held.memory).trans (ParentFileMemory.effect held.alloc choice) held.allocated

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
