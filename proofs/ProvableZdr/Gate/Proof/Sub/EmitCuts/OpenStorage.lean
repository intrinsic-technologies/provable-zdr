import ProvableZdr.Gate.Proof.Sub.Kept.OverflowChain
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ForkReturnStorage
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenArgs
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.LaunchBranch
import ProvableZdr.Gate.Proof.Sub.Pid1Sites.LaunchChain

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open PhaseWindows.ChildReadsIO ExecIsolation.IsolationProof

/-- Every index is past the end of an empty file, so synchronizing its mappings
cannot allocate backing for holes. -/
private theorem empty_holes {k : KernelData} {file pages}
    (empty : k.fileSystem.contents.get? file = some (.known 0 pages)) (indices : List Nat) :
    k.fillHoles file indices = k := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [KernelData.fillHoles,List.foldl_cons,empty] at *
    simpa only [show BackingStore.pageCount 0 = 0 by decide, Nat.zero_le,decide_true,Bool.true_or,ite_true] using ih

private theorem zero_store (k : KernelData) (file : FileId) :
    (k.truncateFileContents file 0).backing = k.backing := by
  unfold KernelData.truncateFileContents
  split
  · rfl
  rename_i contents found
  have normalized : ∃ pages, contents.truncate k.backing 0 = (k.backing,.known 0 pages) := by
    cases contents with
    | unknown => exact ⟨_,rfl⟩
    | known size pages =>
      simp only [FileContents.truncate]
      split <;> exact ⟨_,rfl⟩
  obtain ⟨pages,eq⟩ := normalized
  rw [eq]
  let mid := {k with fileSystem := k.fileSystem.setContents file (.known 0 pages)}
  have lookup : mid.fileSystem.contents.get? file = some (.known 0 pages) := by
    simp [mid,FileSystem.setContents]
  change (mid.syncFile file).backing = mid.backing
  unfold KernelData.syncFile
  dsimp only
  split
  · rfl
  rw [empty_holes lookup,lookup]

/-- The page frame for an open allows new file pages. At O_TRUNC size zero no
page is allocated and space zero is file-free. These are the stronger frame
fields needed by the wrapper image. -/
private theorem effect_storage {k rs req} (plain : Space0Plain k) (choice : Files.Open.Choice k rs req) :
    (Files.Open.effect k rs req choice).kernel.space? ⟨0⟩ = k.space? ⟨0⟩ ∧
    (Files.Open.effect k rs req choice).kernel.backing = k.backing := by
  have trunc (file cred) : (k.truncateFile file 0 cred).backing = k.backing := by
    unfold KernelData.truncateFile
    split
    · rfl
    · exact zero_store k file
  cases choice with
  | openedExisting res path cop file md lookup after target next got =>
    obtain rfl := Proof.Files.open_target_kernel got
    simp only [Files.Open.effect,Proof.Files.truncate_on_open_eq]
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.installOpen))))
    split
    · exact ⟨truncateFile_space0 plain ..,trunc ..⟩
    · exact ⟨rfl,rfl⟩
  | created => exact ⟨rfl,rfl⟩
  | failed fd why =>
    cases why <;> first | exact ⟨rfl,rfl⟩ | skip
    case truncation file _ _ _ _ _ status =>
      cases status <;> first | exact ⟨rfl,rfl⟩ | exact ⟨truncateFileContents_space0 plain _ _,zero_store k _⟩

/-- On the measured truncating open both successful and failed replies preserve
PID 1's image, private backing, and disjointness from the file system. -/
theorem openStorage {h s w u es c a} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.reply a) = .next u es) (seen : (Edge.mk s (.reply a) u es).call = some c)
    (pid : c.tid = pid1) (nr : c.nr = 2)
    (request : (Files.Open.Arguments.decode c.args).toRequest = Cleanup.truncateRequest) :
    HandlerWalks.WrapperStorage h ⟨s,.reply a,u,es⟩ := by
  obtain ⟨_,v,last,_,_,direct⟩ := Cleanup.truncate_dispatch_first_attempt inv step seen pid nr request
  obtain ⟨p,hit,num,args,_⟩ := Contracts.Attempt.call_reply rfl seen
  revert p hit num args
  rw [pid]
  intro p hit num args
  obtain ⟨r,ran,finish⟩ := launch_reply_dispatch inv hit step
  have number : Engine.syscallNumber p.entry.context = 2 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
  have pk := inv.sourceFacts.extra.prefixData mi
  have files := ((ChildExecPath.parent_open_handler mi pk.bssValid p number ran).pages mi.peerPages.2).files
  rw [number,←args] at ran
  obtain ⟨tasks,_,_,_,_,_⟩ := Proof.Files.open_dispatch_process_tables ran
  have which : catalog.lookup 2 = some (Handler.returning fun raw => growingStacks (Files.Open.execute (.decode raw))) := rfl
  obtain ⟨_,after,sp,post,body,out,sweep,result⟩ := Proof.Files.dispatch_return which ran
  change Kvm.releaseUnheld sp after = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  change (growingStacks (Files.Open.Arguments.decode c.args).toRequest.execute).run _ = _ at body
  rw [request,(privconst% ProvableZdr.Gate.Contracts.Cleanup.OpenOutcome
    ProvableZdr.Gate.Proof.Cleanup.direct_result) (ctx := ⟨s.external,a,[],none,Engine.cpuInfo P⟩) direct] at body
  have actual := congrArg (fun v : BitVec 64 × Context => v.2.kernel) (Except.ok.inj body)
  have raw : r.kernel = last.kernel := by rw [result]; exact actual.symm
  obtain ⟨rs,choice,_,effect,_⟩ := Proof.Files.open_run_effect direct
  have keep := effect_storage (Space0Plain.of_prefix pk) choice
  rw [←effect,←raw] at keep
  have old {t} (row : r.kernel.task? pid1 = some t) : s.external.task? pid1 = some t := by
    simpa only [KernelData.task?,tasks] using row
  obtain ⟨caller,resumed⟩ := Contracts.Attempt.complete_returns out (fun _ row =>
    ⟨inv.endpoint.pid1Quiet.not_pending (old row),(mi.pid1.settled _ (old row)).notify⟩) finish
  have finalState : u.external = r.kernel.setTask pid1 {caller.task with phase := .user} := resumed ▸ rfl
  have new : u.external.task? pid1 = some {caller.task with phase := .user} := by simp [finalState,task?_setTask]
  apply HandlerWalks.wrapper_storage_of_reads (e := ⟨s,.reply a,u,es⟩) inv (old (Option.get_mem caller.present)) new rfl
  · exact finalState ▸ keep.1
  · change _ ≤ u.external.backing.nextPage
    rw [finalState]
    exact keep.2 ▸ Nat.le_refl _
  · intro sp _ addr
    change sp.readByte? u.external.backing .read addr = _
    rw [finalState]
    exact keep.2 ▸ rfl
  · intro pg mem
    change pg ∈ u.external.fileSystem.pages at mem
    rw [finalState] at mem
    rcases files pg mem with before | ⟨lo,hi⟩
    · exact before
    · rw [keep.2] at hi
      exact (Nat.not_lt_of_ge lo hi).elim

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
