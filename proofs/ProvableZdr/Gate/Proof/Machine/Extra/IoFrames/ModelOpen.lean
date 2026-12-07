import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.OpenUnchanged
import ProvableZdr.Gate.Proof.Files.CreateDispatch
import ProvableZdr.Gate.Contracts.Cleanup.Lookup
import ProvableZdr.Gate.Proof.Machine.Quiet.Frame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

/-- A measured pathname that the caller can already read cannot trigger a stack retry.
The only accesses besides the pathname check read kernel resources and the choice packet. -/
private theorem path_no_growth (req : Open.Request) (ctx : Context)
    (valid : (req.flagsValid && !req.hasUnmodeledFlags) = true)
    (path : (checkUserString req.pathAddress pathMax).run ctx = .ok ((),ctx))
    (sid start count rest) :
    req.execute.run ctx ≠ .error (.input (.grewStack sid start count rest)) := by
  intro err
  simp only [Open.Request.execute, StateT.run_bind, StateT.run_get, pure_bind] at err
  cases res : Open.Resources.read.run ctx with
  | error stop =>
    rw [res] at err
    cases err
    exact (privconst% ProvableZdr.Gate.Proof.Files.CreateDispatch ProvableZdr.Gate.Proof.Files.resources_no_growth)
      _ _ _ _ _ res
  | ok pair =>
    obtain ⟨rs,mid⟩ := pair
    have original := (Files.open_resources_of_ok res).1
    subst mid
    rw [res] at err
    dsimp only [bind, Except.bind] at err
    simp only [valid, ite_true, StateT.run, StateT.bind] at err
    change checkUserString req.pathAddress pathMax ctx = .ok ((),ctx) at path
    rw [path] at err
    dsimp only [bind, Except.bind] at err
    cases choice : (Open.Choice.read ctx.kernel rs req).run ctx with
    | error stop =>
      change Open.Choice.read ctx.kernel rs req ctx = .error stop at choice
      rw [choice] at err
      cases err
      exact Files.open_choice_no_growth _ _ _ _ _ _ _ _ choice
    | ok next =>
      change Open.Choice.read ctx.kernel rs req ctx = .ok next at choice
      rw [choice] at err
      cases next
      contradiction

private theorem pid1_history {h s w} (inv : Invariant installed h s w)
    (call : KernelData.PendingSyscall s.external pid1) : h ≠ [] := by
  intro empty
  cases inv.reached with
  | boot ok loaded =>
    obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
    obtain ⟨t, row, live⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at live
    cases live
  | snoc => simp at empty

private theorem modelSites {h s w rs} (inv : Invariant installed h s w) (cursor : ModelCursor s)
    (hist : h ≠ []) (vm : s.external.space? ⟨0⟩ = some rs.space) (mode flags : BitVec 64)
    (which : flags = 0x800c1 ∨ flags = 0x80201) :
    OpenSites pid1 s.external rs (Open.Arguments.mk 0x4070ef flags mode).toRequest := by
  rcases which with rfl | rfl
  · constructor
    · intro path copied parent name md lookup
      change Open.prepare s.external rs Files.createRequest = .ready path at copied
      have read := Files.create_prepare_model inv.endpoint.refined.machine.images vm
      cases Open.PreparationResult.ready.inj (read.symm.trans copied)
      change Open.lookup s.external rs Files.createRequest [47,109] = .creatable parent name md at lookup
      have atRoot := Files.root_metadata_history inv.reached (fun e mem => (inv.edges e mem).files)
      exact ⟨rfl, cursor.fresh (Files.create_lookup_any_credentials (Quiet.shape_of_invariant inv) atRoot lookup).2.2.2⟩
    · intro path copied file md lookup trunc
      have clear : Files.createRequest.flags &&& OpenFlags.O_TRUNC = 0 := by decide +kernel
      change Files.createRequest.truncates _ = true at trunc
      simp [Open.Request.truncates, clear] at trunc
  · constructor
    · intro path copied parent name md lookup
      change Open.lookup s.external rs Cleanup.truncateRequest path = .creatable parent name md at lookup
      exact (Cleanup.truncate_not_creatable lookup).elim
    · intro path copied file md lookup trunc
      change Open.prepare s.external rs Cleanup.truncateRequest = .ready path at copied
      change Open.lookup s.external rs Cleanup.truncateRequest path = .existing file md at lookup
      exact ⟨rfl, (Cleanup.truncate_lookup_model inv hist vm copied lookup).1⟩

/-- The measured model pathname is readable at the first attempt. The selected
open choice uses the original kernel, its real resources and inode 7. -/
theorem model_open_choice {h s w answers cpu last value} (inv : Invariant installed h s w)
    (cursor : ModelCursor s) (call : KernelData.PendingSyscall s.external pid1) {raw : RawArguments}
    (ptr : raw.arg1 = 0x4070ef) (flags : raw.arg2 = 0x800c1 ∨ raw.arg2 = 0x80201)
    (run : (growingStacks (Open.execute (.decode raw))).run ⟨s.external,answers,[],none,cpu⟩ = .ok (value,last)) :
    ∃ (rs : Open.Resources) (choice : Open.Choice s.external rs (Open.Arguments.mk 0x4070ef raw.arg2 raw.arg3).toRequest),
      OpenSites pid1 s.external rs (Open.Arguments.mk 0x4070ef raw.arg2 raw.arg3).toRequest ∧
      last.kernel = (Open.effect s.external rs _ choice).kernel := by
  have req : (Open.Arguments.decode raw).toRequest = (Open.Arguments.mk 0x4070ef raw.arg2 raw.arg3).toRequest := by
    simp only [Open.Arguments.decode, ptr]
  change (growingStacks (Open.Arguments.decode raw).toRequest.execute).run _ = _ at run
  rw [req] at run
  let request := (Open.Arguments.mk 0x4070ef raw.arg2 raw.arg3).toRequest
  change (growingStacks request.execute).run _ = _ at run
  obtain ⟨_,found,_⟩ := pendingSyscall_lookup call
  have active : s.external.currentTask? = some call.task := by
    simp only [KernelData.currentTask?, call.selected, Option.bind_some, found]
  have image := inv.endpoint.refined.machine.images
  obtain ⟨_,_,_,_,_,vm,_⟩ := image.source
  have side := image.taskSpace _ found
  have valid : (request.flagsValid && !request.hasUnmodeledFlags) = true := by
    rcases flags with c | t
    · dsimp only [request]; rw [c]
      change (Files.createRequest.flagsValid && !Files.createRequest.hasUnmodeledFlags) = true
      decide +kernel
    · dsimp only [request]; rw [t]
      change (Cleanup.truncateRequest.flagsValid && !Cleanup.truncateRequest.hasUnmodeledFlags) = true
      decide +kernel
  obtain ⟨after,body,same⟩ := Files.body_at_first_attempt _ (path_no_growth request _ valid
    (Files.check_create_path image rfl active side vm)) run
  obtain ⟨rs,choice,⟨_,resources⟩,actual,_⟩ := Files.open_run_effect body
  obtain ⟨_,_,_,_,_,space,_,_⟩ := Files.open_resources_of_ok resources
  change s.external.currentSpace? = some rs.space at space
  have rightSpace : s.external.space? ⟨0⟩ = some rs.space := by
    simpa only [KernelData.currentSpace?,active,Option.bind_some,side] using space
  exact ⟨rs,choice,modelSites inv cursor (pid1_history inv call) rightSpace _ _ flags,same.symm.trans actual⟩

/-- Both PID-1 calls that can create or truncate name the same readable rodata pathname.
They therefore operate on the original caller's address space and inode allocator. -/
theorem model_open_fileSystem {h s w answers r} (inv : Invariant installed h s w)
    (cursor : ModelCursor s) (call : KernelData.PendingSyscall s.external pid1) {raw : RawArguments}
    (ptr : raw.arg1 = 0x4070ef) (flags : raw.arg2 = 0x800c1 ∨ raw.arg2 = 0x80201)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r) :
    FileSystemAway r.outcome pid1 raw s.external r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw => growingStacks (Open.execute (.decode raw))) := rfl
  obtain ⟨_,_,_,_,run,_,sweep,result⟩ := Files.dispatch_return which ran
  obtain ⟨rs,choice,sites,actual⟩ := model_open_choice inv cursor call ptr flags run
  intro i safe
  rw [result,(Files.driver_frame sweep).2.1,actual]
  exact openChoice_fileSystem sites choice safe

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
