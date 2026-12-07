import ProvableZdr.Gate.Proof.Sub.ChildSetup.SpaceIO
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentHandlers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ForkImage

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls ChildExecPath KernelFrame

private theorem truncateContents {k sid} (old : GateSpace sid k) (file size) :
    GateSpace sid (k.truncateFileContents file size) := by
  unfold KernelData.truncateFileContents
  repeat' first | exact old | (apply GateSpace.sync; exact old) | split

private theorem truncateFile {k sid} (old : GateSpace sid k) (file size creds) :
    GateSpace sid (k.truncateFile file size creds) := by
  unfold KernelData.truncateFile
  split
  · exact old
  · exact truncateContents old file size

private theorem openEffect {k sid rs req} (old : GateSpace sid k) (choice : Syscalls.Files.Open.Choice k rs req) :
    GateSpace sid (Syscalls.Files.Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting res _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    change GateSpace sid ((privconst% LinuxUser.Syscalls.Files.Open LinuxUser.Syscalls.Files.Open.truncateOnOpen) _ rs file md req)
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
    split <;> first | exact old | exact truncateFile old _ _ _
  | created => exact old
  | failed err why =>
    cases why <;> first | exact old | skip
    case truncation st => cases st <;> first | exact old | exact truncateContents old _ _

theorem opened {s : KernelState} {sid raw answers r} (old : GateSpace sid s.external) (mi : MachineInv s)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r) : GateSpace sid r.kernel := by
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Syscalls.Files.Open.execute (.decode a))) := rfl
  obtain ⟨_,last,space,post,body,_,sweep,result⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [result]
  apply stack_retries (Q := fun _ k => GateSpace sid k) _ body
  intro ctx l v growth inner
  obtain ⟨rs,choice,_,actual,_⟩ := Files.open_run_effect (request := (Syscalls.Files.Open.Arguments.decode raw).toRequest) inner
  rw [actual]
  exact openEffect (old.grows growth) choice

theorem fork {s : KernelState} {sid tid answers r} (old : GateSpace sid s.external) (mi : MachineInv s)
    (valid : ParentBssValid s.external) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : GateSpace sid r.kernel := by
  cases (fork_image_result mi call nr ran).2 with
  | refused same _ => exact same ▸ old
  | made found space _ built _ _ _ =>
    rw [valid.pid1Space _ found] at space
    intro sp hit gate
    simp only [KernelData.space?,built.spaces,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert] at hit
    split at hit
    · cases Option.some.inj hit
      intro p r entry
      rw [(privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Duplicate ProvableZdr.Gate.Proof.KernelFrame.ForkCopy.duplicate_regions),
        Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map] at entry
      obtain ⟨before,prior,rfl⟩ := Option.map_eq_some_iff.mp entry
      exact valid.noFileRegions _ space p before prior
    · exact old sp hit gate

/-- PID 1 can synchronize the model file and can fork again after an earlier
child has gone. Each operation preserves the condition at every nonzero space. -/
theorem parent {h s w sid answers r} (old : GateSpace sid s.external) (off : sid ≠ ⟨0⟩)
    (inv : Invariant installed h s w) (src : SourceFacts h s) (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : GateSpace sid r.kernel := by
  have mi := src.machine
  have pk := src.extra.prefixRest.bssValid
  have peer (memory : ParentMemory s.external r.kernel) := old.of_eq (memory.space sid off)
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending row phase
  by_cases admin : (Engine.syscallNumber call.entry.context).toNat ∈ [3,33,34,41,117,119]
  · obtain ⟨same,pages⟩ := SameMemory.handler mi call admin ran
    exact peer (.of_same pages same)
  have rest := (show ∀ n ∈ ([0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318] : List Nat),
      n ∉ [3,33,34,41,117,119] → n ∈ [0,1,2,9,16,42,57,61,62,228,230,293,318] by decide)
      _ regs.1.allowed admin
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rest
  rcases rest with nr|nr|nr|nr|nr|nr|nr|nr|nr|nr|nr|nr|nr
  · exact old.io mi call (by simp [nr]) ran
  · exact old.io mi call (by simp [nr]) ran
  · exact old.opened mi ((BitVec.eq_of_toNat_eq nr : Engine.syscallNumber call.entry.context = 2) ▸ ran)
  · exact peer (parent_mmap_handler inv src call (BitVec.toNat_inj.mp nr) ran)
  · exact peer (parent_ioctl_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · exact peer (parent_connect_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · exact old.fork mi pk call (BitVec.eq_of_toNat_eq nr) ran
  · exact peer (parent_wait_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · exact peer (parent_kill_handler inv mi call (BitVec.toNat_inj.mp nr) ran)
  · exact peer (parent_time_handler mi pk call (.inl (BitVec.toNat_inj.mp nr)) ran)
  · exact peer (parent_time_handler mi pk call (.inr (BitVec.toNat_inj.mp nr)) ran)
  · exact peer (parent_pipe2_handler mi pk call (BitVec.toNat_inj.mp nr) ran)
  · exact peer (parent_random_handler mi pk call (BitVec.toNat_inj.mp nr) ran)

end ProvableZdr.Gate.Proof.Sub.ChildSetup.GateSpace
