import ProvableZdr.Gate.Proof.Machine.ProcessInstall
import ProvableZdr.Gate.Proof.Machine.ProcessStorage
import ProvableZdr.Gate.Proof.Files.OpenReferences
import ProvableZdr.Gate.Contracts.Sink.Growth

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

namespace OpenCall

/-- The return sweep has no VM or vCPU description to release, including when
the call has just opened a system device. -/
private structure Result (child : Option Tid) (k : KernelData) : Prop where
  facts : Facts k child
  sweep : k.allKvmReferenced = true
  empty : k.pendingExecs.isEmpty = true
  ready : Files.DeliveryReady k

private theorem unchanged {k : KernelData} {child} (h : HandlerState child k) : Result child k :=
  ⟨h.facts, h.noKvm.allKvmReferenced, h.empty, h.ready⟩

private theorem installed {k : KernelData} {child} (h : HandlerState child k)
    (table fd) (f : OpenFile) (flag : Bool)
    (guest : ∀ o, f.target = .driver (.kvm o) → o.isVmOrVcpu = false) :
    Result child (k.installOpenFile table fd f flag) := by
  refine ⟨h.installFacts table fd f flag, ?_, h.empty, ⟨h.ready.root, h.ready.init, h.ready.actions⟩⟩
  let next := k.installOpenFile table fd f flag
  have vms : next.drivers.kvm.vms.toList = [] := h.noKvm.vms
  change next.allKvmReferenced = true
  simp only [KernelData.allKvmReferenced, vms, List.all_nil, Bool.and_true, List.all_eq_true]
  rintro ⟨key, opened⟩ mem
  have found : (k.openFiles.openFiles.insert k.freshOpenFile f)[key]? = some opened :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
  have ordinary (o) (hit : opened.target = .driver (.kvm o)) : o.isVmOrVcpu = false := by
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · cases found; exact guest o hit
    · exact (h.noKvm.files key opened found o hit).elim
  cases tag : opened.target with
  | driver d =>
    cases d with
    | kvm o => simp [OpenTarget.testKvmObject, ordinary o tag]
    | _ => rfl
  | _ => rfl

local macro "openCreate" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.create))
local macro "openTruncate" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))

private theorem truncate {child k} (h : HandlerState child k) (rs file md req) :
    HandlerState child (openTruncate k rs file md req) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Files.Open `LinuxUser.Syscalls.Files.Open.truncateOnOpen))))
  split <;> first | exact h | exact h.truncateFile _ _ _

private theorem effect {child k rs req} (h : HandlerState child k) (choice : Open.Choice k rs req) :
    Result child (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    apply installed (truncate h rs file md req)
    exact fun _ eq => Files.open_target_no_guest got eq
  | created reserved _ _ parent name md _ inode _ =>
    let made := (openCreate k rs parent name md req inode).2
    have kept : HandlerState child made := h.fileSystem _
    exact installed kept rs.fileTableId reserved.descriptor _ _ (fun _ eq => nomatch eq)
  | failed err why =>
    cases why <;> first | exact unchanged h | exact unchanged (h.fileSystem _) | skip
    case truncation st =>
      cases st <;> first | exact unchanged h | exact unchanged (h.truncateContents _ _)

private theorem run_body {child raw} {ctx last : Context} {v} (old : HandlerState child ctx.kernel)
    (body : (growingStacks (Open.execute (.decode raw))).run ctx = .ok (v, last)) :
    Result child last.kernel := by
  let req := (Open.Arguments.decode raw).toRequest
  apply Contracts.Sink.growing_stacks_preserves req.execute (HandlerState child) (Result child) _ _
    old body
  · intro ctx v last h ok
    obtain ⟨rs, choice, _, kernel, _⟩ := Files.open_run_effect ok
    exact kernel ▸ effect h choice
  · exact fun k id start count perm kind h => h.grow id start count perm kind

theorem body_referenced {s : KernelState} {raw answers cpu v last} (mi : MachineInv s)
    (body : (growingStacks (Open.execute (.decode raw))).run ⟨s.external, answers, [], none, cpu⟩ = .ok (v,last)) :
    last.kernel.allKvmReferenced = true := by
  obtain ⟨_, facts⟩ := mi.procs
  exact (run_body (HandlerState.of_machine mi facts) body).sweep

theorem completed {s u : KernelState} {child tid raw answers r es}
    (mi : MachineInv s) (old : Facts s.external child)
    (ran : Syscalls.execute s.external 2 raw answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : Facts u.external child := by
  have which : catalog.lookup 2 = some (Handler.returning fun raw =>
      growingStacks (Open.execute (Open.Arguments.decode raw))) := rfl
  obtain ⟨v, last, space, post, body, out, sweep, result⟩ := Files.dispatch_return which ran
  have accepted := run_body (HandlerState.of_machine mi old) body
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ accepted.sweep] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  exact complete_returning (result ▸ accepted.facts) (result ▸ accepted.empty) (result ▸ accepted.ready) out done_

end OpenCall
end ProvableZdr.Gate.Proof.Procs
