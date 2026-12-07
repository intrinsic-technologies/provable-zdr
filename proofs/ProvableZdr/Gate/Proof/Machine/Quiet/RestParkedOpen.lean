import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenGrowth
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildMmapRead
import ProvableZdr.Gate.Proof.Machine.Cut.LowPages

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files KernelFrame
open Sub.PhaseWindows.ChildMmapRead

private theorem open_effect_tables {k rs req} (choice : Open.Choice k rs req)
    (noTrunc : ∀ device, req.truncates device = false) : MapKeep k (Open.effect k rs req choice).kernel := by
  cases choice with
  | openedExisting _ _ _ file md _ _ target next got =>
    obtain rfl := Files.open_target_kernel got
    simp only [Open.effect, Files.truncate_on_open_eq, noTrunc, Bool.false_and, Bool.false_eq_true, ite_false]
    exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ _ _ => rfl⟩
  | created => exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ _ _ => rfl⟩
  | failed _ why =>
    cases why <;> try exact ⟨rfl,rfl,Nat.le_refl _,fun _ _ _ _ => rfl⟩
    case truncation requested _ _ _ => simp only [noTrunc, Bool.false_eq_true] at requested

/-- A child's read-only open may grow the stack holding its path. Each retry
names the child's space and allocates above every existing backing page. -/
theorem parked_open_storage {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    MapKeep s.external r.kernel := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨_,flags,sp,vm,_⟩ := (mi.childCalls.noWriteOpen tid child call).2.2.2.2.2 number
  obtain ⟨sel, found, _⟩ := pendingSyscall_lookup call
  have current : s.external.currentTask? = some call.task := by
    simp only [KernelData.currentTask?, sel, found, Option.bind_some]
  have home : s.external.space? call.task.space = some sp := by
    simpa only [KernelData.currentSpace?, current, Option.bind_some] using vm
  have peer := (mi.peerPages.2.peers tid call.task child found).1
  have noTrunc (device : Bool) : (Open.Arguments.decode raw).toRequest.truncates device = false := by
    simp only [Open.Arguments.decode, Open.Arguments.toRequest, Open.Request.truncates]
    rw [show raw.arg2 = _ from flags]
    simp only [Open.Request.build]
    cases device <;> decide +kernel
  rw [number] at ran
  have which : catalog.lookup 2 = some (Handler.returning fun a => growingStacks (Open.execute (.decode a))) := rfl
  obtain ⟨_, last, space, post, body, _, sweep, result⟩ := Files.dispatch_return which ran
  change Kvm.releaseUnheld space last = .ok ((), post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ (Procs.OpenCall.body_referenced mi body)] at sweep
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  rw [result]
  apply stack_retries_with
    (S := fun k => MapKeep s.external k ∧ k.current = some tid ∧ ∃ space, k.space? call.task.space = some space)
    (Q := fun _ k => MapKeep s.external k) ⟨.refl _,sel,sp,home⟩ _ _ body
  · rintro c id start count rem stack ⟨tables,on,old,hit⟩ error boundary
    have caller : c.kernel.currentTask? = some call.task := by
      simpa only [KernelData.currentTask?,on,Option.bind_some,KernelData.task?,tables.tasks] using found
    obtain ⟨rfl,_,_⟩ := Extra.ChildTrack.open_fault_page caller hit error
    have frame := Quiet.grow c.kernel call.task.space start count stack.permissions stack.kind
    obtain ⟨grown, now, _⟩ := Extra.ChildTrack.open_growth_space hit start count stack.permissions stack.kind
    have grow : MapKeep c.kernel (StackGrowth.grow c.kernel call.task.space start count stack.permissions stack.kind) := by
      refine ⟨frame.tasks, Cut.LowFloor.grow_peer _ peer .., ?_, ?_⟩
      · unfold StackGrowth.grow
        split <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _
      · intro p low off bound
        exact VM.stackGrowth_read_below _ _ _ _ _ _ _ _ low bound
    exact ⟨tables.trans grow,frame.current.trans on,grown,now⟩
  · rintro c next val ⟨tables,_,_⟩ finished
    obtain ⟨_,choice,_,actual,_⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) finished
    rw [actual]
    exact tables.trans (open_effect_tables choice noTrunc)

end ProvableZdr.Gate.Proof.QuietRest
