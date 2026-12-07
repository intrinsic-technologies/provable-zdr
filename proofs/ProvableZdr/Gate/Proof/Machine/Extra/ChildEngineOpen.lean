import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenInstall
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenPath
import ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Machine.KernelFrame.StackRetries

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem effect_open {h s w} (inv : Invariant installed h s w) {k : KernelData}
    (tree : k.fileSystem = s.external.fileSystem) {rs : Open.Resources} {addr mode tid task}
    (child : tid ≠ pid1) (found : k.task? tid = some task)
    (only : ∀ id t, k.task? id = some t → id = tid ∨ id = pid1)
    (engine : childExecutable {s with external := k} tid = some 4) (held : Fields s k)
    (tab : rs.fileTableId = task.fileTable)
    («slots» : ∀ {fd}, rs.fileTable.LowestFree rs.descriptorLimit 0 fd → 3 ≤ fd)
    (vm : k.currentSpace? = some rs.space) (path : Llama2c.OpenPathOk {s with external := k} addr)
    (choice : Open.Choice k rs (readRequest addr mode)) :
    Fields s (Open.effect k rs (readRequest addr mode) choice).kernel := by
  have noCreate : (readRequest addr mode).creates = false := by
    change (readRequest 0 0).creates = false; decide +kernel
  have noTrunc (device : Bool) : (readRequest addr mode).truncates device = false := by
    change (readRequest 0 0).truncates device = false; cases device <;> decide +kernel
  cases choice with
  | openedExisting reservation _ copied file md lookup _ target after got =>
    obtain ⟨inode, regular⟩ := engine_open_lookup inv tree (prepared_path path vm copied) lookup
    obtain ⟨rfl, rfl⟩ : OpenTarget.file file = target ∧ k = after := by
      simpa [Open.openTarget,regular,show (readRequest addr mode).pathOnly = false from
        (by change (readRequest 0 0).pathOnly = false; decide +kernel)] using got
    simp only [Open.effect,Files.truncate_on_open_eq,noTrunc,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    change Fields s (k.installOpenFile rs.fileTableId reservation.descriptor _ _)
    rw [tab]
    apply engine_installed held child found engine only
    refine .inr ⟨«slots» reservation.lowest,inode.imp (congrArg OpenTarget.file) (congrArg OpenTarget.file),?_⟩
    change (Open.openStatus (readRequest 0 0).flags).toNat % 4 = 0
    decide +kernel
  | created _ _ _ _ _ _ lookup _ _ =>
    exact ((privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
      ProvableZdr.Gate.Proof.ForkHistory.lookup_not_creatable) noCreate lookup).elim
  | failed _ why =>
    cases why <;> try exact held
    case createdAfterLookup =>
      exact held.handled (.of_quiet (Quiet.same : Quiet k _))
    case truncation trunc _ _ _ =>
      simp only [noTrunc, Bool.false_eq_true] at trunc

/-- The kernel may retry the filename copy after growing the caller’s stack.
Only that retry can intervene between the source check and the successful lookup. -/
theorem engine_open_of_growth {h s w answers tid r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (stdio : EngineStdio s) (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (number : Engine.syscallNumber call.entry.context = 2)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (retain : ∀ {c : Context} {id start count rem stack}, KernelFrame.Grows s.external c.kernel →
      Llama2c.OpenPathOk {s with external := c.kernel} (Engine.syscallArguments call.entry.context).arg1 →
      (Open.execute (.decode (Engine.syscallArguments call.entry.context))).run c =
        .error (.input (.grewStack id start count rem)) →
      c.kernel.mappingAt? ⟨id⟩ ((start+count)*BackingStore.pageSize) = some stack →
      Llama2c.OpenPathOk {s with external := StackGrowth.grow c.kernel ⟨id⟩ start count stack.permissions stack.kind}
        (Engine.syscallArguments call.entry.context).arg1) : ReplyEffect s r := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨image,flags,path⟩ := (mi.childCalls.noWriteOpen tid child call).2.2.2.2.2 number
  obtain ⟨current, found, _⟩ := pendingSyscall_lookup call
  have only := (KernelFrame.childApart mi found child).2.1
  have fields : Fields s s.external := ⟨mi.childCalls.gate, mi.childFds.toChildFdTables, mi.childCalls.rseq,
    Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions⟩
  rw [number] at ran
  apply (fun result : Fields s r.kernel ∧ Walk.NoRestore r.outcome => result.1.reply result.2)
  refine Walk.dispatch_fields (s := s) (handler := Handler.returning fun a => growingStacks (Open.execute (.decode a)))
    (by rfl : catalog.lookup 2 = _) ?_ ran
  intro last outcome body
  obtain ⟨_, inner, good⟩ := Walk.returning_run body
  refine ⟨?_, good⟩
  apply KernelFrame.stack_retries_with (S := fun k => KernelFrame.Grows s.external k ∧
    Llama2c.OpenPathOk {s with external := k} raw.arg1) (Q := fun _ k => Fields s k)
    ⟨.refl,path⟩ _ _ inner
  · rintro c id start count rem stack ⟨growth,valid⟩ failed boundary
    exact ⟨growth.grow _ _ _ _ boundary,retain growth valid failed boundary⟩
  · rintro c last value ⟨growth,valid⟩ inner
    have q := growth.quiet
    have rows (id : Tid) : c.kernel.task? id = s.external.task? id := by simp only [KernelData.task?,q.tasks]
    have row := (rows tid).trans found
    have cur : c.kernel.currentTask? = some call.task := by
      simp only [KernelData.currentTask?,q.current,current,Option.bind_some,row]
    have tree : c.kernel.fileSystem = s.external.fileSystem := by
      apply growth.induct_state (A := fun k => k.fileSystem = s.external.fileSystem) rfl
      intro k id start count stack _ ih
      unfold StackGrowth.grow; split <;> exact ih
    obtain ⟨rs,choice,⟨_,read⟩,actual,valueEq⟩ := Files.open_run_effect (request := (Open.Arguments.decode raw).toRequest) inner
    obtain ⟨_,t,saw,_,tab,vm,ft,_⟩ := Files.open_resources_of_ok read
    obtain rfl := Option.some.inj (saw.symm.trans cur)
    have table : s.external.fileTable? call.task.fileTable = some rs.fileTable := by
      simpa only [KernelData.currentFileTable?,cur,Option.bind_some,KernelData.fileTable?,q.tables] using ft
    have request : (Open.Arguments.decode raw).toRequest = readRequest raw.arg1 raw.arg3 := by
      change Open.Request.build _ _ raw.arg2 _ = _; rw [show raw.arg2 = _ from flags]; rfl
    rw [actual]
    clear actual valueEq
    revert choice
    rw [request]
    intro choice
    exact effect_open inv tree child row (fun id t hit => only id t ((rows id).symm.trans hit))
      ((childExecutable_of_task (s := s) (u := {s with external := c.kernel}) q.exe row found rfl).trans image)
      (fields.handled (.of_quiet q)) tab (open_fd_bound stdio call child image number table) vm valid choice

end ProvableZdr.Gate.Proof.Extra.ChildTrack
