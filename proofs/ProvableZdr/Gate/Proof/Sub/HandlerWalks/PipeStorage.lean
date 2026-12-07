import ProvableZdr.Gate.Proof.Sub.HandlerWalks.CopyRun
import ProvableZdr.Gate.LinuxLemmas.PipeRead
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeCopy
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Contracts Receive

/-- The scalar user buffer is in the gate's writable, private ELF segment. -/
def ReadSpan (a n : Nat) : Prop :=
  a + n ≤ AddressSpace.userAddressLimit ∧ ∀ i < n, Pid1BssAddress (a+i)

theorem ReadSpan.prefix {a m n} (span : ReadSpan a n) (bound : m ≤ n) : ReadSpan a m :=
  ⟨by have := span.1; omega,fun i hi => span.2 i (Nat.lt_of_lt_of_le hi bound)⟩

structure ReadStorage (k u : KernelData) : Prop where
  memory : CopyMemory k u
  clean : VM.NoKvm k → VM.NoKvm u

private theorem ReadStorage.same (k : KernelData) : ReadStorage k k := ⟨.same rfl rfl rfl,id⟩

private theorem counted_storage {ctx : Context} {a len : Nat} {bytes : List UInt8}
    (ready : BssSpaceReady ctx.kernel) (span : ReadSpan a len) (fits : bytes.length ≤ len) :
    CopyRun ctx (Contracts.Sink.scatterRead [⟨a,len⟩] bytes) (fun _ last => ReadStorage ctx.kernel last.kernel) := by
  apply CopyRun.of_result
  · intro i st n rem failed
    exact (privconst% ProvableZdr.Gate.Proof.Sub.ReadParts.MachineBssRel ProvableZdr.Gate.Proof.ReadParts.scatter_bss_no_grewStack)
      ready fits span.2 failed
  · intro used last done_
    rcases scalar_copy_count fits span.1 done_ with ⟨_,_,same⟩ | ⟨le,copy⟩
    · rw [same]; exact .same _
    · have kept := (Attempt.copyToUser_frame copy).1
      apply ReadStorage.mk
      · apply CopyMemory.copy ready _ copy
        intro i hi
        have size := List.length_take_le used bytes
        exact span.2 i (by omega)
      · intro clean
        exact ⟨fun i f hit => clean.files i f (kept.openFiles ▸ hit),kept.kvm ▸ clean.vms⟩

private theorem block_storage {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en) (w : Wait) :
    CopyRun c (block w) (fun _ last => ReadStorage c.kernel last.kernel) := by
  simp [CopyRun,block,getSyscallEntry,modifyCurrentTask,getCurrentTask,getCurrent,modifyKernel,setKernel,
    KernelData.currentTask?,ready.cur,found,pending,bind,StateT.bind,StateT.run,pure,StateT.pure,
    get,getThe,MonadStateOf.get,StateT.get,modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,
    Except.bind,Except.pure]
  exact ⟨.same rfl rfl rfl,fun clean => ⟨clean.files,clean.vms⟩⟩

set_option quotPrecheck false in
local notation "Pass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
set_option quotPrecheck false in
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf

private theorem pipe_pass_storage {ctx : Context} {task en} (ready : BssSpaceReady ctx.kernel)
    (found : ctx.kernel.task? pid1 = some task) (pending : task.phase = .syscall en)
    (file opened id a len first) (span : ReadSpan a len) :
    CopyRun ctx (Pass file opened id [⟨a,len⟩] len first) (fun _ last => ReadStorage ctx.kernel last.kernel) := by
  rw [LinuxLemmas.PipeRead.readPass_eq]
  change CopyRun ctx (PipeOf id >>= _) _
  cases atPipe : ctx.kernel.pipe? id with
  | none =>
    unfold CopyRun
    rw [StateT.run_bind,(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_absent) ctx atPipe]
    intros _ _ _ _ eq; cases eq
  | some p =>
    apply CopyRun.after_ok ((privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) ctx atPipe)
    cases empty : p.isEmpty with
    | true =>
      simp only [ite_true]
      apply CopyRun.after_ok (m := (get : SysM Context)) (show (get : SysM Context).run ctx = .ok (ctx,ctx) from rfl)
      split
      · exact ReadStorage.same _
      · split
        · intros _ _ _ _ eq; cases eq
        · exact block_storage ready found pending _
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      apply CopyRun.then_do (counted_storage ready span (by simp [Pipe.peek,Nat.min_le_left]))
      intro copied after stored
      try dsimp only
      split <;> split
      all_goals
        refine ⟨stored.memory.trans (.same rfl rfl rfl),?_⟩
        intro clean
        have base := stored.clean clean
        let updated := {after.kernel with pipes := after.kernel.pipes.insert id (p.consume (p.consumedLength len copied))}
        have clean0 : VM.NoKvm updated := ⟨base.files,base.vms⟩
        first
        | exact clean0
        | exact VM.noKvm_mapEpolls (k := updated) clean0 _
        | exact VM.noKvm_mapEpolls (VM.noKvm_mapEpolls (k := updated) clean0 _) _

theorem issued_pipe_storage {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en)
    (file opened id) (addr count : BitVec 64) (span : ReadSpan addr.toNat count.toNat) :
    CopyRun c (Pipe.read file opened id addr count) (fun _ last => ReadStorage c.kernel last.kernel) := by
  let len := min count.toNat maxRwCount
  change CopyRun c (if len == 0 then pure _ else PipeOf id >>= _) _
  split
  · exact ReadStorage.same _
  · cases row : c.kernel.pipe? id with
    | none =>
      unfold CopyRun
      rw [StateT.run_bind,(privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_absent) c row]
      intros _ _ _ _ eq; cases eq
    | some p =>
      apply CopyRun.after_ok ((privconst% ProvableZdr.Gate.Contracts.Launch.StatusHandler ProvableZdr.Gate.Proof.MarkerHistory.pipe_found) c row)
      apply CopyRun.after_ok (m := (get : SysM Context)) (show (get : SysM Context).run c = .ok (c,c) from rfl)
      split
      · exact ReadStorage.same _
      · exact pipe_pass_storage ready found pending _ _ _ _ _ _ (span.prefix (Nat.min_le_left _ _))

theorem resuming_pipe_storage {c : Context} {t en} (ready : BssSpaceReady c.kernel)
    (found : c.kernel.task? pid1 = some t) (pending : t.phase = .syscall en)
    (file opened id) (fileAt : c.kernel.openFiles.openFiles.get? file = some opened) (pipe : opened.target = .pipe id)
    (a len : Nat) (span : ReadSpan a len) :
    CopyRun c (Pipe.resumeRead file [⟨a,len⟩] len) (fun _ last => ReadStorage c.kernel last.kernel) := by
  unfold Pipe.resumeRead
  apply CopyRun.after_ok (Extra.KernelStop.held_pipe_run fileAt pipe)
  exact pipe_pass_storage ready found pending _ _ _ _ _ _ span

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
