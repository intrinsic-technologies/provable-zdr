import Lean
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeAllocKernel
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePipe
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PrepWriter

/-! # `PipeAllocSole`

At a `pipe2` reply in the Prepare window the kernel is either kept (the failed BSS copy) or is the
two installations of `installPair` (`pipe_kernel`, the kernel half of `prepare_pipe_frame`). Every
pipe but the fresh one keeps its sole writer and the fresh pipe gets one, given that no open
description names the fresh pipe: each pipe an open description names is a pipe of the kernel
(`OpenPipesLive`, the statement of the named leaf `openPipeLive`). -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open Pid1OpenSites.Launch
open ProvableZdr.Gate.Proof.Launch (Pipe2Which PendingPipe2)

open Lean in
local macro "prep%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
    (`ProvableZdr.Gate.Proof.Launch ++ n.getId)))

/-- Copy of `ProvableZdr.Gate.Proof.freshPipe_absent` (Contracts/Descriptors/Pipes). -/
theorem fresh_pipe_absent (k : KernelData) : k.pipes.contains k.freshPipe = false := by
  unfold KernelData.freshPipe
  cases top : k.pipes.maxKey? with
  | none => exact Std.TreeMap.contains_of_isEmpty (Std.TreeMap.maxKey?_eq_none_iff.mp top)
  | some highest =>
    apply Bool.eq_false_iff.mpr
    intro held
    have le := (Std.TreeMap.maxKey?_eq_some_iff_mem_and_forall.mp top).2 _
      (Std.TreeMap.contains_iff_mem.mp held)
    revert le
    simp [compare, compareOfLessAndEq]

/-- The statement of the named leaf `openPipeLive`. -/
def OpenPipesLive : Prop :=
  ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
    ∀ {id : OpenFileId} {file : OpenFile} {p : PipeId},
      s.external.openFiles.openFiles.get? id = some file → file.target = .pipe p →
      s.external.pipes.contains p = true

/-- The kernel after a `pipe2` reply: kept, or `installPair` with PID 1 back in user mode. -/
theorem pipe_kernel {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) (which : Pipe2Which)
    (pend : PendingPipe2 which.fildes which.retPC s) (step : Engine.step P s (.reply answers) = .next u es) :
    Kept s.external u.external ∨
      ∃ tb rd wr b t, u.external = (installPair s.external tb rd wr b).setTask pid1 t := by
  obtain ⟨p,hit,num,addr,flags,_⟩ := pend.call
  obtain ⟨r,dispatch,complete⟩ := launch_reply_dispatch inv hit step
  rw [num] at dispatch
  have rawDispatch := dispatch
  let a := Engine.syscallArguments p.entry.context
  let body := Pipe.create which.fildes 0x80000
  let ctx : Context := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩
  have catalog : Syscalls.catalog.lookup 293 = some (Handler.returning fun args =>
      growingStacks (Pipe.create args.arg1 (args.arg2.setWidth 32))) := rfl
  unfold Syscalls.execute at dispatch
  rw [catalog] at dispatch
  dsimp only [Handler.returning] at dispatch
  rw [addr,flags] at dispatch
  change Syscalls.runOutcome s.external answers
    (withDriverReleaseOnReturn (Syscalls.Outcome.returns <$> growingStacks body)) _ = .ok r at dispatch
  have bounds : 0x408000 ≤ which.fildes.toNat ∧ which.fildes.toNat+8 ≤ 0x554728 ∧
      which.fildes.toNat+8 ≤ (which.fildes.toNat / BackingStore.pageSize + 1)*BackingStore.pageSize := by
    cases which <;> decide
  have raw := (prep% pipe_create_bss_outcome) inv (call := p) which.fildes bounds.1 bounds.2.1 bounds.2.2
    {ctx with failedGrowths := some []} rfl rfl
  have retried := (prep% growingStacks_single_prep) body ctx raw.1
  cases run : body.run {ctx with failedGrowths := some []} with
  | error why =>
    exact ((prep% runOutcome_err) ((prep% withDriverRelease_err)
      ((prep% map_outcome_err) (retried.1 why run))) dispatch).elim
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    obtain ⟨empty,result⟩ := raw.2 v mid run
    have files := pipe_create_files run
    have old : s.external.task? pid1 = some p.task := Option.get_mem p.present
    have kept : mid.kernel.current = s.external.current ∧ mid.kernel.tasks = s.external.tasks ∧
        mid.kernel.processes = s.external.processes ∧ mid.kernel.drivers.nsmRequests = s.external.drivers.nsmRequests ∧
        VM.NoKvm mid.kernel ∧ CopyMemory s.external mid.kernel := by
      rcases result with ⟨_,_,cur,tasks,procs,spaces,_,opens,_,log,kvm,sp,bytes,b,mapped,len,wrote,back⟩ |
        ⟨_,sp,_,_,rd,wr,_,b,_,_,_,mapped,_,_,_,rfl,rfl,rfl,wrote,state⟩
      · refine ⟨cur,tasks,procs,log,⟨fun i f fd => inv.endpoint.noKvm.files i f (opens ▸ fd),
          kvm ▸ inv.endpoint.noKvm.vms⟩,pipe_pair_memory mapped wrote ?_ spaces back files⟩
        intro j small
        exact ⟨by omega,by omega⟩
      · have safe0 : VM.NoKvm {s.external with backing := b} := ⟨inv.endpoint.noKvm.files,inv.endpoint.noKvm.vms⟩
        have safe1 := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
          ProvableZdr.Gate.Proof.ForkHistory.noKvm_installOpenFile_pipe)
          safe0 p.task.fileTable rd s.external.freshPipe OpenFlags.O_RDONLY true
        have safe2 := (privconst% ProvableZdr.Gate.Proof.Machine.ForkHistoryFdsPid1
          ProvableZdr.Gate.Proof.ForkHistory.noKvm_installOpenFile_pipe)
          safe1 p.task.fileTable wr s.external.freshPipe OpenFlags.O_WRONLY true
        rw [state]
        refine ⟨rfl,rfl,rfl,rfl,⟨safe2.files,safe2.vms⟩,pipe_pair_memory mapped wrote ?_ rfl rfl rfl⟩
        intro j small
        change j < 8 at small
        exact ⟨by omega,by omega⟩
    obtain ⟨cur,tasks,procs,log,safe,copy⟩ := kept
    have atTask : mid.kernel.task? pid1 = some p.task := by simpa only [KernelData.task?,tasks] using old
    have selected := cur.trans p.selected
    have done_ := (prep% withDriverRelease_noop_returns) ((prep% map_outcome_returns) (retried.2 _ _ run))
      safe.allKvmReferenced ⟨p.task,by simp [KernelData.currentTask?,selected,atTask]⟩
    have rawEq := (prep% runOutcome_returns) done_ dispatch
    have eq : r = ⟨.returns v,mid.kernel,mid.events⟩ := rawEq
    subst r
    rw [empty] at complete
    obtain ⟨uEq,rfl⟩ := (prep% completeSyscall_return_prep) inv mi selected atTask complete
    have after : u.external = mid.kernel.setTask pid1 {p.task with phase := .user} := by rw [uEq]; rfl
    rcases result with bad | ⟨zero,good⟩
    · obtain ⟨_,_,_,_,_,_,tables,opens,_⟩ := bad
      left
      apply Kept.of_eq
      · rw [after]; exact opens
      · rw [after]; exact tables
    · subst v
      right
      obtain ⟨table,rd,wr,tab,choices,sp,b,mapped,stored,kernel⟩ :=
        Pid1Prov.forkPipeChoice_after_install inv p (addr ▸ which.fildes_cases) (by rw [flags]; rfl) rawDispatch rfl
      refine ⟨p.task.fileTable, rd, wr, b, {p.task with phase := .user}, ?_⟩
      rw [after]
      exact congrArg (fun k : KernelData => k.setTask pid1 {p.task with phase := .user}) kernel

/-- **`PipeAllocSole`**, given `OpenPipesLive`. -/
theorem pipeAllocSole (live : OpenPipesLive) : PipeAllocSole := by
  intro h s w u es answers which inv mi pend step p old
  have unnamed : ∀ id f, s.external.openFiles.openFiles.get? id = some f →
      f.target ≠ .pipe s.external.freshPipe := by
    intro id f got target
    have := live inv got target
    rw [fresh_pipe_absent] at this
    cases this
  rcases pipe_kernel inv mi which pend step with kept | ⟨tb, rd, wr, b, t, after⟩
  · by_cases fresh : p = s.external.freshPipe
    · subst fresh
      apply none_sole
      intro id wu
      obtain ⟨f, got, target, _⟩ := kept.writer wu
      exact unnamed id f got target
    · exact (old fresh).of_kept kept
  · rw [after]
    exact SoleWriter.of_kept (k := installPair s.external tb rd wr b) (Kept.of_eq rfl rfl)
      (pair_sole s.external tb rd wr b p unnamed old)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
