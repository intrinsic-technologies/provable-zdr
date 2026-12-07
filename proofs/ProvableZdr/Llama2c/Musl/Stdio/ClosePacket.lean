import ProvableZdr.Llama2c.Musl.Stdio.CloseEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Close
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM

/-- For a live ordinary descriptor the only accepted close packet is value 0.
This equation holds for both CPU configurations used by the VM and recorder. -/
theorem packet {k a next} (h : CloseOutcome k a 0 next) (nk : NoKvm k) (ans : List Answer) (μ : CpuInfo) :
    Syscalls.execute k Files.Close.number a ans μ =
      match ans with
      | [] => .error (.input .missing)
      | .value 0::tail => if tail=[] then .ok ⟨.returns 0,next,[]⟩ else .error (.input .extra)
      | _ => .error (.input .invalid) := by
  generalize eq : (0 : BitVec 64)=raw at h
  cases h with
  | badf => contradiction
  | @closed task table entry found tableFound slot someFile gap =>
    obtain ⟨opened,seen⟩ := Option.isSome_iff_exists.mp someFile
    let dst := closeKernel k task (a.arg1.setWidth 32).toNat entry.openFileId
    have keep := closeKernel_releaseKept nk task (a.arg1.setWidth 32).toNat entry.openFileId
    have present : dst.currentTask?.isSome=true := by
      have same : dst.currentTask?=k.currentTask? := by
        unfold KernelData.currentTask? KernelData.task?; rw [show dst.current=k.current from keep.current,show dst.tasks=k.tasks from keep.tasks]
      rw [same,found]; rfl
    have ctx := descriptorContext_run k table _ entry opened ⟨k,ans,[],none,μ⟩ slot seen
    let body := Outcome.returns <$> Files.Close.execute (Files.Close.Arguments.decode a)
    have reduce : body.run ⟨k,ans,[],none,μ⟩ =
        match ans with
        | [] => .error (.input .missing)
        | .value 0::tail => .ok (.returns 0,⟨dst,tail,[],none,μ⟩)
        | _ => .error (.input .invalid) := by
      simp only [body,Files.Close.execute,Files.Close.Arguments.decode,getFileTable,StateT.run_map,
        StateT.run_bind,StateT.run_get,pure_bind,tableFound,StateT.run_pure,ctx]
      simp only [getCurrentTask,StateT.run,bind,StateT.bind,get,getThe,MonadStateOf.get,
        StateT.get,found,pure,StateT.pure,Except.pure,Except.bind,gap.gap]
      cases ans with
      | nil => rfl
      | cons a rest =>
        cases a <;> first | rfl | skip
        rename_i n
        cases n with
        | zero =>
          have release : (k.modifyFileTable task.fileTable (·.erase (a.arg1.setWidth 32).toNat)
              ).releaseOpenFile entry.openFileId = dst := by
            have r := quietClose_release gap
            simp only [KernelData.releaseOpenFileChecked, gap.gap, pure, Except.pure,
              Except.ok.injEq] at r
            exact r
          have outputs := setReleased_sameSockets ⟨k, rest, [], none, μ⟩ dst keep.sockets
          simp only [StateT.run] at outputs
          simp only [Files.Close.Choice.read, readAnswer, bind, StateT.bind, get, getThe,
            MonadStateOf.get, StateT.get, set, StateT.set, MonadStateOf.set, pure, StateT.pure,
            Except.pure, Except.bind, Functor.map, applyRelease, Files.Close.effect, release,
            Effect.returning]
          simp only [outputs] <;> rfl
        | succ n => rfl
    change runOutcome k ans (withDriverReleaseOnReturn body) μ=_
    cases ans with
    | nil => exact runOutcome_release_error k [] body _ reduce
    | cons item rest =>
      cases item <;> first | exact runOutcome_release_error k _ body _ reduce | skip
      rename_i n; cases n with
      | zero => exact runOutcome_release_rest k dst _ rest body 0 reduce keep.noKvm.allKvmReferenced present
      | succ n => exact runOutcome_release_error k _ body _ reduce

end ProvableZdr.Llama2c.Musl.Stdio.Close
