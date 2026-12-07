import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

open Lean.Parser.Tactic in
local macro "pipe_body " n:ident " at " hyp:locationHyp : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe
    (`LinuxUser.Syscalls.Pipe ++ n.getId))) at $hyp:locationHyp)

/-- A first-pass pipe read checks the descriptor's nonblocking flag before it
enters the common read loop. Only the copy into the caller can stop the loop. -/
theorem pipeReadReturns {c : Context} {file opened id pipe tid t entry sp b n value last}
    (pages : WriterPages c.kernel) (growth : c.failedGrowths ≠ none)
    (live : c.kernel.pipe? id = some pipe) (cur : c.kernel.current = some tid)
    (row : c.kernel.currentTask? = some t) (space : c.kernel.currentSpace? = some sp)
    (parent : t.space = ⟨0⟩) (saved : t.phase = .syscall entry)
    (clean : VM.NoKvm c.kernel) (err : (Pipe.read file opened id b n).run c = .ok (.returns value,last)) :
    last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel := by
  let size := min n.toNat Files.maxRwCount
  let bs : List UserBuffer := [⟨b.toNat,size⟩]
  change ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
    file opened id bs size).run c = .ok (.returns value,last) at err
  pipe_body readIterator at err
  by_cases zero : size == 0
  · simp [zero,StateT.run_pure] at err
    cases err
    exact ⟨row,clean⟩
  have grabbed : (privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id c = .ok (pipe,c) := pipe_lookup_run live
  simp only [zero,StateT.run,Bind.bind,get,getThe,MonadStateOf.get,pure] at err
  cases empty : pipe.isEmpty <;> cases writers : c.kernel.pipeHasWriter id <;>
    cases nonblock : opened.hasFlag Files.OpenFlags.O_NONBLOCK <;>
    simp only [nonblock,Bool.and_false,Bool.false_eq_true,ite_false] at err
  all_goals try (cases err <;> exact ⟨row,clean⟩)
  all_goals try pipe_body readPass at err
  all_goals simp only [Bind.bind,StateT.bind,grabbed,Except.bind,get,getThe,MonadStateOf.get,StateT.get,pure,StateT.pure,Except.pure,
    empty,writers,nonblock,Bool.and_true,Bool.false_and,Bool.and_false,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at err
  all_goals try contradiction
  all_goals try (cases err; exact ⟨row,clean⟩)
  all_goals try (solve | simp [bs,get, getThe, MonadStateOf.get, StateT.get, bind, StateT.bind,
    pure, StateT.pure, Except.bind, Except.pure, block, getSyscallEntry, getCurrentTask, row, saved,
    modifyCurrentTask, getCurrent, cur, setKernel, modifyKernel, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet] at err <;> cases err <;> exact ⟨row,clean⟩)
  -- lean-x86: the pass reads the reply's count, copies that prefix, then accepts the count
  -- (`readCount`, `scatterWithCount … count`, `Pipe.ReadChoice.ofCount`); each step keeps the tables.
  all_goals
    have s1 := WriteStep.countStep c.kernel c rfl growth
    cases r1 : readCount c with
    | error stop => rw [r1] at err; cases err
    | ok p1 =>
      obtain ⟨count,c1⟩ := p1
      rw [show readCount.run c = .ok (count,c1) from r1] at s1
      rw [r1] at err
      dsimp only at err
      have s2 := WriteStep.discardStep (WriteStep.scatter pages row parent space bs (pipe.peek size) count)
        c1 s1.tables s1.growth
      cases r2 : discard (Files.scatterWithCount bs (pipe.peek size) count) c1 with
      | error stop => rw [r2] at err; cases err
      | ok p2 =>
      obtain ⟨u,c2⟩ := p2
      rw [show (discard (Files.scatterWithCount bs (pipe.peek size) count)).run c1 = .ok (u,c2) from r2] at s2
      rw [r2] at err
      dsimp only at err
      have s3 := WriteStep.ofCountStep c.kernel (pipe.peek size).length count c2 s2.tables s2.growth
      cases r3 : Pipe.ReadChoice.ofCount (pipe.peek size).length count c2 with
      | error stop => rw [r3] at err; cases err
      | ok p3 =>
      obtain ⟨choice,mid⟩ := p3
      rw [show (Pipe.ReadChoice.ofCount (pipe.peek size).length count).run c2 = .ok (choice,mid) from r3] at s3
      rw [r3] at err
      dsimp only at err
      have kernel : mid.kernel = {c.kernel with backing := mid.kernel.backing} := s3.tables
      have selected : mid.kernel.currentTask? = some t := by rw [kernel]; exact row
      have clean' : VM.NoKvm mid.kernel := by rw [kernel]; exact ⟨clean.files,clean.vms⟩
      pipe_body setPipe at err
      pipe_body notifyWriters at err
      simp [modifyKernel,setKernel,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,pure,
        modify,modifyGet,MonadStateOf.modifyGet,StateT.modifyGet,Except.bind,Except.pure] at err
      repeat' split at err
      all_goals
        cases err
        refine ⟨selected,?_⟩
        constructor
        · first
          | exact clean'.files
          | exact (VM.noKvm_mapEpolls clean' _).files
        · exact clean'.vms

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
