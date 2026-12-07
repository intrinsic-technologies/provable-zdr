import ProvableZdr.Llama2c.Main.Exit.Hooks
import ProvableZdr.Llama2c.Musl.Stdio.ExitTail
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileEmpty
import ProvableZdr.Llama2c.ReadCheckpoint.DiagnosticFile

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl
open Musl.Stdio Img Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

/-- The last FILE visit tail-calls close_file on stderr. Its zero-capacity
buffer precludes a callback. The real RET restores the parent's saved status at exit's handoff. -/
theorem stderrToExitOfStatus {c : Call} {files m v} (entry : Musl.Stdio.Exit.Entry c)
    (initial : Musl.Stdio.Exit.Initial c files) (view : Musl.Stdio.Exit.View c files m) (live : Musl.Stdio.Exit.Live c v)
    (file : FileRep m Musl.Stdio.stderr .stderr) (access : FileAccess m Musl.Stdio.stderr)
    (apart : Apart m (c.rsp-8) 8 Musl.Stdio.stderr fileBytes)
    (linkWr : Writable code c.mem c.rsp 8) (returnPC : c.ret=pc 19)
    (rs : List (Frame KernelData)) :
    ∃ out : CFG.Output Value KernelData Reg.count,
      StepsLe image 20 (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 v m (.call "exit" 10 (some ⟨64,pc 19⟩) :: rs))
        (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store rs) ∧
      out.values[3].get 32=(word c.args 3).setWidth 32 ∧ Writable code out.store (word out.values 4-8) 8 := by
  let frames : List (Frame KernelData) := .call "exit" 10 (some ⟨64,pc 19⟩) :: rs
  obtain ⟨inner,t,child,mem,enter,front⟩ := Musl.Stdio.Exit.tail entry initial view live frames
  have fp : ExitFile.fp inner=Musl.Stdio.stderr := child.arg
  have rd : Readable m (c.rsp-8) 8 := view.readable (entry.room.read 1)
  have wr : Writable code m (c.rsp-8) 8 := view.writable (entry.room.write 1 (by decide))
  have dis : Apart m c.rsp 8 (c.rsp-8) 8 := by
    simpa [StackWords.slot] using Apart.of_space' view.space (entry.room.apart 0 1 (by decide))
  have room : ExitFile.EmptyRoom inner := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
    all_goals simp only [mem,fp,child.sp,child.ret,returnPC]
    · exact access
    · exact file.nonnull
    · exact file.lock
    · exact wr
    · exact apart
    · exact view.readable (by simpa [StackWords.slot] using entry.room.read 0)
    · decide +kernel
    · exact rd
    · exact dis
    · exact (Llama2c.ReadCheckpoint.stderrBounds file).1
    · exact file.noPendingRead (.inr rfl)
  obtain ⟨out,⟨returned_,stored⟩,start,n,u,entered,limit,path,last⟩ :=
    ExitFile.emptyWithin.under (c:=inner) ⟨⟨rfl,rfl⟩,room⟩ frames
  obtain rfl := Option.some.inj (enter.symm.trans entered)
  have ret := child.returns returned_
  have accept : Frame.accepts (some ⟨64,pc 19⟩) out.tag = true := by rw [ret.1,returnPC]; rfl
  have link : Thread.ret image frames out = .next (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store rs) := by
    rw [show frames=.call "exit" 10 (some ⟨64,pc 19⟩)::rs from rfl,Thread.ret_call_of_accepts accept]
    exact congrArg Thread.Outcome.ofOption (Thread.enter_of_blocks Llama2c.Exit.func_exit rfl ..)
  have span : StepsLe image 17 t (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store rs) :=
    ⟨n+1,by omega,path.trans (.succ (last.trans link) (.zero _))⟩
  refine ⟨out,front.trans span,?_,?_⟩
  · exact (BitVec.setWidth_setWidth_of_le out.values[3].bits (by decide : 32 ≤ 64)).symm.trans
      (congrArg (BitVec.setWidth 32) ret.2.2.1)
  · rw [ret.2.1,BitVec.add_sub_cancel,stored]
    apply (ExitFile.pushFrame inner).writable
    rw [mem]; exact view.writable linkWr

/-- Specialization for the normal return from main. -/
theorem stderrToExit {c : Call} {m v} (entry : Musl.Stdio.Exit.Entry c)
    (initial : Musl.Stdio.Exit.Initial c []) (view : Musl.Stdio.Exit.View c [] m) (live : Musl.Stdio.Exit.Live c v)
    (file : FileRep m Musl.Stdio.stderr .stderr) (access : FileAccess m Musl.Stdio.stderr)
    (apart : Apart m (c.rsp-8) 8 Musl.Stdio.stderr fileBytes)
    (linkWr : Writable code c.mem c.rsp 8) (returnPC : c.ret=pc 19) (status : word c.args 3=0)
    (rs : List (Frame KernelData)) :
    ∃ out : CFG.Output Value KernelData Reg.count,
      StepsLe image 20 (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 v m (.call "exit" 10 (some ⟨64,pc 19⟩) :: rs))
        (exitAt 10 (Fn.exit.b10 place_exit) out.values out.store rs) ∧
      out.values[3].get 32=0 ∧ Writable code out.store (word out.values 4-8) 8 := by
  obtain ⟨out,path,status',slot⟩ := stderrToExitOfStatus entry initial view live file access apart linkWr returnPC rs
  exact ⟨out,path,by rw [status',status]; rfl,slot⟩

end ProvableZdr.Llama2c.Main.Exit
