import ProvableZdr.Llama2c.RunState.Diagnostic
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Diagnostic
import ProvableZdr.Llama2c.Musl.Fn.ExitDrainedGame

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Img.Fn.malloc_run_state

/-- Fwrite returns to the two instructions that call exit(1). The stored
    item count is unrestricted at this handoff. -/
theorem messageExitEdge {v m w dst} (args : Diagnostic.Message v m w) (stack : Frames)
    (link : Writable Img.code m (word v 4-8) 8)
    (room : Writable Img.code dst (word v 4-8) 8) :
    let c : Call := ⟨w,Diagnostic.pushed v m 0x4017af⟩
    PipeWrite.ExitEdge c (Diagnostic.frames 23 0x4017af stack) 1 2 dst := by
  intro c out abi store
  have saved : c.ret = 0x4017af := by
    change memLoad (memStore m (word v 4-8) (0x4017af : BitVec 64)) (word w 4) 64 = _
    rw [args.sp]
    exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ link
  have tag := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64,p⟩ : Value)) saved)
  have popped : Thread.ret Img.image (Diagnostic.frames 23 0x4017af stack) out =
      .next (block 23 (b23 π) out.values out.store stack) := by
    rw [Diagnostic.frames,Thread.ret_call,tag,ite_eq_left (by simp [Frame.accepts]),
      Thread.enter_of_func lookup]
    rfl
  have sp : word out.values 4 = word v 4 := by
    rw [abi.2.1]
    change word w 4 + 8 = word v 4
    rw [args.sp]
    bv_omega
  have canPush : Writable Img.code out.store (word out.values 4-8) 8 := by
    rw [sp,store]
    exact room
  obtain ⟨next,step,status,_,_⟩ := Diagnostic.exitOne out.values out.store stack canPush
  let k := Diagnostic.pushed out.values out.store 0x4017b9
  let frames := Diagnostic.frames 24 0x4017b9 stack
  have entered : ∃ u, Thread.enterFn Img.image "exit" next k frames = some u := by
    rw [Thread.enterFn_of_func Exit.func_exit]
    exact ⟨_,rfl⟩
  obtain ⟨u,ent⟩ := entered
  rw [show Thread.enterFn Img.image "exit" next _ _ = some u from ent] at step
  exact ⟨_,next,k,frames,u,popped,status,ent,2,Nat.le_refl _,StepsN.of_blockStep (F:=ir π) lookup step⟩

end ProvableZdr.Llama2c.RunState.Machine
