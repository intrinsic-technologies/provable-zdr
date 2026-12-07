import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSlot
import ProvableZdr.Llama2c.ReadCheckpoint.Blocks
import ProvableZdr.Llama2c.Musl.Stdio.FopenNormalize

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition

/-- Main's physical stack window contains all eight stores of the reader prologue. -/
theorem checkpointRoom {l ds H s} (slot : CheckpointSlot l ds H s) (c : Call)
    (rsp : c.rsp = reg s .rsp) (mem : c.mem = s.external) : Room c := by
  have w := slot.locals.heap.window
  let top := (reg s .rsp + 24) + 968
  have addr : reg s .rsp = top - BitVec.ofNat 64 992 := by dsimp [top]; bv_omega
  have low := w.low
  have high := w.at_ (k := 992) (by decide)
  refine ⟨?_, ?_⟩
  · rw [rsp, addr, high]
    omega
  · rw [mem, rsp]
    have wr := w.writeAt (k := 1088) (n := 96) (by decide) (by decide)
    rw [show reg s .rsp - BitVec.ofNat 64 96 = (reg s .rsp + 24 + 968) - BitVec.ofNat 64 1088 by bv_omega]
    exact wr

/-- Execute the reader entry up to fopen, preserving the real return PC
    and the caller's frame stack. -/
theorem checkpointFopenSteps {l ds H s} (slot : CheckpointSlot l ds H s) (c : Call)
    (rsp : c.rsp = reg s .rsp) (mem : c.mem = s.external) (stack : List (Frame KernelData)) :
    ∃ t, Thread.enterFn Img.image "fopen" (fopenArgs c.args)
        (memStore (saved c) (c.rsp-96) (0x401f8c : BitVec 64)) (frames 1 0x401f8c stack) = some t ∧
      StepsLe Img.image 64 (block 0 (Img.Fn.read_checkpoint.b0 Img.place_read_checkpoint) c.args c.mem stack) t := by
  have step := fopenCall c (checkpointRoom slot c rsp mem) stack
  let m := memStore (saved c) (c.rsp-96) (0x401f8c : BitVec 64)
  let t : Thread KernelData := ⟨"fopen",0,0,⟨fopenArgs c.args,Img.Fn.fopen.b0 Img.place_fopen,m⟩,frames 1 0x401f8c stack⟩
  have entered : Thread.enterFn Img.image "fopen" (fopenArgs c.args) m (frames 1 0x401f8c stack) = some t := by
    rw [Thread.enterFn_of_func Musl.Stdio.Fopen.lookup, Thread.enter_of_func Musl.Stdio.Fopen.lookup]
    rfl
  change _ = Thread.Outcome.ofOption (Thread.enterFn Img.image "fopen" _ m _) at step
  rw [entered] at step
  exact ⟨t, entered, StepsLe.blockAt lookup step (by decide : max 1 (Img.Fn.read_checkpoint.counts 0).length ≤ 64)⟩

end ProvableZdr.Llama2c.ReadCheckpoint
