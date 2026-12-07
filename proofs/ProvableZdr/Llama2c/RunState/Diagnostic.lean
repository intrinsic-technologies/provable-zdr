import ProvableZdr.Llama2c.RunState.Frame
import ProvableZdr.Llama2c.Musl.Stdio.FwriteDirect

namespace ProvableZdr.Llama2c.RunState.Diagnostic
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state Musl.Stdio

def pushed (v : Regs) (m : KernelData) (pc : BitVec 64) := memStore m (word v 4-8) pc
def frames (i : Nat) (pc : BitVec 64) (s : Frames) : Frames := .call "malloc_run_state" i (some ⟨64,pc⟩) :: s

structure Message (v : Regs) (m : KernelData) (w : Regs) : Prop where
  text : word w 7=0x413000
  width : word w 6=1
  count : word w 2=15
  stream : word w 1=memLoad m 0x416fc0 64
  sp : word w 4=word v 4-8
  kept : RegistersKeptBut [1,2,4,6,7] v w

theorem fwrite (v : Regs) (m : KernelData) (s : Frames)
    (rd : Readable m 0x416fc0 8) (wr : Writable Img.image.code m (word v 4-8) 8) :
    ∃ w, (block 22 (b22 π) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "fwrite" w (pushed v m 0x4017af) (frames 23 0x4017af s)) ∧ Message v m w := by
  have err : π.pc code 156+7+(π.rel32 code 16).signExtend 64=0x416fc0 := by decide +kernel
  have pc : π.pc code 158=0x4017af := by decide +kernel
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  unfold block; rw [Thread.blockStep_enter lookup,b22_eval]; dsimp only
  rw [err,ite_eq_left rd,ite_eq_left wr,Thread.transfer_call_fn,pc]
  exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩⟩

/-- The diagnostic return value is unrestricted, including a short write. -/
theorem exitOne (v : Regs) (m : KernelData) (s : Frames)
    (wr : Writable Img.image.code m (word v 4-8) 8) :
    ∃ w, (block 23 (b23 π) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image "exit" w (pushed v m 0x4017b9) (frames 24 0x4017b9 s)) ∧
      word w 7=1 ∧ word w 4=word v 4-8 ∧ RegistersKeptBut [4,7] v w := by
  have pc : π.pc code 160=0x4017b9 := by decide +kernel
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  unfold block; rw [Thread.blockStep_enter lookup,b23_eval,ite_eq_left wr,Thread.transfer_call_fn,pc]
  exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩

end ProvableZdr.Llama2c.RunState.Diagnostic
