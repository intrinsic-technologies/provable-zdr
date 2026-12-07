import ProvableZdr.Llama2c.ChatLoop.Output.FirstWriterReturn
import ProvableZdr.Llama2c.Musl.Stdio.StdoutPrefix

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio StdoutWrite Img

/-- The pipe ioctl has no output store. The timer and phase changes around
    that reply preserve both return addresses when the regular writer starts. -/
theorem firstWriterFrame {initial c prior m tid inner}
    (timers : VisitTimers initial c.mem) (expired : TimersExpired (installed c) prior)
    (phase : PhaseChanged prior m tid) (current : prior.current = some tid)
    (child : Child c LinuxUser.Syscalls.Errno.ENOTTY.result m inner) (ret : c.Returnable)
    (spill : Writable code c.mem (c.rsp-32) 8)
    (apart : ∀ r ∈ writes c, Apart c.mem c.rsp 8 r.1 r.2) :
    inner.ret = 0x40f15a ∧ Memory.space inner.mem = Memory.space c.mem ∧
      memLoad inner.mem c.rsp 64 = c.ret ∧ VisitTimers initial inner.mem := by
  have install := installedFrame c
  have io := phase.memory current
  have hs := io.1.trans expired.memory.1
  have hb := io.2.trans expired.memory.2.1
  have view : Memory.space m = Memory.space c.mem := (congrArg (·.getD {}) hs).trans install.space
  have saved : memLoad m c.rsp 64 = c.ret := (Musl.memLoad_of_memory hs hb _ _).trans
    (install.load ret.1.1 (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact apart _ (by simp [writes])))
  have flag : KeptBytes m (lineMode c LinuxUser.Syscalls.Errno.ENOTTY.result m) [(word c.args 7+144,4)] := KeptBytes.store ..
  have pushed := KeptBytes.store (lineMode c LinuxUser.Syscalls.Errno.ENOTTY.result m) (c.rsp-32) (0x40f15a : Ptr)
  have wr : Writable code m (c.rsp-32) 8 := ⟨spill.1,Accessible.of_space' view spill.2.1,fun x hx => Apart.of_space' view (spill.2.2 x hx)⟩
  have head := flag.load (a := c.rsp) (n := 64) ret.1.1 (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact Apart.of_space' view (apart _ (by simp [writes])))
  have outer := pushed.load (a := c.rsp) (n := 64) ret.1.1 (by
    intro r hr; obtain rfl := List.mem_singleton.mp hr; exact Apart.of_space' (flag.space.trans view) (apart _ (by simp [writes])))
  have timed := (((timers.afterWrites install).afterExpiry expired).afterPhase phase current).afterWrites (flag.trans pushed)
  change memLoad inner.mem inner.rsp 64 = _ ∧ _
  rw [child.memory,child.stack]
  exact ⟨memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (flag.writable wr),
    pushed.space.trans (flag.space.trans view),outer.trans (head.trans saved),timed⟩

end ProvableZdr.Llama2c.ChatLoop.Output
