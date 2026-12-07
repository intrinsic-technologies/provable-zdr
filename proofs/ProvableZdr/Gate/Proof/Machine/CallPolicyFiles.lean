import ProvableZdr.Gate.Proof.Machine.CallPolicy

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude

theorem ioctlReply {s u : KernelState} {ans es c} (mi : MachineInv s)
    (call : (Edge.mk s (.reply ans) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 16) :
    ∃ f, (Edge.mk s (.reply ans) u es).callFile c = some f ∧ installed.nsm.isDevice f = true := by
  rcases c with ⟨tid, n, a, value⟩
  change tid = pid1 at pid
  subst tid
  obtain ⟨ref, _, number, args, _⟩ := Contracts.Attempt.call_reply rfl call
  have raw : Engine.syscallNumber ref.entry.context = 16 := BitVec.eq_of_toNat_eq (number.symm.trans nr)
  change a = _ at args
  obtain ⟨table, current, fd, descriptor, target, _⟩ := mi.fds.nsmIoctl.1 ref raw rfl
  have selected : s.external.current = some pid1 := ref.selected
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have tableOf : s.external.fileTable? ref.task.fileTable = some table := by
    simpa only [KernelData.currentFileTable?, KernelData.currentTask?, selected,
      Option.bind_some, task] using current
  have slot := fd.descriptorPresent
  rw [descriptor] at slot
  refine ⟨fd.openFile, ?_, ?_⟩
  · change descriptorFile? s pid1 (a.arg1.setWidth 32).toNat = some fd.openFile
    simpa only [descriptorFile?, args, Option.bind_eq_bind, task,
      Option.bind_some, tableOf, slot] using fd.openFilePresent
  · change (fd.openFile.target == OpenTarget.driver (.nsm 2)) = true
    rw [target]
    rfl

private theorem readFds {nr : Nat} {args : Syscalls.RawArguments}
    (registers : Llama2c.argsOk nr args = true) (read : nr = 0 ∨ nr = 19) :
    args.arg1 = 0 ∨ args.arg1 = 3 ∨ args.arg1 = 4 := by
  rcases read with rfl | rfl
  · simpa [Llama2c.argsOk, Llama2c.SYS_read, Llama2c.fdIn] using registers
  · exact (show (args.arg1 = 0 ∨ args.arg1 = 3 ∨ args.arg1 = 4) ∧ args.arg3 = 2 from by
      simpa [Llama2c.argsOk, Llama2c.fdIn, Llama2c.SYS_readv, Llama2c.SYS_read,
        Llama2c.SYS_write, Llama2c.SYS_open, Llama2c.SYS_close, Llama2c.SYS_lseek,
        Llama2c.SYS_mmap, Llama2c.SYS_mprotect, Llama2c.SYS_munmap, Llama2c.SYS_brk,
        Llama2c.SYS_ioctl] using registers).1

private theorem writeFds {nr : Nat} {args : Syscalls.RawArguments}
    (registers : Llama2c.argsOk nr args = true) (write : nr = 1 ∨ nr = 20) :
    args.arg1 = 1 ∨ args.arg1 = 2 := by
  rcases write with rfl | rfl
  · simpa [Llama2c.argsOk, Llama2c.SYS_read, Llama2c.SYS_write, Llama2c.fdIn] using registers
  · exact (show (args.arg1 = 1 ∨ args.arg1 = 2) ∧ args.arg3.toNat ≤ 2 from by
      simpa [Llama2c.argsOk, Llama2c.fdIn, Llama2c.SYS_readv, Llama2c.SYS_writev,
        Llama2c.SYS_read, Llama2c.SYS_write, Llama2c.SYS_open, Llama2c.SYS_close,
        Llama2c.SYS_lseek, Llama2c.SYS_mmap, Llama2c.SYS_mprotect, Llama2c.SYS_munmap,
        Llama2c.SYS_brk, Llama2c.SYS_ioctl] using registers).1

/-- Engine reads use the input pipe or a read-only model or tokenizer description. -/
theorem engineReadTarget {c : Call} {f : OpenFile}
    (registers : Llama2c.argsOk c.nr c.args = true) (read : c.nr = 0 ∨ c.nr = 19)
    (held : ChildEngineFile (c.args.arg1.setWidth 32).toNat f) :
    (c.args.arg1.setWidth 32 = 0 ∧ ∃ p, f.target = .pipe p) ∨
      ((f.target = .file 7 ∨ f.target = .file 5) ∧ f.status.toNat % 4 = 0) := by
  rcases held.read with ⟨zero, pipe⟩ | one | two | file
  · exact .inl ⟨BitVec.eq_of_toNat_eq zero, pipe⟩
  · rcases readFds registers read with value | value | value <;> simp [value] at one
  · rcases readFds registers read with value | value | value <;> simp [value] at two
  · exact .inr file

/-- The write descriptors in the engine register rules are both pipe ends. -/
theorem engineWriteTarget {c : Call} {f : OpenFile}
    (registers : Llama2c.argsOk c.nr c.args = true) (write : c.nr = 1 ∨ c.nr = 20)
    (held : ChildEngineFile (c.args.arg1.setWidth 32).toNat f) : ∃ p, f.target = .pipe p := by
  rcases held with stdio | ⟨high, _⟩
  · exact stdio.pipe
  · rcases writeFds registers write with value | value <;> simp [value] at high

end ProvableZdr.Gate.Proof.CallPolicy
