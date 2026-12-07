import ProvableZdr.Llama2c.Main.Exit.StaticCells
import ProvableZdr.Llama2c.Main.Exit.ReadWalk

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Musl.Stdio

noncomputable abbrev stdinFrames : List (Frame KernelData) :=
  Musl.Stdio.Exit.frame 6 0x411b3e :: stdioFrames []

/-- The unread path retains the exact argument bank submitted at the syscall,
    together with the caller state needed to normalize ESPIPE and return. -/
structure SeekRequest (inner : Call) (x args : Regs) : Prop where
  syscall : (Seek.callee 1 Fn.__lseek.b1 x (ExitFile.pushed inner) stdinFrames).blockStep image =
    .kernel args (ExitFile.pushed inner) (.block "__lseek" 1 2 stdinFrames)
  number : callNumber args = SYS_lseek
  fd : (callArguments args).arg1 = 0
  delta : (callArguments args).arg2 = Cleanup.StdinClose.offset inner
  whence : (callArguments args).arg3 = SEEK_CUR
  allowed : argsOk (callNumber args).toNat (callArguments args) = true
  sp : word args 4 = inner.rsp
  saved : CalleeSavedKept inner.args args

/-- Dispatch the two possible Llama2c.stdin windows from the very same FILE entry.
    Both paths preserve the stdout/stderr fields and the stdio walker's references. -/
theorem stdinBranches {c : ExitCall} {parent v inner u} (start : StaticStart c parent)
    (apart : StackApart parent.mem [] (Musl.Stdio.Exit.scratch parent))
    (live : Musl.Stdio.Exit.Live parent v)
    (child : Musl.Stdio.Exit.Child parent .input v (Musl.Stdio.Exit.locked parent) Musl.Stdio.stdin inner)
    (ready : Cleanup.StdinClose.Entry inner)
    (at_ : Thread.enterFn image "close_file" inner.args inner.mem stdinFrames = some u) :
    OutputMemory parent (ExitFile.pushed inner) ∧
      ((∃ w, Musl.Stdio.Exit.Live parent w ∧ Span 17 u (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 w (ExitFile.pushed inner) (stdioFrames []))) ∨
       ∃ x args, SeekRequest inner x args ∧ Span 25 u (Seek.callee 1 Fn.__lseek.b1 x (ExitFile.pushed inner) stdinFrames)) := by
  refine ⟨stdinMemory start apart child,?_⟩
  by_cases empty : ExitFile.consumed inner.mem (ExitFile.fp inner)
  · have wr := (Musl.Stdio.Exit.lockFrame parent).writable (start.entry.room.write 2 (by decide))
    obtain ⟨t,o,enter,path,reg,_,store⟩ := consumedToStdout live child wr ready empty (stdioFrames [])
    obtain rfl := Option.some.inj (at_.symm.trans enter)
    exact .inl ⟨o.values,reg,store ▸ consumeSpan (inner:=inner) enter path⟩
  · obtain ⟨t,x,args,enter,path,sys,nr,fd,delta,mode,allowed,sp,regs⟩ := Cleanup.StdinClose.unreadRequest ready empty stdinFrames
    obtain rfl := Option.some.inj (at_.symm.trans enter)
    exact .inr ⟨x,args,⟨sys,nr,fd,delta,mode,allowed,sp,regs⟩,unreadSpan (inner:=inner) enter path⟩

end ProvableZdr.Llama2c.Main.Exit
