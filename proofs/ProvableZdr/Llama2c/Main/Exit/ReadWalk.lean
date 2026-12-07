import ProvableZdr.Llama2c.Main.Exit.CloseSites
import ProvableZdr.Llama2c.Main.Exit.InputResume
import ProvableZdr.Llama2c.Main.Exit.Stderr

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Trace
open Musl.Stdio
open LinuxUserProofs.Musl.ExitProof (exitAt)

set_option maxRecDepth 36000
set_option maxHeartbeats 4000000

private noncomputable abbrev lastCaller : List (Frame KernelData) := [.call "exit" 10 (some ⟨64,ProvableZdr.Llama2c.Exit.History.pc 19⟩)]
private noncomputable abbrev inputCaller : List (Frame KernelData) := Musl.Stdio.Exit.frame 6 0x411b3e :: lastCaller

private def inputPC (f : Sym) (b : Nat) := Point.atBlock f b [some ("__stdio_exit",6),some ("exit",10)]
private def stdioPC (b : Nat) := Point.atBlock "__stdio_exit" b [some ("exit",10)]

private theorem emptyCheck : unchecked (accepts CloseSites.sites) (stdioPC 6) 17 false (inputPC "close_file" 0) = false := by decide +kernel
private theorem unreadCheck : unchecked (accepts CloseSites.sites) (inputPC "__lseek" 1) 25 false (inputPC "close_file" 0) = false := by decide +kernel
private theorem backCheck : unchecked (accepts CloseSites.sites) (stdioPC 6) 17 false (inputPC "__lseek" 2) = false := by decide +kernel
private theorem lastCheck : unchecked (accepts CloseSites.sites) (.atBlock "exit" 10 []) 20 false (stdioPC 7) = false := by decide +kernel

private theorem inputEntry {c : Call} {t} (en : Thread.enterFn image "close_file" c.args c.mem inputCaller = some t) :
    Origin t ∧ point t = inputPC "close_file" 0 := by
  obtain ⟨F,found,start,pt⟩ := originOfFunction en
  cases Option.some.inj (Musl.Stdio.ExitFile.lookup.symm.trans found)
  exact ⟨start,pt⟩

/-- The physical close_file return for stdin with no unread buffer. -/
theorem consumeSpan {inner : Call} {t v m}
    (en : Thread.enterFn image "close_file" inner.args inner.mem inputCaller = some t)
    (steps : StepsLe image 17 t (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 v m lastCaller)) :
    Span 17 t (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 v m lastCaller) := by
  obtain ⟨start,pt⟩ := inputEntry en
  exact spanOfChecked (certifiedSites CloseSites.sites) steps start (by rw [pt]; exact emptyCheck)

/-- The unread stdin arm reaches the exact linked lseek syscall instruction. -/
theorem unreadSpan {inner : Call} {t v m}
    (en : Thread.enterFn image "close_file" inner.args inner.mem inputCaller = some t)
    (steps : StepsLe image 25 t (Seek.callee 1 Fn.__lseek.b1 v m inputCaller)) :
    Span 25 t (Seek.callee 1 Fn.__lseek.b1 v m inputCaller) := by
  obtain ⟨start,pt⟩ := inputEntry en
  exact spanOfChecked (certifiedSites CloseSites.sites) steps start (by rw [pt]; exact unreadCheck)

/-- After ESPIPE, the errno store and returns reach the actual stdout visit. -/
theorem seekResumeSpan {v m w k}
    (steps : StepsLe image 17 (Seek.callee 2 Fn.__lseek.b2 v m inputCaller)
      (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 w k lastCaller)) :
    Span 17 (Seek.callee 2 Fn.__lseek.b2 v m inputCaller) (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 w k lastCaller) := by
  have en := Thread.enter_of_blocks Seek.lookup___lseek (b:=2) (body:=Fn.__lseek.b2 place___lseek) rfl v m inputCaller
  exact spanOfChecked (certifiedSites CloseSites.sites) steps (originOfEnter en).1 backCheck

/-- The stderr visit and its checked return to musl exit block 10. -/
theorem stderrSpan {v m w k}
    (steps : StepsLe image 20 (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 v m lastCaller) (exitAt 10 (Fn.exit.b10 place_exit) w k [])) :
    Span 20 (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 v m lastCaller) (exitAt 10 (Fn.exit.b10 place_exit) w k []) := by
  have en := Thread.enter_of_blocks Musl.Stdio.Exit.lookup (b:=7) (body:=Fn.__stdio_exit.b7 place___stdio_exit) rfl v m lastCaller
  exact spanOfChecked (certifiedSites CloseSites.sites) steps (originOfEnter en).1 lastCheck

end ProvableZdr.Llama2c.Main.Exit
