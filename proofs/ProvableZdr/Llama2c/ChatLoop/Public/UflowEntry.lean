import ProvableZdr.Llama2c.Musl.Stdio.UflowCall

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio

/-- Execute the physical __uflow entry and __toread before dispatching on
    the reached EOF flag. Sticky EOF returns on the original fgets stack
    without invoking the reader. The live branch enters the installed reader. -/
theorem uflowEntrySegment {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {c : Call} {tid acc b} (stack : List (Frame KernelData)) (ret : c.Returnable)
    (room : Uflow.Room c stdin) (ptr : word c.args 7 = stdin) (file : FileRep c.mem stdin .stdin)
    (read : ∀ w m, Uflow.AfterToread c w m → word w 0 = 0 → ∀ inner u, Uflow.Reader c m inner →
      Thread.enterFn Img.image "__stdio_read" inner.args inner.mem (Uflow.frames stack) = some u →
      CallsSegment L tid obs Q b acc u)
    (eof : ∀ w m, Uflow.AfterToread c w m → ∀ o, c.Returns o → word o.values 0 = 0xffffffff →
      o.store = m → ∃ z, Thread.ret Img.image stack o = .next z ∧ CallsSegment L tid obs Q b acc z) :
    ∃ t, Thread.enterFn Img.image "__uflow" c.args c.mem stack = some t ∧
      CallsSegment L tid obs Q (31+(8+b)) acc t := by
  have rep : FileRep c.mem (word c.args 7) .stdin := ptr ▸ file
  have flag : memLoad c.mem (word c.args 7) 32 &&& ~~~48 = 9 := by simpa [field,FileKind.baseFlags] using rep.flags
  obtain ⟨t,w,m,entry,⟨j,hj,path⟩,after⟩ := Uflow.toTest c ret (ptr ▸ room)
    (rep.noPendingWrite (by decide) (by decide)) (Toread.permitsRead _ flag) stack
  refine ⟨t,entry,?_⟩
  apply (CallsInvariant.steps (b:=8+b) (fun loc => loc.enterFn entry) path ?_).mono (by omega)
  by_cases live : memLoad c.mem (word c.args 7) 32 &&& 16 = 0
  · have zero := after.result
    rw [Toread.eofBit,ite_eq_left live] at zero
    obtain ⟨inner,u,child,entered,⟨k,hk,steps⟩⟩ := Uflow.dispatch after (ptr ▸ room) zero
      (after.target room ptr file) stack
    exact (CallsInvariant.steps (fun h => h "__uflow" _ 1 _ Uflow.lookup___uflow rfl)
      steps (read w m after zero inner u child entered)).mono (by omega)
  · have rc := after.result
    rw [Toread.eofBit,ite_eq_right live] at rc
    obtain ⟨o,run,abi,value,store⟩ := Uflow.stickyReturn w m after.saved rc
      (after.frame.readable (room.read 8 (by decide))) (after.frame.readable ret.1)
      after.savedRbx after.returnWord ret.2
    obtain ⟨z,pop,rest⟩ := eof w m after o abi value store
    obtain ⟨k,u,bound,steps,last⟩ := run.under rfl stack
    exact (CallsInvariant.steps (fun h => h "__uflow" _ 1 _ Uflow.lookup___uflow rfl)
      (steps.trans (.succ (last.trans pop) (.zero _))) rest).mono (by omega)

end ProvableZdr.Llama2c.ChatLoop.Public
