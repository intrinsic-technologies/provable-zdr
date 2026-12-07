import ProvableZdr.Llama2c.Main.Exit.FiniWalk
import ProvableZdr.Llama2c.Main.Exit.ListWalk
import ProvableZdr.Llama2c.Main.Exit.FromFini
import ProvableZdr.Llama2c.Main.Exit.ErrorRoom

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs Musl.Stdio Exit.History
open LinuxUserProofs.Musl.ExitProof (exitAt)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

/-- Data shared by all three static FILE visits, before any callback changes
    the FILE representation. The status comes from the original exit invocation. -/
structure StaticStart (c : ExitCall) (parent : Call) : Prop where
  entry : Musl.Stdio.Exit.Entry parent
  initial : Musl.Stdio.Exit.Initial parent []
  sp : parent.rsp = c.rsp-16
  returnPC : parent.ret = pc 19
  bx : word parent.args 3 = c.code.setWidth 64
  fs : parent.args[53] = c.args[53]
  df : parent.args[22] = c.args[22]
  frame : KeptBytes c.mem parent.mem (writes c)
  stdin : FileRep parent.mem Musl.Stdio.stdin .stdin
  stdout : FileRep parent.mem Musl.Stdio.stdout .stdout
  stderr : FileRep parent.mem Musl.Stdio.stderr .stderr

private theorem exitCall : CheckedBlock "exit" 9 (Fn.exit.b9 place_exit) := by
  have found : image.entry "exit" = some ⟨Fn.exit.fn,place_exit⟩ :=
    Image.ofList_entry (code:=code) namesNodup (e:=⟨Fn.exit.fn,place_exit⟩)
      (i:=entries.findIdx (fun e => e.fn.name=="exit")) rfl
  exact linkedBlock found (by local_instructions Fn.exit.b9) (by guarded_ops Fn.exit.b9) (by shutdown_decoder)

noncomputable abbrev stdioFrames (rs : List (Frame KernelData)) : List (Frame KernelData) :=
  .call "exit" 10 (some ⟨64,pc 19⟩)::rs

/-- Exit's stdio call, the list-lock fast path, and the dispatch to stdin.
    The packet supplies the actual parent and close_file call records. -/
theorem openStaticWalk {l : Launch} {s H w m} {c : ExitCall} (inv : Concrete.StdioInv l s H) (same : s.external=c.mem)
    (geo : Geometry [] c) (slots : Slots c) (apart : StackApart c.mem [] [(c.rsp-1024,1024)])
    (inj : AllInjective c.mem) (hook : HookRegisters c w m) (rs : List (Frame KernelData)) :
    ∃ parent v inner u, StaticStart c parent ∧ Musl.Stdio.Exit.Live parent v ∧
      Musl.Stdio.Exit.Child parent .input v (Musl.Stdio.Exit.locked parent) Musl.Stdio.stdin inner ∧
      Cleanup.StdinClose.Entry inner ∧ Thread.enterFn image "close_file" inner.args inner.mem
        (Musl.Stdio.Exit.frame 6 0x411b3e::stdioFrames rs) = some u ∧
      Span 22 (exitAt 9 (Fn.exit.b9 place_exit) w m rs) u := by
  obtain ⟨parent,t,en,call,entry,initial,sp,returnPC,regs,mem,input,output,err⟩ :=
    stdioEntry inv same geo slots apart hook rs
  obtain ⟨t',v,inner,u,en',live,child,activated,span⟩ := firstStaticSpan entry initial (stdioFrames rs)
  cases Option.some.inj (en.symm.trans en')
  have bits : parent.args[3] = ⟨64,c.code.setWidth 64⟩ := (regs.get 3 (by decide) (by decide)).trans hook.status
  refine ⟨parent,v,inner,u,⟨entry,initial,sp,returnPC,?_,(regs.get 53 (by decide) (by decide)).trans hook.fs,
    (regs.get 22 (by decide) (by decide)).trans hook.df,mem,input,output,err⟩,live,child,?_,activated,?_⟩
  · change parent.args[3].get 64 = _
    rw [bits]; rfl
  · exact stdinEntry entry child input (AllInjective.of_space mem.space inj)
      (slots.scratchApart sp mem (geo.writesApart slots apart))
  · exact (exitCall.span ProvableZdr.Llama2c.Exit.func_exit call (by decide)).trans span

/-- The complete native prefix from the normal exit cut through the destructor
    and list lock can be joined directly to a callback continuation. -/
theorem finishFromInput {l : Launch} {endAt : Thread KernelData → Prop} {native suffix : Nat}
    (stream : ∀ {s c parent v inner u}, Here Concrete.carry l .exit s → HookAdmission s c →
      StaticStart c parent → Musl.Stdio.Exit.Live parent v →
      Musl.Stdio.Exit.Child parent .input v (Musl.Stdio.Exit.locked parent) Musl.Stdio.stdin inner → Cleanup.StdinClose.Entry inner →
      Thread.enterFn image "close_file" inner.args inner.mem (Musl.Stdio.Exit.frame 6 0x411b3e::stdioFrames []) = some u →
        ∃ j ≤ native, ShutdownWalk endAt j u)
    (stable : ∀ v f st dl tm, endAt v → endAt (v.withStore (expiredKernel v.cursor.store f st dl tm)))
    (finish : ∀ {x v}, Agrees instrs.lifting x → Running x l.tid v → TravelReady l x.machine →
      endAt v → ExitPath l x.machine (suffix+armedCount x.machine.external)) :
    Finish Concrete.carry l := by
  apply finishFromFini (native:=41+22+native) _ stable finish
  intro s c here admission w m hook
  let done_ := fun u => ∃ z k, u = exitAt 9 (Fn.exit.b9 place_exit) z k [] ∧ HookRegisters c z k
  obtain ⟨n,hn,first⟩ := FiniRegion.walk (endAt:=done_) (k:=0) admission.geometry admission.slots hook []
    (fun z u held => .stop ⟨z,u,rfl,held⟩)
  obtain ⟨j,hj,path⟩ := first.extend (cap:=22+native) (nextAt:=endAt) (by
    rintro _ ⟨z,k,rfl,held⟩
    obtain ⟨ds,H,_,eq,cut⟩ := here.2.1
    have inv : Concrete.StdioInv l s H := eq ▸ cut.files
    have inj := (errnoAtCut here admission).1.injective
    obtain ⟨parent,v,inner,u,start,live,child,pre,enter,span⟩ := openStaticWalk inv admission.mem.symm
      admission.geometry admission.slots admission.apart inj held []
    obtain ⟨after_,limit,tail⟩ := stream here admission start live child pre enter
    obtain ⟨len,bound,walk⟩ := span.withTail tail
    exact ⟨_,by omega,walk⟩)
  exact ⟨j,by omega,path⟩

end ProvableZdr.Llama2c.Main.Exit
