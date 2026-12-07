import ProvableZdr.Llama2c.Main.Exit.InputPrefix
import ProvableZdr.Llama2c.Main.Exit.SeekMemory
import ProvableZdr.Llama2c.Main.Exit.SeekSite
import ProvableZdr.Llama2c.Main.Exit.StreamSpan

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio Exit.History Llama2c.Calls
open LinuxUserProofs.Musl.ExitProof (exitAt)
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

def AtStdout (l : Launch) (used : Nat) (c : ExitCall) (parent : Call) (suffix : Nat) : Prop :=
  ∀ {x : State image} {w}, Agrees instrs.lifting x →
    Running x l.tid (Musl.Stdio.Exit.block 6 Fn.__stdio_exit.b6 w x.machine.external (stdioFrames [])) →
    TravelReady l x.machine → StreamKernel l used x.machine →
    Musl.Stdio.Exit.Live parent w → OutputMemory parent x.machine.external → StreamArea c.rsp x.machine.external →
    ExitPath l x.machine (suffix+armedCount x.machine.external)

/-- The reply is tied to the physical return registers. Its errno helper only
    touches the two deeper slots and TLS before the actual RET to block six. -/
theorem seekToStdout {l : Launch} {used c parent v inner} (start : StaticStart c parent)
    (live : Musl.Stdio.Exit.Live parent v)
    (child : Musl.Stdio.Exit.Child parent .input v (Musl.Stdio.Exit.locked parent) Musl.Stdio.stdin inner)
    (entry : Cleanup.StdinClose.Entry inner) {args v'} (packet : SeekRequest inner v' args)
    (inputMem : OutputMemory parent (ExitFile.pushed inner)) (area : StreamArea c.rsp (ExitFile.pushed inner))
    (fs : word c.args 53 = 0x418078) {suffix} (next : AtStdout l used c parent suffix)
    {x : State image} (ag : Agrees instrs.lifting x)
    (running : Running x l.tid (Seek.callee 1 Fn.__lseek.b1 v' x.machine.external stdinFrames))
    (ready : TravelReady l x.machine) (kernel : StreamKernel l used x.machine)
    (space : x.machine.external.currentSpace? = (ExitFile.pushed inner).currentSpace?)
    (backing : x.machine.external.backing = (ExitFile.pushed inner).backing) :
    ExitPath l x.machine ((2+(17+suffix))+armedCount x.machine.external) := by
  refine seekSite (suffix:=17+suffix) packet ?_ _ ag running ready kernel space backing (Nat.le_refl _)
  intro y z regs scope pending hs hb capture returned_ call vr kr
  have same := call.store.memory pending.current
  have hs' := same.1.trans hs
  have hb' := same.2.trans hb
  have memory := inputMem.memory hs' hb'
  have mapped := area.memory hs' hb'
  have kept := capture.trans (KernelStep.returned_keeps returned_)
  have rsp : word scope 4 = c.rsp-32 := by
    rw [show word scope 4 = word args 4 from congrArg (Value.get 64) kept.2.1,packet.sp,child.sp]
    unfold Musl.Stdio.Exit.childSlot StackWords.slot; dsimp; rw [start.sp,BitVec.sub_sub]; rfl
  have callee := child.saved.trans packet.saved
  have fst : word scope 53 = 0x418078 :=
    (congrArg Prod.fst kept.2.2.2.2.2.2.2).trans ((congrArg Prod.fst callee.2.2.2.2.2.2).trans
      ((congrArg Prod.fst live.ctrl).trans ((congrArg (Value.get 64) start.fs).trans fs)))
  have normal := syscallRetOk (k:=32) mapped.window mapped.tls (by decide) (by decide) scope rsp fst
  have wr := (Musl.Stdio.Exit.lockFrame parent).writable (start.entry.room.write 2 (by decide))
  obtain ⟨o,path,reg,_,_,frame,_⟩ := unreadToStdout live child wr entry packet.sp packet.saved capture
    returned_ call pending.current hs hb normal
  obtain ⟨mem',area'⟩ := afterSeekError start memory mapped rsp fst frame
  exact (seekResumeSpan path).stream (fun agrees run travel state sv sb =>
    next agrees run travel state reg (mem'.memory sv sb) (area'.memory sv sb))
    call.agrees call.running vr kr

/-- Both Llama2c.stdin branches from the frozen exit cut. Timers may fire before the
    first lock, at the seek, or after ESPIPE's return. At stdout the FILE fields,
    saved stack words, TLS cells and the launch-relative output charge still agree. -/
theorem pathFromStdout {l : Launch} {suffix}
    (next : ∀ {s c parent}, Here Concrete.carry l .exit s → HookAdmission s c →
      StaticStart c parent → AtStdout l (pipeBytes s l.ports.sink).length c parent suffix)
    {s} (here : Here Concrete.carry l .exit s) :
    ExitPath l s (119+suffix+armedCount l.initial.external) := by
  obtain ⟨c,site,entry,ag,run,_⟩ := entryAtCut here
  obtain ⟨parent,v,inner,u,start,live,child,pre,enter,path⟩ := inputPrefix here site entry
  have apart := site.slots.scratchApart start.sp start.frame (site.geometry.writesApart site.slots site.apart)
  obtain ⟨mem,branches⟩ := stdinBranches start apart live child pre enter
  have area := stdinArea here site start child
  have cost : armedCount s.external ≤ armedCount l.initial.external := by
    obtain ⟨_,_,_,rfl,cut⟩ := here.2.1
    exact cut.kernel.armedBound
  have go : AtStdout l (pipeBytes s l.ports.sink).length c parent suffix := next here site start
  rcases branches with ⟨w,reg,leg⟩ | ⟨x,args,request,leg⟩
  · refine ((path.trans leg).stream (suffix:=suffix) ?_ ag run (travelAtCut here) (streamAtCut here)).weaken ?_
    · intro y agrees runs ready kernel sv sb
      exact go agrees runs ready kernel reg (mem.memory sv sb) (area.memory sv sb)
    · change 75+17+suffix+armedCount s.external ≤ _
      omega
  · have fs := (errnoAtCut here site).2.2.2.1
    refine ((path.trans leg).stream (suffix:=2+(17+suffix)) ?_ ag run (travelAtCut here) (streamAtCut here)).weaken ?_
    · intro y agrees runs ready kernel sv sb
      exact seekToStdout start live child pre request mem area fs go agrees runs ready kernel sv sb
    · change 75+25+(2+(17+suffix))+armedCount s.external ≤ _
      omega

theorem finishFromStdout {l : Launch} {suffix}
    (next : ∀ {s c parent}, Here Concrete.carry l .exit s → HookAdmission s c →
      StaticStart c parent → AtStdout l (pipeBytes s l.ports.sink).length c parent suffix) :
    Finish Concrete.carry l :=
  ⟨segmentOfToCut _ fun _ here => (pathFromStdout next here).game⟩

end ProvableZdr.Llama2c.Main.Exit
