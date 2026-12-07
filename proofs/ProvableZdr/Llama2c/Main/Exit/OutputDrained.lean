import ProvableZdr.Llama2c.Main.Exit.OutputEntry
import ProvableZdr.Llama2c.Main.Exit.Handoff
import ProvableZdr.Llama2c.Main.Exit.StreamSpan

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Composition Composition.CallLegs Musl.Stdio Exit.History Llama2c.Calls Trace

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

private theorem drainedCheck : unchecked (accepts CloseSites.sites)
    (.atBlock "__stdio_exit" 7 [some ("exit",10)]) 17 false
    (.atBlock "close_file" 0 [some ("__stdio_exit",7),some ("exit",10)]) = false := by decide +kernel

theorem OutputEntry.pushed {c parent inner} (packet : OutputEntry c parent inner) (start : StaticStart c parent) :
    OutputMemory parent (ExitFile.pushed inner) ∧ StreamArea c.rsp (ExitFile.pushed inner) := by
  have addr : inner.rsp-8 = c.rsp-40 := by rw [packet.sp,BitVec.sub_sub]; rfl
  have frame : KeptBytes inner.mem (ExitFile.pushed inner) [(c.rsp-40,8)] := by
    rw [← addr]; exact ExitFile.pushFrame inner
  have deep := deepWord (rsp:=c.rsp) (k:=40) (by decide) (by decide)
  exact ⟨packet.mem.slots start packet.area frame deep,packet.area.slots frame deep⟩

/-- With no pending stdout bytes, musl skips the write callback and the real
    return restores the parent's live registers at its stderr visit. -/
theorem outputDrained {c : ExitCall} {parent inner : Call} {w m t} (start : StaticStart c parent)
    (live : Musl.Stdio.Exit.Live parent w) (old : OutputMemory parent m)
    (child : Musl.Stdio.Exit.Child parent .output w m Musl.Stdio.stdout inner)
    (h : OutputEntry c parent inner) (drained : ExitFile.drained inner.mem (ExitFile.fp inner))
    (en : Thread.enterFn image "close_file" inner.args inner.mem outputFrames = some t) :
    ∃ v, Musl.Stdio.Exit.Live parent v ∧ Span 17 t (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 v (ExitFile.pushed inner) (stdioFrames [])) := by
  have rd : Readable inner.mem inner.rsp 8 := by simpa [StackWords.slot] using h.stack.read 0
  have apart : Apart inner.mem inner.rsp 8 (inner.rsp-8) 8 := by
    simpa [StackWords.slot] using h.stack.apart 0 1 (by decide)
  have room : ExitFile.EmptyRoom inner := ⟨h.room,⟨rd,by rw [h.returnPC]; decide⟩,
    h.stack.read 1,apart,drained,h.file.noPendingRead (.inl rfl)⟩
  obtain ⟨o,⟨ret,store⟩,_,n,u,enter,limit,path,last_⟩ :=
    ExitFile.emptyWithin.under (c:=inner) ⟨⟨rfl,rfl⟩,room⟩ outputFrames
  have wr := old.view.writable (start.entry.room.write 2 (by decide))
  obtain ⟨reg,_,back⟩ := child.resume live wr ret (stdioFrames [])
  obtain rfl := Option.some.inj (en.symm.trans enter)
  obtain ⟨F,found,origin,pt⟩ := originOfFunction enter
  cases Option.some.inj (ExitFile.lookup.symm.trans found)
  have steps : StepsLe image 17 _ (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 o.values o.store (stdioFrames [])) :=
    ⟨n+1,by omega,path.trans (.succ (last_.trans back) (.zero _))⟩
  exact ⟨o.values,reg,store ▸ spanOfChecked (certifiedSites CloseSites.sites) steps origin (by rw [pt]; exact drainedCheck)⟩

/-- The final static visit unconditionally drains stderr's zero-capacity
    FILE, restores the saved EBX status and passes the physical return to _Exit. -/
theorem finishStderr {l : Launch} {used c parent w} (start : StaticStart c parent) (zero : c.code=0)
    {x : State image} (ag : Agrees instrs.lifting x)
    (run : Running x l.tid (Musl.Stdio.Exit.block 7 Fn.__stdio_exit.b7 w x.machine.external (stdioFrames [])))
    (travel : TravelReady l x.machine) (kernel : StreamKernel l used x.machine) (live : Musl.Stdio.Exit.Live parent w)
    (view : Musl.Stdio.Exit.View parent [] x.machine.external) (file : FileRep x.machine.external Musl.Stdio.stderr .stderr)
    (area : StreamArea c.rsp x.machine.external) :
    ExitPath l x.machine (30+armedCount x.machine.external) := by
  have addr : parent.rsp-8=c.rsp-24 := by rw [start.sp,BitVec.sub_sub]; rfl
  have ext : Outside c.rsp 32712 56 Musl.Stdio.stderr Musl.Stdio.fileBytes :=
    ⟨by decide,.inl (Nat.le_trans (by decide : Musl.Stdio.stderr.toNat+Musl.Stdio.fileBytes ≤ 0x419000) area.floor)⟩
  have apart : Apart x.machine.external (parent.rsp-8) 8 Musl.Stdio.stderr Musl.Stdio.fileBytes := by
    rw [addr]; exact (area.window.outApart ext (x:=(c.rsp-24,8)) ⟨24,by decide,by dsimp; decide,rfl⟩).symm
  have window := area.window.of_space view.space.symm
  have wr : Writable code parent.mem parent.rsp 8 := start.sp ▸ window.writeAt (k:=16) (by decide) (by decide)
  have status := start.bx.trans (congrArg (BitVec.setWidth 64) zero)
  obtain ⟨o,steps,bx,slot⟩ := stderrToExit start.entry start.initial view live file
    ⟨file.readable,file.writable,fun i j _ _ => area.window.injective i j trivial trivial⟩ apart wr start.returnPC status []
  refine (stderrSpan steps).stream (suffix:=10) ?_ ag run travel kernel
  intro y agrees running ready _ space _
  exact finishAfterCleanup agrees running ready bx (Musl.Stdio.Exit.writableOfSpace (congrArg (·.getD {}) space) slot)

end ProvableZdr.Llama2c.Main.Exit
