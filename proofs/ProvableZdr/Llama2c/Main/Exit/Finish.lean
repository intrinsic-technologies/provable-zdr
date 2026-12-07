import ProvableZdr.Llama2c.Pipe.Device
import ProvableZdr.Llama2c.Main.Exit.ProbeMemory
import ProvableZdr.Llama2c.Main.Exit.WriterCredit

namespace ProvableZdr.Llama2c.Main.Exit
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Spec Spec.Llama2c Composition Composition.CallLegs Musl.Stdio Exit.History Llama2c.Calls WriteRequest WriterCorridors
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

/-- Both installed stdout callbacks, including the optional winsize probe.
    Rebase each native activation on the store actually reached in the game. -/
theorem finishWriter {l : Launch} {base c parent} (device : PipeDevice l) (here : Here Concrete.carry l .exit base)
    (site : HookAdmission base c) (start : StaticStart c parent) :
    AtWriter l (pipeBytes base l.ports.sink).length c parent 133 := by
  intro outer inner first v t w before pl om child packet x ag run ready kernel hs hb
  let actual : Call := ⟨inner.args,x.machine.external⟩
  have initial := (packet.closeSaved start).kept start packet.entry.sp packet.entry.fp (WriterKept.memory hs hb)
  have actualPC := enterOn packet.entered x.machine.external
  have out : file actual=stdout := packet.writer.file.trans packet.entry.fp
  have rep : FileRep actual.mem stdout .stdout := (packet.memory.memory hs hb).file (.inl rfl) start.stdout
  have fst : word actual.args 53=0x418078 := by
    have kept := packet.writer.saved.2.2.2.2.2.2
    exact (congrArg Prod.fst kept).trans ((congrArg Prod.fst packet.live.ctrl).trans
      ((congrArg Prod.fst child.saved.2.2.2.2.2.2).trans ((congrArg Prod.fst pl.ctrl).trans
        ((congrArg (Value.get 64) start.fs).trans (errnoAtCut here site).2.2.2.1))))
  have saved : CloseSaved c parent outer actual.mem := initial
  have sp : actual.rsp=c.rsp-48 := packet.stack
  have link : actual.ret=ExitFile.writePC := by change memLoad actual.mem actual.rsp 64 = _; rw [sp]; exact saved.link
  have null : bytes actual=0 := packet.writer.source
  have zero : count actual=0 := packet.writer.count
  have echo (off : Nat) (which : off=40 ∨ off=56) : field actual.mem stdout off 64=field parent.mem stdout off 64 := by
    exact (packet.memory.memory hs hb).fields stdout (.inl rfl) off 64 (by rcases which with rfl|rfl <;> decide) (by decide)
  have posAt : pos actual=field parent.mem stdout 40 64 := by unfold pos; rw [out]; exact echo 40 (.inl rfl)
  have baseAt : WriteRequest.base actual=field parent.mem stdout 56 64 := by unfold WriteRequest.base; rw [out]; exact echo 56 (.inr rfl)
  have dirty : pos actual ≠ WriteRequest.base actual := by
    intro eq
    apply packet.dirty
    unfold ExitFile.drained; rw [packet.entry.fp,packet.entry.mem.fields stdout (.inl rfl) 40 64 (by decide) (by decide),
      packet.entry.mem.fields stdout (.inl rfl) 56 64 (by decide) (by decide)]
    exact posAt.symm.trans (eq.trans baseAt)
  cases first with
  | false =>
    exact (regularEntry (reg:=actual) false device here site start om pl child packet.entry.sp packet.entry.fp packet.live saved
      sp link packet.writer.saved out rep fst null zero dirty posAt baseAt actualPC ag run rfl ready kernel).weaken (by omega)
  | true =>
    have fpActual : word actual.args 7 = stdout := out
    have access : FileAccess actual.mem (word actual.args 7) := by
      rw [fpActual]
      exact ⟨rep.readable,rep.writable,fun a b _ _ => saved.area.window.injective a b trivial trivial⟩
    have spill : Writable code actual.mem (actual.rsp-32) 8 := by rw [sp,BitVec.sub_sub]; exact saved.area.window.writeAt (k:=80) (by decide) (by decide)
    refine (probeSite (c:=actual) (suffix:=119) (fpActual.symm ▸ rep) access spill actualPC ?_ ag run ready kernel).weaken (by omega)
    intro z sub u regs agree running travel pipe space back native en leg
    obtain ⟨fr,file',p40,p56,ret⟩ := probeMemory saved.area sp out rep space back native
    have subSaved := saved.kept start packet.entry.sp packet.entry.fp fr
    have subSp : sub.rsp=c.rsp-80 := by rw [native.stack,sp,BitVec.sub_sub]; rfl
    have subFile := native.file.trans out
    have abi := packet.writer.saved.trans native.abi
    have subFs : word sub.args 53=0x418078 := (congrArg Prod.fst native.abi.2.2.2.2.2.2).trans fst
    refine leg.stream (suffix:=112) ?_ agree running travel pipe
    intro y ay ry vy ky sy by_
    have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr en)
    rw [store] at sy by_
    let reg : Call := ⟨sub.args,y.machine.external⟩
    have saved' : CloseSaved c parent outer reg.mem := subSaved.kept start packet.entry.sp packet.entry.fp (WriterKept.memory sy by_)
    have ret' : reg.ret=0x40f15a := (Musl.memLoad_of_memory sy by_ sub.rsp 64).trans ret
    have out' : file reg=stdout := subFile
    have fpos : pos reg=pos actual := by
      unfold pos; rw [out',out]; exact (Musl.memLoad_of_memory sy by_ _ _).trans p40
    have fbase : WriteRequest.base reg=WriteRequest.base actual := by
      unfold WriteRequest.base; rw [out',out]; exact (Musl.memLoad_of_memory sy by_ _ _).trans p56
    exact regularEntry (reg:=reg) true device here site start om pl child packet.entry.sp packet.entry.fp packet.live saved'
      subSp ret' abi out' (FileRep.memory file' sy by_) subFs (native.source.trans null) (native.count.trans zero)
      (fun eq => dirty (fpos.symm.trans (eq.trans fbase))) (fpos.trans posAt) (fbase.trans baseAt)
      (enterOn en y.machine.external) ay ry rfl vy ky

/-- The native status-zero exit row follows the loader's real FILEs, observes
    their pipe replies and terminates with the frozen bounded exit prefix. -/
theorem finish (l : Launch) (_words : ShutdownWords l) (device : PipeDevice l) : Finish Concrete.carry l :=
  finishFromStdout (suffix:=182) fun here site start => outputBranches start site.zero (finishWriter device here site start)

/-- Every exhausted prefix after the exit handoff has the required site observations. -/
theorem sites (l : Launch) : SiteInterval l .exit none := by
  apply SiteTrace.interval
  intro s here
  exact (pathFromStdout (suffix:=182) (fun h site start =>
    outputBranches start site.zero (finishWriter (Pipe.device l) h site start)) here).sites

end ProvableZdr.Llama2c.Main.Exit
