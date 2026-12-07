import ProvableZdr.Llama2c.Musl.Stdio.FwriteDirect
import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields
import ProvableZdr.Llama2c.Musl.Stdio.WriteIovecs
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernelFrame
import ProvableZdr.Llama2c.ReadCheckpoint.DiagnosticFile

namespace ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor

open X86 X86.Machine X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls

private theorem stderrSlots {c : Call} {below above n} (w : Window c.mem c.rsp below above)
    (low : stderr.toNat+Musl.Stdio.fileBytes ≤ c.rsp.toNat-below) (depth : 8*n≤below) (top : 8≤above)
    (i : Fin (n+1)) : Apart c.mem (StackWords.slot c i) 8 stderr Musl.Stdio.fileBytes := by
  have out : Outside c.rsp below above stderr Musl.Stdio.fileBytes := ⟨by decide,.inl low⟩
  exact (w.outApart out (x:=(StackWords.slot c i,8)) ⟨8*i.val,by have := i.isLt; omega,by dsimp; omega,rfl⟩).symm

/-- The reached writev instruction, its register request and its one concrete iovec. -/
def StderrWritev (c : Call) (msg count : Ptr) (s : List (Frame KernelData)) : Prop :=
    ∃ t writer v regs, Thread.enterFn image "fwrite" c.args c.mem s=some t ∧
      StepsLe image 107 t (WriteRequest.block 11 Fn.__stdio_write.b11 v (WriteRequest.prepared writer) (Fwrite.frames s)) ∧
      (WriteRequest.block 11 Fn.__stdio_write.b11 v (WriteRequest.prepared writer) (Fwrite.frames s)).blockStep image=
        .kernel regs (WriteRequest.prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames s)) ∧
      WriteRequest.Request writer 2 (writer.rsp-72) 1 count regs ∧
      Musl.IovecsAt (WriteRequest.prepared writer) (writer.rsp-72) [⟨msg.toNat,count.toNat⟩] ∧
      ∀ target, DescriptorIs c.mem 2 target → DescriptorIs (WriteRequest.prepared writer) 2 target


theorem stderrEntry {c : Call} {above} (w : Window c.mem c.rsp 176 above) (top : 8≤above)
    (low : stderr.toNat+Musl.Stdio.fileBytes≤c.rsp.toNat-176)
    (rep : FileRep c.mem stderr .stderr) (fp : Fwrite.fp c=stderr) : Fwrite.Entry c := by
  have access := fileAccessOf rep w.injective
  exact ⟨fp ▸ access,fp ▸ rep.lock,w.room c rfl rfl (by decide) top,
    fun i => fp ▸ stderrSlots w low (by decide) top i⟩

structure StderrCore (core : Call) : Prop where
  entry : Fwritex.Entry core
  ret : core.Returnable
  allowed : Towrite.denied (memLoad core.mem (Fwritex.fp core) 32)=false
  overflow : (field (Fwritex.setup core) (Fwritex.fp core) 32 64-Fwritex.writePos core (Fwritex.setup core)).toNat < (Fwritex.count core).toNat
  target : field (Fwritex.setup core) (Fwritex.fp core) 72 64=link (Fwritex.writer false)
  file : Fwritex.fp core=stderr
  rep : FileRep (Fwritex.setup core) (Fwritex.fp core) .stderr

theorem stderrCore {c core : Call} {above} (w : Window c.mem c.rsp 176 above) (top : 8≤above)
    (low : stderr.toNat+Musl.Stdio.fileBytes≤c.rsp.toNat-176)
    (rep : FileRep c.mem stderr .stderr) (fp : Fwrite.fp c=stderr)
    (positive : 0<(Fwrite.total c).toNat) (child : Fwrite.Child c core) : StderrCore core := by
  have entry := stderrEntry w top low rep fp
  have access := fileAccessOf rep w.injective
  have coreFp : Fwritex.fp core=stderr := child.file.trans fp
  have atSp : core.rsp=c.rsp-64 := child.sp
  have cw : Window core.mem core.rsp 112 (above+64) := by
    rw [atSp]; exact (w.lower (d:=64) (by decide)).of_space child.frame.space
  have coreLow : stderr.toNat+Musl.Stdio.fileBytes≤core.rsp.toNat-112 := by
    have address : (c.rsp-64).toNat=c.rsp.toNat-64 := w.at_ (k:=64) (by decide)
    rw [atSp,address,Nat.sub_sub]; exact low
  have innerRep : FileRep core.mem (Fwritex.fp core) .stderr := by
    rw [coreFp]; apply diagnosticKeepFile rep access child.frame
    intro r member
    rcases List.mem_append.mp member with saved|ret
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp saved
      exact stderrSlots w low (by decide) top pair.1
    · obtain rfl := List.mem_singleton.mp ret
      exact stderrSlots w low (by decide) top (8 : Fgets.Slot)
  have ce : Fwritex.Entry core := ⟨fileAccessOf innerRep cw.injective,cw.room core rfl rfl (by decide) (by omega),
    fun i => coreFp ▸ stderrSlots cw coreLow (by decide) (by omega) i⟩
  have pushedRep : FileRep (Fwritex.pushed core) (Fwritex.fp core) .stderr := by
    apply diagnosticKeepFile innerRep ce.file (Fwritex.pushFrame core)
    intro r member
    obtain ⟨pair,_,rfl⟩ := List.mem_map.mp member
    exact ce.apart pair.1
  have readyRep : FileRep (Fwritex.setup core) (Fwritex.fp core) .stderr := by
    unfold Fwritex.setup
    split
    · have ok := Fwritex.outputAllowed pushedRep (.inr rfl)
      simp only [Fwritex.modeMem,ok,Bool.false_eq_true,↓reduceIte]
      have link := KeptBytes.store (Fwritex.pushed core) (Fwritex.childSlot core) Fwritex.modePC
      have g := ce.modeRoom
      have linked := diagnosticKeepFile pushedRep g.file link (fun _ h => List.mem_singleton.mp h ▸ g.link)
      exact (Towrite.enabledRep (WriteRequest.fileAccessOfSpace g.file link.space) linked).1
    · exact pushedRep
  have ef := Fwritex.setupFrame core
  have file := WriteRequest.fileAccessOfSpace ce.file ef.space
  have ret : core.Returnable :=
    ⟨by simpa [StackWords.slot] using ce.room.read 0,by rw [child.guard entry]; decide⟩
  have coreLen : Fwritex.count core=Fwrite.total c := child.count
  have overflow : (field (Fwritex.setup core) (Fwritex.fp core) 32 64-Fwritex.writePos core (Fwritex.setup core)).toNat <
      (Fwritex.count core).toNat := by rw [(stderrBounds readyRep).2,coreLen,BitVec.sub_self];exact positive
  have target : field (Fwritex.setup core) (Fwritex.fp core) 72 64=link (Fwritex.writer false) :=
    readyRep.callbacks.2.2.2.trans (by decide +kernel)
  exact ⟨ce,ret,Fwritex.outputAllowed innerRep (.inr rfl),overflow,target,coreFp,readyRep⟩

theorem StderrCore.writerInput {core writer : Call} {up}
    (h : StderrCore core) (tail : Fwritex.TailChild core writer (Fwritex.setup core))
    (rwnd : Window writer.mem writer.rsp 112 up) (top : 8≤up)
    (low : stderr.toNat+Musl.Stdio.fileBytes≤writer.rsp.toNat-112) : WriteRequest.Input writer 2 := by
  have writerFp : WriteRequest.file writer=Fwritex.fp core := tail.file
  have wrep : FileRep writer.mem (WriteRequest.file writer) .stderr := by rw [tail.memory,writerFp];exact h.rep
  apply WriteRequest.Input.of_file wrep (fileAccessOf wrep rwnd.injective) (rwnd.room writer rfl rfl (by decide) top) _ (.inr rfl)
  intro i;rw [writerFp,h.file];exact stderrSlots rwnd low (by decide) top i

/-- Follow a nonempty stderr fwrite to the single iovec passed to writev.
    The malloc_run_state diagnostic instantiates this length with fifteen. -/
theorem stderrWritev {c : Call} {msg count : Ptr} {above}
    (w : Window c.mem c.rsp 176 above) (top : 8≤above)
    (low : stderr.toNat+Musl.Stdio.fileBytes≤c.rsp.toNat-176)
    (rep : FileRep c.mem stderr .stderr) (fp : Fwrite.fp c=stderr)
    (src : Fwrite.src c=msg) (len : Fwrite.total c=count) (positive : 0<count.toNat) (s : List (Frame KernelData)) :
    StderrWritev c msg count s := by
  have entry := stderrEntry w top low rep fp
  obtain ⟨t,core,outer,child,enterCore⟩ := Fwrite.enter c entry s
  have h := stderrCore w top low rep fp (len ▸ positive) child
  have ef := Fwritex.setupFrame core
  have file := WriteRequest.fileAccessOfSpace h.entry.file ef.space
  obtain ⟨u,v,start,front,reg,rax⟩ := Fwritex.setupEntry h.entry h.allowed (Fwrite.frames s)
  obtain ⟨x,choose,live,_⟩ := Fwritex.choose reg file (Fwrite.frames s)
  rw [rax,ite_eq_left h.overflow] at choose
  obtain ⟨writer,tail,go⟩ := Fwritex.tail live (h.entry.exitSetup h.ret) file false h.target (Fwrite.frames s)
  have rwnd : Window writer.mem writer.rsp 112 (above+64) := by
    rw [tail.memory,tail.stack,child.sp]
    exact (w.lower (d:=64) (by decide)).of_space (ef.space.trans child.frame.space)
  have lower : stderr.toNat+Musl.Stdio.fileBytes≤writer.rsp.toNat-112 := by
    have addr : (c.rsp-64).toNat=c.rsp.toNat-64 := w.at_ (k:=64) (by decide)
    rw [tail.stack,show core.rsp=c.rsp-64 from child.sp,addr,Nat.sub_sub];exact low
  have admission := h.writerInput tail rwnd (by omega) lower
  have writerFp : WriteRequest.file writer=Fwritex.fp core := tail.file
  have wrep : FileRep writer.mem (WriteRequest.file writer) .stderr := by rw [tail.memory,writerFp];exact h.rep
  obtain ⟨b,y,regs,entered,through,sys,req⟩ := WriteRequest.request writer admission (Fwrite.frames s)
  rw [show Fwritex.writer false="__stdio_write" from rfl,entered] at go
  have routed := ((enterCore u start).trans front).trans
    (StepsLe.blockAt Fwritex.lookup choose (by decide : max 1 (Fn.__fwritex.counts 1).length≤4))
  have jumped := StepsLe.blockAt Fwritex.lookup go (by decide : max 1 (Fn.__fwritex.counts 10).length≤10)
  have cursors : WriteRequest.pos writer=WriteRequest.base writer := (stderrBounds wrep).1
  have bytes : WriteRequest.bytes writer=msg := tail.source.trans (child.source.trans src)
  have amount : WriteRequest.count writer=count := tail.count.trans (child.count.trans len)
  have vec := WriteRequest.asIovecs admission
  simp only [WriteRequest.entries,WriteRequest.iovAddr,WriteRequest.iovCount,WriteRequest.buffered,cursors,
    ite_eq_left,BitVec.sub_self,BitVec.zero_add,WriteRequest.callerVec,bytes,amount] at req vec
  have toWriter := ReadFile.KernelFrame.kept (child.frame.trans ef)
  have atWriter : ReadFile.KernelFrame c.mem writer.mem := tail.memory ▸ toWriter
  have atSyscall := atWriter.trans (ReadFile.KernelFrame.kept (WriteRequest.frame writer))
  exact ⟨t,writer,y,regs,outer,((routed.trans jumped).trans through).mono (by decide),sys,req,vec,atSyscall.desc 2⟩

end ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor
