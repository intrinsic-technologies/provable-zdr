import ProvableZdr.Llama2c.ReadCheckpoint.StateConstructor.Writev

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Stdio Img Llama2c.Calls
open ProvableZdr.Llama2c.Basic

/-- Registers, FILE state and saved words on the actual write path. The kernel
    request uses the same writer whose return resumes the enclosing fwrite. -/
structure DirectWriterAt (p len : BitVec 64) (c core writer : Call) : Prop where
  entry : Fwrite.Entry c
  outer : Fwrite.Child c core
  inner : Fwritex.TailChild core writer (Fwritex.setup core)
  restore : Fwritex.ExitFrame core (Fwritex.setup core)
  input : WriteRequest.Input writer 2
  file : FileRep writer.mem (WriteRequest.file writer) .stderr
  vector : WriteRequest.entries writer = [⟨p.toNat,len.toNat⟩]
  lowRet : writer.ret.toNat < Memory.userLimit

/-- A nonempty contiguous diagnostic on unbuffered stderr reaches writev
    with one iovec for the original fwrite source and length. -/
theorem stderrDirectPrefix {c : Call} {p len : BitVec 64} (window : Window c.mem c.rsp 2208 8)
    (floor : 0x419000 ≤ c.rsp.toNat-2208) (rep : FileRep c.mem stderr .stderr)
    (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=p) (total : Fwrite.total c=len)
    (positive : 0<len.toNat)
    (stack : List (Frame KernelData)) :
    ∃ t core writer v regs, Thread.enterFn image "fwrite" c.args c.mem stack=some t ∧
      DirectWriterAt p len c core writer ∧
      StepsLe image 107 t (WriteRequest.block 11 Fn.__stdio_write.b11 v
        (WriteRequest.prepared writer) (Fwrite.frames stack)) ∧
      (WriteRequest.block 11 Fn.__stdio_write.b11 v (WriteRequest.prepared writer)
        (Fwrite.frames stack)).blockStep image =
        .kernel regs (WriteRequest.prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames stack)) ∧
      WriteRequest.Request writer 2 (WriteRequest.iovAddr writer) (WriteRequest.iovCount writer)
        (WriteRequest.buffered writer+WriteRequest.count writer) regs := by
  have w := window.shrink (below':=176) (above':=8) (by decide) (by decide)
  have low : stderr.toNat+fileBytes≤c.rsp.toNat-176 := by
    change 0x417020+232≤c.rsp.toNat-176
    omega
  have entry := ReadCheckpoint.StateConstructor.stderrEntry w (by decide) low rep fp
  obtain ⟨t,core,en,child,enterCore⟩ := Fwrite.enter c entry stack
  have h := ReadCheckpoint.StateConstructor.stderrCore w (by decide) low rep fp (total ▸ positive) child
  have ef := Fwritex.setupFrame core
  have file := WriteRequest.fileAccessOfSpace h.entry.file ef.space
  obtain ⟨u,v,start,front,reg,rax⟩ := Fwritex.setupEntry h.entry h.allowed (Fwrite.frames stack)
  obtain ⟨x,test,live,_⟩ := Fwritex.choose reg file (Fwrite.frames stack)
  rw [rax,ite_eq_left h.overflow] at test
  have restore := h.entry.exitSetup h.ret
  obtain ⟨writer,tail,jump⟩ := Fwritex.tail live restore file false h.target (Fwrite.frames stack)
  have win : Window writer.mem writer.rsp 112 (8+64) := by
    rw [tail.stack,child.sp,tail.memory]
    exact (w.lower (d:=64) (by decide)).of_space (ef.space.trans child.frame.space)
  have writerLow : stderr.toNat+fileBytes≤writer.rsp.toNat-112 := by
    have pos : (c.rsp-64).toNat=c.rsp.toNat-64 := w.at_ (k:=64) (by decide)
    rw [tail.stack,show core.rsp=c.rsp-64 from child.sp,pos,Nat.sub_sub]; exact low
  have input := h.writerInput tail win (by decide) writerLow
  have wrep : FileRep writer.mem (WriteRequest.file writer) .stderr := by
    rw [tail.memory,show WriteRequest.file writer=Fwritex.fp core from tail.file]; exact h.rep
  have ret : writer.ret=core.ret := by
    unfold Call.ret; rw [tail.memory,tail.stack]
    simpa [Fwritex.spills,StackWords.readSaved,StackWords.slot] using restore.saved 0 (by decide)
  have empty : WriteRequest.pos writer=WriteRequest.base writer := (ReadCheckpoint.stderrBounds wrep).1
  have vec : WriteRequest.entries writer=[⟨p.toNat,len.toNat⟩] := by
    simp only [WriteRequest.entries,ite_eq_left empty,WriteRequest.callerVec,
      show WriteRequest.bytes writer=p from tail.source.trans (child.source.trans src),
      show WriteRequest.count writer=len from tail.count.trans (child.count.trans total)]
  obtain ⟨b,y,regs,entered,through,sys,req⟩ := WriteRequest.request writer input (Fwrite.frames stack)
  rw [show Fwritex.writer false="__stdio_write" from rfl,entered] at jump
  have routed := ((enterCore u start).trans front).trans
    (StepsLe.blockAt Fwritex.lookup test (by decide : max 1 (Fn.__fwritex.counts 1).length≤4))
  have jumped := StepsLe.blockAt Fwritex.lookup jump (by decide : max 1 (Fn.__fwritex.counts 10).length≤10)
  exact ⟨t,core,writer,y,regs,en,⟨entry,child,tail,restore,input,wrep,vec,ret ▸ h.ret.2⟩,
    ((routed.trans jumped).trans through).mono (by decide),sys,req⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
