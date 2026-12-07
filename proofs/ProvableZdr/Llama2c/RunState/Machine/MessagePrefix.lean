import ProvableZdr.Llama2c.ReadCheckpoint.DiagnosticFile
import ProvableZdr.Llama2c.Musl.Stdio.FwriteWindow
import ProvableZdr.Llama2c.Musl.Stdio.FwritexDirect
import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields
import ProvableZdr.Llama2c.Musl.Stdio.WriteIovecs

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Img Llama2c.Calls

/-- Registers, FILE state and saved words on the actual write path. The kernel
    request uses the same writer whose return resumes the enclosing fwrite. -/
structure MessageWriterAt (c core writer : Call) : Prop where
  entry : Fwrite.Entry c
  outer : Fwrite.Child c core
  inner : Fwritex.TailChild core writer (Fwritex.setup core)
  restore : Fwritex.ExitFrame core (Fwritex.setup core)
  input : WriteRequest.Input writer 2
  file : FileRep writer.mem (WriteRequest.file writer) .stderr
  vector : WriteRequest.entries writer = [⟨0x413000,15⟩]
  lowRet : writer.ret.toNat < Memory.userLimit

/-- A direct fwrite with a nonempty literal and its exact kernel vector. -/
structure LiteralWriterAt (ptr size : Ptr) (c core writer : Call) : Prop where
  entry : Fwrite.Entry c
  outer : Fwrite.Child c core
  inner : Fwritex.TailChild core writer (Fwritex.setup core)
  restore : Fwritex.ExitFrame core (Fwritex.setup core)
  input : WriteRequest.Input writer 2
  file : FileRep writer.mem (WriteRequest.file writer) .stderr
  vector : WriteRequest.entries writer = [⟨ptr.toNat,size.toNat⟩]
  lowRet : writer.ret.toNat < Memory.userLimit

private theorem stderrSetup {c : Call} (entry : Fwritex.Entry c)
    (rep : FileRep c.mem (Fwritex.fp c) .stderr) :
    FileRep (Fwritex.setup c) (Fwritex.fp c) .stderr := by
  have pushed := ReadCheckpoint.diagnosticKeepFile rep entry.file (Fwritex.pushFrame c) (by
    intro r member
    obtain ⟨pair,_,rfl⟩ := List.mem_map.mp member
    exact entry.apart pair.1)
  unfold Fwritex.setup
  split
  · have ok := Fwritex.outputAllowed pushed (.inr rfl)
    simp only [Fwritex.modeMem,ok,Bool.false_eq_true,↓reduceIte]
    let link := KeptBytes.store (Fwritex.pushed c) (Fwritex.childSlot c) Fwritex.modePC
    have room := entry.modeRoom
    have atLink := ReadCheckpoint.diagnosticKeepFile pushed room.file link
      (fun _ h => List.mem_singleton.mp h ▸ room.link)
    exact (Towrite.enabledRep (WriteRequest.fileAccessOfSpace room.file link.space) atLink).1
  · exact pushed

/-- Native entry, setup, branch, tail call and preparation of the writev.
    The intermediate cursors retain their caller stack at each handoff. -/
def MessageSteps (t : Thread KernelData) (core writer : Call) (y : Regs) (stack : List (Frame KernelData)) : Prop :=
  let tail := Fwrite.frames stack
  ∃ u v x b, Thread.enterFn image "__fwritex" core.args core.mem tail=some u ∧
    StepsLe image 22 t u ∧ StepsLe image 38 u (Fwritex.block 1 Fn.__fwritex.b1 v (Fwritex.setup core) tail) ∧
    (Fwritex.block 1 Fn.__fwritex.b1 v (Fwritex.setup core) tail).blockStep image =
      .next (Fwritex.block 10 Fn.__fwritex.b10 x (Fwritex.setup core) tail) ∧
    (Fwritex.block 10 Fn.__fwritex.b10 x (Fwritex.setup core) tail).blockStep image = .next b ∧
    Thread.enterFn image "__stdio_write" writer.args writer.mem tail=some b ∧
    StepsLe image 30 b (WriteRequest.block 11 Fn.__stdio_write.b11 y (WriteRequest.prepared writer) tail)

theorem literalPrefixPieces {c : Call} {ptr size : Ptr} {above : Nat}
    (window : Window c.mem c.rsp 2208 above) (top : 8 ≤ above) (positive : 0 < size.toNat)
    (floor : 0x419000 ≤ c.rsp.toNat-2208) (rep : FileRep c.mem stderr .stderr)
    (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=ptr) (len : Fwrite.total c=size)
    (stack : List (Frame KernelData)) :
    ∃ t core writer v regs, Thread.enterFn image "fwrite" c.args c.mem stack=some t ∧
      LiteralWriterAt ptr size c core writer ∧
      MessageSteps t core writer v stack ∧
      (WriteRequest.block 11 Fn.__stdio_write.b11 v (WriteRequest.prepared writer)
        (Fwrite.frames stack)).blockStep image =
        .kernel regs (WriteRequest.prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames stack)) ∧
      WriteRequest.Request writer 2 (WriteRequest.iovAddr writer) (WriteRequest.iovCount writer)
        (WriteRequest.buffered writer+WriteRequest.count writer) regs := by
  have outside : Outside c.rsp 2208 above stderr fileBytes :=
    ⟨by decide,.inl (Nat.le_trans (by decide) floor)⟩
  have entry : Fwrite.Entry c := ⟨fp ▸ fileAccessOf rep window.injective,fp ▸ rep.lock,
    window.room c rfl rfl (by decide) (by omega),fun i => fp ▸
      (window.apartSlot c rfl (by decide) (by omega) outside i).symm⟩
  obtain ⟨t,core,en,child,enterCore⟩ := Fwrite.enter c entry stack
  have innerRep := (child.stream entry (fp ▸ rep)).1
  have cw : Window core.mem core.rsp 2144 (above+64) := child.sp ▸
    (window.lower (d:=64) (by decide)).of_space child.frame.space
  have pos : core.rsp.toNat=c.rsp.toNat-64 := child.sp ▸ window.at_ (by decide : 64≤2208)
  have coreOutside : Outside core.rsp 2144 (above+64) stderr fileBytes := by
    refine ⟨by decide,.inl ?_⟩
    change 0x417020+232≤core.rsp.toNat-2144
    omega
  have coreFp : Fwritex.fp core=stderr := child.file.trans fp
  have ce : Fwritex.Entry core := ⟨fileAccessOf innerRep cw.injective,
    cw.room core rfl rfl (by decide) (by omega),fun i => coreFp ▸
      (cw.apartSlot core rfl (by decide) (by omega) coreOutside i).symm⟩
  have cret : core.Returnable :=
    ⟨by simpa using cw.readAt (k:=0) (n:=8) (by decide) (by omega),child.guard entry ▸ by decide⟩
  have ready := stderrSetup ce innerRep
  have ef := Fwritex.setupFrame core
  have file := WriteRequest.fileAccessOfSpace ce.file ef.space
  obtain ⟨u,v,start,front,reg,rax⟩ :=
    Fwritex.setupEntry ce (Fwritex.outputAllowed innerRep (.inr rfl)) (Fwrite.frames stack)
  obtain ⟨x,test,live,_⟩ := Fwritex.choose reg file (Fwrite.frames stack)
  have amount : Fwritex.count core=size := child.count.trans len
  have overflow : (field (Fwritex.setup core) (Fwritex.fp core) 32 64-
      Fwritex.writePos core (Fwritex.setup core)).toNat < (Fwritex.count core).toNat := by
    rw [(ReadCheckpoint.stderrBounds ready).2,amount,BitVec.sub_self]; exact positive
  rw [rax,ite_eq_left overflow] at test
  have target : field (Fwritex.setup core) (Fwritex.fp core) 72 64=link (Fwritex.writer false) :=
    ready.callbacks.2.2.2.trans (by decide +kernel)
  have restore := ce.exitSetup cret
  obtain ⟨writer,tail,jump⟩ := Fwritex.tail live restore file false target (Fwrite.frames stack)
  have win : Window writer.mem writer.rsp 2144 (above+64) := tail.stack ▸ tail.memory ▸ cw.of_space ef.space
  have wrep : FileRep writer.mem (WriteRequest.file writer) .stderr := by
    rw [tail.memory,show WriteRequest.file writer=Fwritex.fp core from tail.file]; exact ready
  have input : WriteRequest.Input writer 2 := by
    apply WriteRequest.Input.of_file wrep (fileAccessOf wrep win.injective)
      (win.room writer rfl rfl (by decide) (by omega)) _ (.inr rfl)
    intro i
    rw [show WriteRequest.file writer=stderr from tail.file.trans (child.file.trans fp)]
    exact (win.apartSlot writer rfl (by decide) (by omega) (tail.stack ▸ coreOutside) i).symm
  have ret : writer.ret=core.ret := by
    unfold Call.ret; rw [tail.memory,tail.stack]
    simpa [Fwritex.spills,StackWords.readSaved,StackWords.slot] using restore.saved 0 (by decide)
  have empty : WriteRequest.pos writer=WriteRequest.base writer := (ReadCheckpoint.stderrBounds wrep).1
  have vec : WriteRequest.entries writer=[⟨ptr.toNat,size.toNat⟩] := by
    simp only [WriteRequest.entries,ite_eq_left empty,WriteRequest.callerVec,
      show WriteRequest.bytes writer=ptr from tail.source.trans (child.source.trans src),
      show WriteRequest.count writer=size from tail.count.trans amount]
  obtain ⟨b,y,regs,entered,through,sys,req⟩ := WriteRequest.request writer input (Fwrite.frames stack)
  rw [show Fwritex.writer false="__stdio_write" from rfl,entered] at jump
  exact ⟨t,core,writer,y,regs,en,⟨entry,child,tail,restore,input,wrep,vec,ret ▸ cret.2⟩,
    ⟨u,v,x,b,start,enterCore u start,front,test,jump,entered,through⟩,sys,req⟩

theorem messagePrefixPieces {c : Call} (window : Window c.mem c.rsp 2208 1144)
    (floor : 0x419000 ≤ c.rsp.toNat-2208) (rep : FileRep c.mem stderr .stderr)
    (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15)
    (stack : List (Frame KernelData)) :
    ∃ t core writer v regs, Thread.enterFn image "fwrite" c.args c.mem stack=some t ∧
      MessageWriterAt c core writer ∧
      MessageSteps t core writer v stack ∧
      (WriteRequest.block 11 Fn.__stdio_write.b11 v (WriteRequest.prepared writer)
        (Fwrite.frames stack)).blockStep image =
        .kernel regs (WriteRequest.prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames stack)) ∧
      WriteRequest.Request writer 2 (WriteRequest.iovAddr writer) (WriteRequest.iovCount writer)
        (WriteRequest.buffered writer+WriteRequest.count writer) regs := by
  obtain ⟨t,core,writer,v,regs,en,h,steps,sys,req⟩ :=
    literalPrefixPieces window (by decide) (by decide : 0 < (15 : Ptr).toNat) floor rep fp src len stack
  exact ⟨t,core,writer,v,regs,en,⟨h.entry,h.outer,h.inner,h.restore,h.input,h.file,h.vector,h.lowRet⟩,steps,sys,req⟩

/-- The fifteen-byte message passes through fwrite, __fwritex and the installed
    stderr callback to the writev instruction at 0x40f0d3. -/
theorem messagePrefix {c : Call} (window : Window c.mem c.rsp 2208 1144)
    (floor : 0x419000 ≤ c.rsp.toNat-2208) (rep : FileRep c.mem stderr .stderr)
    (fp : Fwrite.fp c=stderr) (src : Fwrite.src c=0x413000) (len : Fwrite.total c=15)
    (stack : List (Frame KernelData)) :
    ∃ t core writer v regs, Thread.enterFn image "fwrite" c.args c.mem stack=some t ∧
      MessageWriterAt c core writer ∧
      StepsLe image 107 t (WriteRequest.block 11 Fn.__stdio_write.b11 v
        (WriteRequest.prepared writer) (Fwrite.frames stack)) ∧
      (WriteRequest.block 11 Fn.__stdio_write.b11 v (WriteRequest.prepared writer)
        (Fwrite.frames stack)).blockStep image =
        .kernel regs (WriteRequest.prepared writer) (.block "__stdio_write" 11 12 (Fwrite.frames stack)) ∧
      WriteRequest.Request writer 2 (WriteRequest.iovAddr writer) (WriteRequest.iovCount writer)
        (WriteRequest.buffered writer+WriteRequest.count writer) regs := by
  obtain ⟨t,core,writer,y,regs,en,atWriter,⟨u,v,x,b,start,one,two,test,jump,entered,through⟩,sys,req⟩ :=
    messagePrefixPieces window floor rep fp src len stack
  have branch := StepsLe.blockAt Fwritex.lookup test (by decide : max 1 (Fn.__fwritex.counts 1).length≤4)
  have tail := StepsLe.blockAt Fwritex.lookup jump (by decide : max 1 (Fn.__fwritex.counts 10).length≤10)
  exact ⟨t,core,writer,y,regs,en,atWriter,((((one.trans two).trans branch).trans tail).trans through).mono (by decide : 22+38+4+10+30≤107),sys,req⟩

end ProvableZdr.Llama2c.RunState.Machine
