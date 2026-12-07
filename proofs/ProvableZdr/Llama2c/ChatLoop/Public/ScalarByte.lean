import ProvableZdr.Llama2c.ChatLoop.Prompt.UflowScalar
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec.Llama2c Composition Pipe Musl.Stdio
set_option maxRecDepth 8192

/-- A reported pipe byte crosses both native reader returns. The continuation
    sees its zero-extended value and the lookahead remaining in the FILE. -/
theorem scalarByteSegment {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {l s e as t q copied value prior tid} {r : PipeRequest l s e}
    {c inner v m} (entered : Uflow.Reader inner m c) (guard : c.ret = Uflow.readPC) (copy : ReadCopy r as t q copied value) (reading : r.writing = false)
    (buffers : r.buffers = [⟨0x4177e8,1024⟩]) (inj : AllInjective t.external)
    (times : TimersExpired (ReadRequest.prepared c ReadLine.buffer) prior)
    (phase : PhaseChanged prior s.external tid) (current : s.external.current = some tid)
    (queue : pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat)
    (pre : ReadRequest.Input c ReadLine.buffer 0) (layout : ReadFile.Layout c ReadLine.buffer)
    (ret : c.Returnable) (saved : ReadReply.Saved c v)
    (count : word c.args 2 = 1) (file : word c.args 7 = Musl.Stdio.stdin)
    (length : word v 5 = word c.args 2) (dst : word v 12 = word c.args 6)
    (result : (word v 0).toInt = value) (positive : 0 < value)
    (read : Readable c.mem ReadLine.buffer 1024)
    (apart : ∀ i < value.toNat, 0 < i → ∀ w ∈ ReadLine.userWrites c,
      Apart c.mem (ReadLine.buffer + BitVec.ofNat 64 i) 1 w.1 w.2)
    (stack : List (Frame KernelData)) {acc : List α} {b : Nat}
    (frame : ∀ o, c.Returns o → ReadFile.Positive c true ReadLine.buffer v t.external o → word o.values 0 = 1 →
      Uflow.ReturnFrame inner o.values o.store ∧ Readable o.store (Uflow.slot inner 9) 1)
    (next : ∀ out byte, inner.Returns out → (pipeBytes s l.ports.source)[0]? = some byte →
      word out.values 0 = byte.toBitVec.setWidth 64 →
      PipeInputWindow l {t with external := out.store} ((pipeBytes s l.ports.source).drop 1) →
      ∃ z, Thread.ret Img.image stack out = .next z ∧ CallsSegment L tid obs Q b acc z) :
    CallsSegment L tid obs Q (55+b) acc ((ReadReply.fromKernel true v t.external).withStack (Uflow.frames stack)) := by
  obtain ⟨o,run,abi,post,one,⟨byte,first,load⟩,win⟩ := Prompt.scalarPositiveReturnWithPost copy reading buffers inj
    times phase current queue pre layout ret saved count file length dst result positive read apart
  obtain ⟨ready,local_⟩ := frame o abi post one
  obtain ⟨pop,out,done_,ok,val,store,window⟩ :=
    Prompt.uflowScalarReturn entered abi guard stack ready (fun _ => local_) win
  obtain ⟨z,ret_,tail_⟩ := next out byte ok first (by simpa [one,load] using val) window
  obtain ⟨k,w,bound,path,last⟩ := done_.under rfl stack
  have suffix := CallsInvariant.steps (L:=L) (fun h => h "__uflow" _ 3 _ Uflow.lookup___uflow rfl)
    (path.trans (.succ (last.trans ret_) (.zero _))) tail_
  obtain ⟨j,u,cap,steps,final_⟩ := run.under rfl (Uflow.frames stack)
  apply (CallsInvariant.steps (fun h => ?_) (steps.trans (.succ (final_.trans pop) (.zero _))) suffix).mono (by omega)
  apply h "__stdio_read" (Img.Fn.__stdio_read.ir Img.place___stdio_read) 10 _ _ rfl
  exact Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.__stdio_read.fn, Img.place___stdio_read⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl

end ProvableZdr.Llama2c.ChatLoop.Public
