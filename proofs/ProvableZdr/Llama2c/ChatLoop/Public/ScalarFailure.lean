import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillFailure
import ProvableZdr.Llama2c.Musl.Stdio.UflowReturn
import LinuxUserProofs.VM.CallCompose

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec.Llama2c Composition Pipe Musl.Stdio
set_option maxRecDepth 8192

/-- Resume the pipe reader on an EOF or errno syscall answer. Pass the exact
    FILE flag and errno writes, register return and unread suffix to the
    continuation at its physical return to __uflow. -/
theorem scalarFailureSegment {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    {l s e as t q copied value prior tid} {r : PipeRequest l s e} {c v}
    (copy : ReadCopy r as t q copied value) (buffers : r.buffers = [⟨0x4177e8,1024⟩])
    (times : TimersExpired (ReadRequest.prepared c ReadLine.buffer) prior)
    (phase : PhaseChanged prior s.external tid) (current : s.external.current = some tid)
    (queue : pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat)
    (pre : ReadRequest.Input c ReadLine.buffer 0) (layout : ReadFile.Layout c ReadLine.buffer)
    (scratch : ReadFile.Scratch c ReadLine.buffer) (ret : c.Returnable) (saved : ReadReply.Saved c v)
    (result : (word v 0).toInt = value) (raw : value = 0 ∨ -4095 ≤ value ∧ value < 0)
    (file : word c.args 7 = Musl.Stdio.stdin) (empty : field c.mem Musl.Stdio.stdin 8 64 = field c.mem Musl.Stdio.stdin 16 64)
    (away : ∀ off ∈ [8,16], ∀ w ∈ ReadReply.activeRanges true v t.external ++ [(word c.args 7,4)],
      Apart t.external (Musl.Stdio.stdin + BitVec.ofNat 64 off) 8 w.1 w.2)
    (guard : c.ret = Uflow.readPC) (stack : List (Frame KernelData))
    {acc : List α} {b : Nat}
    (next : ∀ o, c.Returns o → ReadFile.Zero c true v t.external o →
      PipeInputWindow l {t with external := o.store} (pipeBytes s l.ports.source) →
      CallsSegment L tid obs Q b acc (Uflow.block 3 Img.Fn.__uflow.b3 o.values o.store stack)) :
    CallsSegment L tid obs Q (33+b) acc ((ReadReply.fromKernel true v t.external).withStack (Uflow.frames stack)) := by
  obtain ⟨o,run,abi,out⟩ := Prompt.scalarNonpositiveReturn copy buffers times phase current pre layout scratch ret saved result raw
  have window := Prompt.windowAfterScalarFailure copy buffers times phase current queue (by omega)
    pre layout file empty out away
  obtain ⟨k,w,bound,steps,last⟩ := run.under rfl (Uflow.frames stack)
  have popped := Uflow.hardwareReturn o stack (guard ▸ abi.1)
  apply (CallsInvariant.steps (fun h => ?_) (steps.trans (.succ (last.trans popped) (.zero _)))
    (next o abi out window)).mono (by omega)
  apply h "__stdio_read" (Img.Fn.__stdio_read.ir Img.place___stdio_read) 10 _ _ rfl
  exact Image.ofList_func (code := Img.code) Img.namesNodup (e := ⟨Img.Fn.__stdio_read.fn, Img.place___stdio_read⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "__stdio_read")) rfl

end ProvableZdr.Llama2c.ChatLoop.Public
