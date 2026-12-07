import ProvableZdr.Llama2c.ChatLoop.Output.WriterBoundary
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Fwrite
import ProvableZdr.Llama2c.Musl.Stdio.StdoutReturn

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Musl.Stdio Img
open StdoutWrite

/-- Pop the first writer back to __stdout_write on the actual chat stack,
    then restore the outer return address while forwarding RAX and the store. -/
theorem firstAfterWriter {initial c raw m inner kernel o}
    (stack : List (Frame KernelData)) (ret : c.Returnable) (sub : Child c raw m inner)
    (guard : inner.ret = 0x40f15a) (space : Memory.space inner.mem = Memory.space c.mem)
    (original : memLoad inner.mem c.rsp 64 = c.ret)
    (away : ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem c.rsp 8 r.1 r.2)
    (timers : VisitTimers initial inner.mem)
    (writer : WriterBoundary inner kernel o) :
    Thread.ret image (StdoutWrite.frames stack) o = .next (block 6 Fn.__stdout_write.b6 o.values o.store stack) ∧
    ∃ final, ExecWithin image 2 (block 6 Fn.__stdout_write.b6 o.values o.store []) final ∧
      c.Returns final ∧ word final.values 0 = word o.values 0 ∧ final.store = o.store ∧ VisitTimers kernel final.store := by
  have abi := writer.abi
  refine ⟨hardwareReturn o stack (guard ▸ abi.1),?_⟩
  have sp := abi.2.1
  change word o.values 4 = inner.rsp+8 at sp
  have rsp : Value.get 64 o.values[4]+24 = c.rsp := by change word o.values 4+24=_; rw [sp,sub.stack]; bv_omega
  have addr := (writer.saved c.rsp 64 ret.1.1 away).trans original
  have rd : Readable o.store c.rsp 8 := ⟨ret.1.1,Accessible.of_space' (writer.space.trans space) ret.1.2⟩
  have step : ∃ out, (block 6 Fn.__stdout_write.b6 o.values o.store []).blockStep image = .done out ∧
      c.Returns out ∧ word out.values 0 = word o.values 0 ∧ out.store = o.store := by
    rw [Thread.blockStep_enter StdoutWrite.lookup,Fn.__stdout_write.b6_eval,rsp,addr]
    simp only [rd,ret.2,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?done,?_⟩
    case done => rfl
    refine ⟨⟨rfl,?_,sub.abi.trans abi.2.2⟩,rfl,rfl⟩
    change Value.get 64 o.values[4]+32 = c.rsp+8; bv_omega
  obtain ⟨out,finished,returned,rax,store⟩ := step
  exact ⟨out,ExecWithin.doneAt StdoutWrite.lookup finished (by decide : (Fn.__stdout_write.counts 6).length ≤ 2),
    returned,rax,store,store ▸ writer.timers timers⟩

theorem firstWriterReturn {initial c raw m inner fd id tid s result kernel resumed v o}
    (stack : List (Frame KernelData)) (ret : c.Returnable) (sub : Child c raw m inner)
    (guard : inner.ret = 0x40f15a) (space : Memory.space inner.mem = Memory.space c.mem)
    (original : memLoad inner.mem c.rsp 64 = c.ret)
    (away : ∀ r ∈ WriteRequest.footprint inner, Apart inner.mem c.rsp 8 r.1 r.2)
    (scratch : WriteRequest.Scratch inner) (timers : VisitTimers initial inner.mem)
    (post : PipeWrite.Post inner fd id tid s result kernel resumed v o) :
    Thread.ret image (StdoutWrite.frames stack) o = .next (block 6 Fn.__stdout_write.b6 o.values o.store stack) ∧
    ∃ final, ExecWithin image 2 (block 6 Fn.__stdout_write.b6 o.values o.store []) final ∧
      c.Returns final ∧ word final.values 0 = word o.values 0 ∧ final.store = o.store ∧ VisitTimers kernel final.store :=
  firstAfterWriter stack ret sub guard space original away timers (WriterBoundary.ofPost post scratch)

end ProvableZdr.Llama2c.ChatLoop.Output
