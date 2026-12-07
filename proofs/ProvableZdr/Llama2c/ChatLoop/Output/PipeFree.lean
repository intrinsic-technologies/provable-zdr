import ProvableZdr.Llama2c.ChatLoop.Public.Remaining
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.ChatLoop.Output.FreeGame

namespace ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Musl.Stdio Mallocng Loop

/-- Heap syscalls preserve the sink queue, and the final keep list protects
    both static output FILEs. Thus freeing the tokens changes no output charge. -/
theorem spentAfterHeap (l : Launch) {c o J depth req} (post : HeapPost c o J depth req)
    (outFile : (stdout,Musl.Stdio.fileBytes) ∈ c.keep) (errFile : (stderr,Musl.Stdio.fileBytes) ∈ c.keep) :
    pipeSpent l o.store = pipeSpent l c.call.mem := by
  have pipe := KernelKept.field_eq (fun m => m.pipe? l.ports.sink) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) post.frame.kernel
  have same (p : Ptr) (kept : (p,Musl.Stdio.fileBytes) ∈ c.keep) : Musl.Stdio.pending o.store p = Musl.Stdio.pending c.call.mem p := by
    unfold Musl.Stdio.pending
    rw [FileHeap.fieldKept (off:=40) (bits:=64) post.keep kept (by decide),
        FileHeap.fieldKept (off:=56) (bits:=64) post.keep kept (by decide)]
  change (Spec.Llama2c.pipeBytes {l.initial with external:=o.store} _).length + Musl.Stdio.pending o.store stdout + Musl.Stdio.pending o.store stderr =
    (Spec.Llama2c.pipeBytes {l.initial with external:=c.call.mem} _).length + Musl.Stdio.pending c.call.mem stdout + Musl.Stdio.pending c.call.mem stderr
  rw [same stdout outFile,same stderr errFile]
  simp only [Spec.Llama2c.pipeBytes,pipe]

/-- From putchar's physical return, use the token pointer saved at rsp+8 for
    the native tail free. The continuation sees the heap, errno, remaining
    input and pipe charge of that same return. -/
theorem pipeFree {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l : Launch} {ctx : Loop.Context} {v m H phase epoch user tp rule} {keep : List Range}
    (A : HeapContracts Img.image rule) (cover : HeapRuleAt (some ctx.tid) rule)
    (st : List (Frame KernelData)) (mem : PipeMemoryAt l ctx m H phase epoch user)
    (stack : word v 4=Alloc.sp ctx.caller) (controls : savedControls v=savedControls ctx.caller.args)
    (buf : (0x4177e0,1032) ∈ keep) (files : ∀ p ∈ [stdin,stdout,stderr], (p,Musl.Stdio.fileBytes) ∈ keep)
    (heap : ∀ a, Tail ctx.caller a v m ctx.tokens → HeapPre ⟨a,ctx.env,H,tp,keep⟩ a.args a.mem freeScratch none)
    (next : ∀ a o rs u J, Tail ctx.caller a v m ctx.tokens → ReturnThread Img.image st o u → ctx.caller.Returns o →
      HeapTrace a.mem.current rule rs → HeapPost ⟨a,ctx.env,H,tp,keep⟩ o J freeScratch none →
      J.allocs = H.allocs.filter (·.1 != word a.args 7) → BytesKept a.mem o.store J.allocs →
      ErrnoOk ctx.env o.store tp → RemainingInput l o.store → pipeSpent l o.store=pipeSpent l m →
      Q (acc++callsObserved obs rs) u) :
    CallsSegment L ctx.tid obs Q (freeBudget rule+9) acc (Newline.finish v m st) := by
  have room : Musl.Fmt.Region m (Alloc.sp ctx.caller) 2384 :=
    (show Alloc.sp ctx.caller-8+BitVec.ofNat 64 8=Alloc.sp ctx.caller from BitVec.sub_add_cancel ..) ▸
      mem.room.sub 8 2384 (by decide) (by decide)
  apply freeGame A cover st stack controls room mem.saves mem.array mem.task (.inr ⟨_,mem.allocated⟩) heap
  intro a o rs u tail atRet abi result
  obtain ⟨trace,J,post,allocs,bytes⟩ := result
  have start : RemainingInput l a.mem := tail.mem ▸ mem.input.remainingInput
  have frame : Public.RemainingAtFree l ⟨a,ctx.env,H,tp,keep⟩ :=
    Public.RemainingAtFree.ofWindow start (tail.mem ▸ mem.stdio.staticIn) buf
  exact next a o rs u J tail atRet abi trace post allocs bytes post.errno
    (frame.afterFree post (files _ (by decide)))
    ((spentAfterHeap l post (files _ (by decide)) (files _ (by decide))).trans (congrArg (pipeSpent l) tail.mem))

end ProvableZdr.Llama2c.ChatLoop.Output.Epilogue
