import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Callback
import ProvableZdr.Llama2c.Musl.Stdio.FwriteDirect

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords WriteRequest

theorem Post.keeps {c fd id tid before raw kernel resumed v o}
    (h : Post c fd id tid before raw kernel resumed v o) (scratch : Scratch c) :
    Memory.space o.store = Memory.space c.mem ∧
    ∀ (p : Ptr) (n : Nat), p.toNat+n/8 ≤ Memory.userLimit →
      (∀ r ∈ footprint c, Apart c.mem p (n/8) r.1 r.2) → memLoad o.store p n = memLoad c.mem p n := by
  obtain ⟨prior, times, entered⟩ := h.entered
  have beforeMem := entered.memory (entered.current.symm.trans h.current)
  have afterMem := h.phase.memory (h.effect.memory.1.trans h.current)
  have hs := afterMem.1.trans (h.effect.memory.2.2.2.2.2.2.trans (beforeMem.1.trans times.memory.1))
  have hb := afterMem.2.trans (h.effect.memory.2.2.2.2.1.trans (beforeMem.2.trans times.memory.2.1))
  have view : Memory.space resumed = Memory.space c.mem := (congrArg (·.getD {}) hs).trans (frame c).space
  refine ⟨h.returned.frame.space.trans view, ?_⟩
  intro p n low apart
  have range := scratch.replyRanges h.loop.sp (congrArg Prod.fst h.loop.controls) hs hb
  have last := h.returned.frame.load (a:=p) (n:=n) low (fun r mem => by
    apply Apart.of_space' view
    apply apart r
    rcases List.mem_append.mp mem with rmem | filemem
    · exact List.mem_append_left _ (List.mem_append_right _ (range r rmem))
    · exact List.mem_append_right _ filemem)
  exact last.trans ((Musl.memLoad_of_memory hs hb p n).trans ((frame c).load low
    (fun r hr => apart r (List.mem_append_left _ (List.mem_append_left _ hr)))))

/-- The two actual calls and the seven saved words needed by fwrite after
    __fwritex tail-calls __stdio_write. These obligations precede the syscall. -/
structure FwriteFrame (c core writer : Call) : Prop where
  outer : Fwrite.Child c core
  inner : Fwritex.TailChild core writer (Fwritex.setup core)
  entry : Fwrite.Entry c
  ret : c.Returnable
  restore : Fwritex.ExitFrame core (Fwritex.setup core)
  setup : ∀ i : Fgets.Slot, i.val ≤ 6 → ∀ r ∈ Fwritex.setupWrites core,
    Apart core.mem (slot c i) 8 r.1 r.2
  writerAway : ∀ i : Fgets.Slot, i.val ≤ 6 → ∀ r ∈ footprint writer,
    Apart writer.mem (slot c i) 8 r.1 r.2

private theorem underReturn {n t o} (path : ExecWithin image n t o) (empty : t.stack=[])
    (frames : List (Frame KernelData)) {u} (pop : Thread.ret image frames o = .next u) :
    StepsLe image (n+1) (t.withStack frames) u := by
  obtain ⟨k,z,le,front,last⟩ := path.under empty frames
  exact ⟨k+1,by omega,front.trans (.succ (last.trans pop) (.zero _))⟩

/-- From block 12 of the actual callback through both RET instructions.
    The same pipe effect describes the output seen by the diagnostic caller. -/
theorem fwriteReturn {c core writer fd id tid before raw kernel resumed v o}
    (frame : FwriteFrame c core writer) (scratch : Scratch writer)
    (post : Post writer fd id tid before raw kernel resumed v o)
    (path : ExecWithin image 39 (block 12 Fn.__stdio_write.b12 v resumed []) o) :
    ∃ result, c.Returns result ∧ result.store = o.store ∧
      word result.values 0 = Fwrite.resultItems c (word o.values 0) ∧
      ∀ stack u, Thread.ret image stack result = .next u →
        StepsLe image 57 (block 12 Fn.__stdio_write.b12 v resumed (Fwrite.frames stack)) u := by
  have saved := (frame.outer.exitFrame frame.entry frame.ret).kept (Fwritex.setupFrame core) frame.setup
  obtain ⟨view,load⟩ := post.keeps scratch
  have space := view.trans (congrArg Memory.space frame.inner.memory)
  have exit_ : Fgets.ExitFrame c o.store := by
    refine ⟨fun i hi => ⟨(saved.read i hi).1, Accessible.of_space' space (saved.read i hi).2⟩, ?_, saved.low⟩
    intro i hi
    have eqn := load (slot c i) 64 (saved.read i hi).1 (frame.writerAway i hi)
    rw [frame.inner.memory] at eqn
    exact eqn.trans (saved.saved i hi)
  have abi := frame.inner.returned frame.restore post.returned.abi
  have amount : (word o.values 0).toNat ≤ (Fwrite.total c).toNat := by
    rw [post.returned.result]
    split
    · exact Nat.zero_le _
    · rw [show count writer = Fwritex.count core from frame.inner.count,Fwritex.count,frame.outer.count]
      exact Nat.le_refl _
  obtain ⟨result,final,ret,value,memory⟩ := Fwrite.finish (frame.outer.resume abi) exit_ amount
  refine ⟨result,ret,memory,value,?_⟩
  intro stack u pop
  have first := underReturn path rfl (Fwrite.frames stack) (Fwrite.returnStep frame.outer frame.entry abi stack)
  exact first.trans (underReturn final rfl stack pop)

/-- Callers supply the instructions from their own return address to their
    chosen exit status. Both failed and successful writes reach that edge. -/
theorem fwriteThenExit {c core writer fd id tid before raw kernel resumed v o}
    (frame : FwriteFrame c core writer) (scratch : Scratch writer)
    (post : Post writer fd id tid before raw kernel resumed v o)
    (path : ExecWithin image 39 (block 12 Fn.__stdio_write.b12 v resumed []) o)
    (stack : List (Frame KernelData)) (status : BitVec 64) (n : Nat)
    (edge : ∀ result, c.Returns result → result.store = o.store →
      ∃ u args m frames entry, Thread.ret image stack result = .next u ∧
        word args 7 = status ∧ Thread.enterFn image "exit" args m frames = some entry ∧ StepsLe image n u entry) :
    ∃ args m frames entry, word args 7 = status ∧ Thread.enterFn image "exit" args m frames = some entry ∧
      StepsLe image (57+n) (block 12 Fn.__stdio_write.b12 v resumed (Fwrite.frames stack)) entry := by
  obtain ⟨result,ret,memory,_,next⟩ := fwriteReturn frame scratch post path
  obtain ⟨u,args,m,frames,entry,pop,code,entered,exited⟩ := edge result ret memory
  exact ⟨args,m,frames,entry,code,entered,(next stack u pop).trans exited⟩

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
