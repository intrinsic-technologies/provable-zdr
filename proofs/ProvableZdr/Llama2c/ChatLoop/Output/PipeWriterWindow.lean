import ProvableZdr.Llama2c.Musl.Stdio.ExitPending
import ProvableZdr.Llama2c.ChatLoop.Output.WriterFields
import ProvableZdr.Llama2c.ChatLoop.Output.VisitTimers
import ProvableZdr.Llama2c.Musl.Stdio.BufferedFrame
import ProvableZdr.Llama2c.Pipe.Queue

namespace ProvableZdr.Llama2c.ChatLoop.Output

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Composition Spec.Llama2c

private theorem pipesAfterExpiry {k m : KernelData} (elapsed : TimersExpired k m) : m.pipes=k.pipes := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem pipesAfterPhase {k m : KernelData} {tid} (phase : PhaseChanged k m tid) : m.pipes=k.pipes := by
  obtain ⟨_,_,_,_,_,rfl⟩ := phase
  rfl

private theorem pipesAfterWrites {k m W} (frame : KeptBytes k m W) : m.pipes=k.pipes := by
  obtain ⟨b,eq⟩ := frame.eq
  rw [eq]

/-- A stdout write never consumes a source byte. Its only possible sink growth
    is the actual contents of the callback's two iovecs. -/
theorem writerQueues {l : Launch} {c fd s raw kernel resumed v o}
    (post : PipeWrite.Post c fd l.ports.sink l.tid s raw kernel resumed v o) :
    let start := {l.initial with external := c.mem}
    let finish := {l.initial with external := o.store}
    pipeBytes finish l.ports.source = pipeBytes start l.ports.source ∧
      (pipeBytes finish l.ports.sink = pipeBytes start l.ports.sink ∨
        pipeBytes finish l.ports.sink = pipeBytes start l.ports.sink ++ WriteRequest.outputBytes c) := by
  obtain ⟨prior,time,phase⟩ := post.entered
  have before := (pipesAfterPhase phase).trans ((pipesAfterExpiry time).trans (pipesAfterWrites (WriteRequest.frame c)))
  have after_ := (pipesAfterWrites post.returned.frame).trans (pipesAfterPhase post.phase)
  dsimp only
  unfold pipeBytes KernelData.pipe?
  rw [after_,←before]
  have publish (q : LinuxUser.Pipe) :
      (Pipe.afterWrite s.external l.ports.sink q).pipes = s.external.pipes.insert l.ports.sink q := rfl
  cases post.effect with
  | empty | importFault => exact ⟨rfl,.inl rfl⟩
  | full hit =>
    simp [publish,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,Ne.symm l.ok.distinct,
      show s.external.pipes[l.ports.sink]? = _ from hit,Pipe.putBytes_bytes]
  | noMemory hit =>
    simp [publish,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,Ne.symm l.ok.distinct,
      show s.external.pipes[l.ports.sink]? = _ from hit]
  | copyFault hit =>
    have unchanged (q : LinuxUser.Pipe) (n : Nat) : (Pipe.faultPipe q n).buffers = q.buffers := by
      unfold Pipe.faultPipe; split <;> rfl
    simp [publish,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,Ne.symm l.ok.distinct,
      show s.external.pipes[l.ports.sink]? = _ from hit,unchanged]

/-- Restore the unread FILE bytes as well as the bytes still in the source pipe
    on every accepted stdout return, including import and allocation errors. -/
theorem writerInputWindow {l : Launch} {c fd s raw kernel resumed v o remaining}
    (post : PipeWrite.Post c fd l.ports.sink l.tid s raw kernel resumed v o)
    (scratch : WriteRequest.Scratch c)
    (input : PipeInputWindow l {l.initial with external := c.mem} remaining)
    (cursors : ∀ off, off=8 ∨ off=16 → ∀ r ∈ WriteRequest.preciseWrites c,
      Apart c.mem (Musl.Stdio.stdin+BitVec.ofNat 64 off) 8 r.1 r.2)
    (buffer : ∀ i, (field c.mem Musl.Stdio.stdin 8 64).toNat+i < (field c.mem Musl.Stdio.stdin 16 64).toNat →
      ∀ r ∈ WriteRequest.preciseWrites c, Apart c.mem (field c.mem Musl.Stdio.stdin 8 64+BitVec.ofNat 64 i) 1 r.1 r.2) :
    PipeInputWindow l {l.initial with external := o.store} remaining := by
  obtain ⟨xs,bytes,queued⟩ := input
  have keep := writerPreciseFields post scratch
  have cell (off : Nat) (which : off=8 ∨ off=16) : field o.store Musl.Stdio.stdin off 64=field c.mem Musl.Stdio.stdin off 64 :=
    keep _ _ (by rcases which with rfl | rfl <;> decide) (cursors off which)
  have pos := cell 8 (.inl rfl)
  have extent : (field c.mem Musl.Stdio.stdin 16 64).toNat=(field c.mem Musl.Stdio.stdin 8 64).toNat+xs.length := bytes.extent
  refine ⟨xs,⟨?_,?_,?_⟩,?_⟩
  · change (field o.store Musl.Stdio.stdin 16 64).toNat=(field o.store Musl.Stdio.stdin 8 64).toNat+xs.length
    rw [cell 16 (.inr rfl),pos,extent]
  · intro nonempty
    change Readable o.store (field o.store Musl.Stdio.stdin 8 64) xs.length
    rw [pos]; exact Exit.readableOfSpace (post.keeps scratch).1 (bytes.readable nonempty)
  · intro i hi
    change memLoad o.store (field o.store Musl.Stdio.stdin 8 64+BitVec.ofNat 64 i) 8=_
    rw [pos]
    have rd : Readable c.mem (field c.mem Musl.Stdio.stdin 8 64) xs.length := bytes.readable (by intro empty; simp [empty] at hi)
    have addr := toNat_add_ofNat rd.1 hi
    exact (keep _ 8 (by rw [addr]; have := rd.1; omega) (buffer i (by omega))).trans (bytes.bytes i hi)
  · rw [(writerQueues post).1]; exact queued

end ProvableZdr.Llama2c.ChatLoop.Output
