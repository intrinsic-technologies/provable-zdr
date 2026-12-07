import ProvableZdr.Llama2c.ChatLoop.Prompt.RefillReturn

namespace ProvableZdr.Llama2c.ChatLoop.Prompt
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec.Llama2c Composition Pipe Musl.Stdio

/-- An unsuccessful scalar refill leaves the entire unconsumed queue for the
    next turn, including when the kernel physically copied unreported bytes. -/
theorem windowAfterScalarFailure {l s e as t q copied value prior tid} {r : PipeRequest l s e}
    {c v o} (copy : ReadCopy r as t q copied value) (buffers : r.buffers = [⟨0x4177e8,1024⟩])
    (times : TimersExpired (ReadRequest.prepared c ReadLine.buffer) prior)
    (phase : PhaseChanged prior s.external tid) (current : s.external.current = some tid)
    (queue : pipeBytes t l.ports.source = (pipeBytes s l.ports.source).drop value.toNat) (rc : value ≤ 0)
    (pre : ReadRequest.Input c ReadLine.buffer 0) (layout : ReadFile.Layout c ReadLine.buffer)
    (file : word c.args 7 = Musl.Stdio.stdin) (drained : field c.mem Musl.Stdio.stdin 8 64 = field c.mem Musl.Stdio.stdin 16 64)
    (post : ReadFile.Zero c true v t.external o)
    (away : ∀ off ∈ [8,16], ∀ w ∈ ReadReply.activeRanges true v t.external ++ [(word c.args 7,4)],
      Apart t.external (Musl.Stdio.stdin + BitVec.ofNat 64 off) 8 w.1 w.2) :
    PipeInputWindow l {t with external := o.store} (pipeBytes s l.ports.source) := by
  have across := acrossScalarRead copy buffers times phase current
  have frame := post.2.2.1
  have kept (off) (member : off ∈ [8,16]) : field o.store Musl.Stdio.stdin off 64 = field c.mem Musl.Stdio.stdin off 64 := by
    have bound : off + 8 ≤ 232 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega
    have low := (pre.file.readAt off 8 bound (by decide)).1
    rw [file] at low
    exact (frame.load low (away _ member)).trans (by simpa [file] using across.field layout pre off 64 bound (by decide))
  refine ⟨[],⟨?_,by simp,by simp⟩,?_⟩
  · rw [kept 16 (by simp),kept 8 (by simp),drained]; simp
  · obtain ⟨_,eq⟩ := frame.eq
    have same : pipeBytes {t with external := o.store} l.ports.source = pipeBytes t l.ports.source := by rw [eq]; rfl
    simpa [same,queue,Int.toNat_of_nonpos rc]

end ProvableZdr.Llama2c.ChatLoop.Prompt
