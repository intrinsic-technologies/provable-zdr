import ProvableZdr.Llama2c.RunState.Machine.WriterShutdown
import ProvableZdr.Llama2c.RunState.Machine.GuardArrival

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Musl.Stdio WriteRequest Llama2c.Main.Exit

/-- The process facts used to build exit's travel frame. Neither a writev
    reply nor a timer expiry changes these facts. -/
structure MessageProcess (l : Launch) (k : KernelData) : Prop where
  current : k.current=some l.tid
  exit : LinuxUserProofs.VM.ExitReady k l.tid
  owner : ∀ task, k.task? l.tid=some task → task.process=l.tid.toProcessId
  absent : ∀ id, k.socket? id=none
  files : Basic.Space.FilesApart k

theorem MessageProcess.ofKernel {l s} (facts : KernelFacts l s) (current : s.external.current=some l.tid) : MessageProcess l s.external :=
  ⟨current,kernelReady facts,facts.taskProcess,facts.socketAbsent,facts.filesApart⟩

theorem MessageProcess.travel {l s} (h : MessageProcess l s.external)
    (safe : Llama2c.Safe l.initial s l.tid l.ports) (only : OnlyTask s l.tid) : TravelReady l s :=
  ⟨safe,h.exit,only,h.owner,h.absent,h.files⟩

theorem MessageProcess.afterStores {l k u W} (h : MessageProcess l k) (write : KeptBytes k u W) :
    MessageProcess l u := by
  have ready := Exit.History.exitReadyFrame h.exit write
  obtain ⟨_,rfl⟩ := write.eq
  exact ⟨h.current,ready,h.owner,h.absent,h.files⟩

theorem MessageProcess.afterTimers {l k u} (h : MessageProcess l k) (elapsed : TimersExpired k u) :
    MessageProcess l u := by
  induction elapsed with
  | refl => exact h
  | expire _ _ _ _ _ ih => exact ih ⟨h.current,h.exit.expired,h.owner,h.absent,h.files⟩

private theorem MessageProcess.phase {l k u} (h : MessageProcess l k) (current : k.current=some l.tid)
    (changed : PhaseChanged k u l.tid) : MessageProcess l u := by
  have space : Memory.space u=Memory.space k := congrArg (·.getD {}) (changed.memory current).1
  have kept := h.exit.phaseChanged changed
  obtain ⟨task,phase,found,_,_,rfl⟩ := changed
  refine ⟨current,kept,?_,h.absent,?_⟩
  · intro t selected
    rw [task?_setTask,ite_eq_left rfl] at selected
    cases selected
    exact h.owner task found
  · intro x map p hit wr back
    rw [space] at hit
    exact h.files x map p hit wr back

private theorem MessageProcess.effect {l k u id bytes raw} (h : MessageProcess l k)
    (accepted : PipeWrite.Effect k id bytes raw u) : MessageProcess l u := by
  have after (q : LinuxUser.Pipe) : MessageProcess l (Pipe.afterWrite k id q) :=
    ⟨h.current,readyAfterWrite h.exit id q,h.owner,h.absent,h.files⟩
  cases accepted <;> first | exact h | exact after _

/-- The same task remains ready for exit after the actual fwrite reply, even
    if its callback or either epilogue admitted unrelated timer expiries. -/
theorem messageReturnProcess {K : Knows} {L : Lifting image K} {l : Launch}
    {c core writer stack before answers o} (initial : MessageProcess l c.mem)
    (reached : MessageWriterAt c core writer)
    (observed : MessageReturned L c writer l.tid l.ports.sink stack before answers o) :
    MessageProcess l o.store := by
  obtain ⟨_,_,_,_,_,_,_,_,reply,_,elapsed⟩ := observed.reply
  have start : MessageProcess l writer.mem :=
    reached.inner.memory ▸ ((initial.afterStores reached.outer.frame).afterStores (Fwritex.setupFrame core))
  obtain ⟨prior,times,entered⟩ := reply.entered
  have prepared := start.afterStores (WriteRequest.frame writer)
  have pending := (prepared.afterTimers times).phase (entered.current.symm.trans reply.current) entered
  have returned := (pending.effect reply.effect).phase (reply.effect.memory.1.trans reply.current) reply.phase
  exact (returned.afterStores reply.returned.frame).afterTimers elapsed

end ProvableZdr.Llama2c.RunState.Machine
