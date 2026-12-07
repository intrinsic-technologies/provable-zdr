import ProvableZdr.Llama2c.Main.Exit.Ready
import ProvableZdr.Llama2c.Musl.Fn.ExitCleanHook

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Llama2c.Main.Exit

/-- The part of the row's kernel facts needed after the diagnostic has changed
the sink pipe and its epoll notifications. -/
structure DiagnosticKernel (l : Launch) (k : KernelData) : Prop where
  ready : LinuxUserProofs.VM.ExitReady k l.tid
  owner : ∀ t, k.task? l.tid=some t → t.process=l.tid.toProcessId
  sockets : ∀ id, k.socket? id=none
  files : Basic.Space.FilesApart k
  space : ∃ sp, k.currentSpace?=some sp

namespace DiagnosticKernel

theorem ofRow {l s} (h : Concrete.KernelFacts l s) : DiagnosticKernel l s.external := by
  obtain ⟨sp,sel,_⟩ := h.space
  exact ⟨kernelReady h,h.taskProcess,h.socketAbsent,h.filesApart,sp,sel⟩

theorem kept {l a b W} (h : DiagnosticKernel l a) (frame : KeptBytes a b W) : DiagnosticKernel l b := by
  have ready := Exit.History.exitReadyFrame h.ready frame
  obtain ⟨back,eq⟩ := frame.eq
  rw [eq] at ready ⊢
  exact ⟨ready,h.owner,h.sockets,h.files,h.space⟩

theorem expired {l a b} (h : DiagnosticKernel l a) (timers : TimersExpired a b) : DiagnosticKernel l b := by
  induction timers with
  | refl => exact h
  | expire _ _ _ _ _ ih => exact ih ⟨h.ready.expired,h.owner,h.sockets,h.files,h.space⟩

theorem phase {l a b} (h : DiagnosticKernel l a) (ch : PhaseChanged a b l.tid)
    (cur : a.current=some l.tid) : DiagnosticKernel l b := by
  have mem := ch.memory cur
  have view : Memory.space b=Memory.space a := congrArg (·.getD {}) mem.1
  obtain ⟨old,now,was,isNow,same,_⟩ := ch.task?
  have ready := h.ready.phaseChanged ch
  obtain ⟨_,_,_,_,_,eq⟩ := ch
  refine ⟨ready,?_,?_,?_,?_⟩
  · intro t hit
    obtain rfl := Option.some.inj (hit.symm.trans isNow)
    exact same.trans (h.owner _ was)
  · rw [eq]; exact h.sockets
  · unfold Basic.Space.FilesApart; rw [view,eq]; exact h.files
  · rw [mem.1]; exact h.space

theorem afterWrite {l k} (h : DiagnosticKernel l k) (id queue) : DiagnosticKernel l (Pipe.afterWrite k id queue) :=
  ⟨readyAfterWrite h.ready _ _,h.owner,h.sockets,h.files,h.space⟩

end DiagnosticKernel
end ProvableZdr.Llama2c.BuildTokenizer.Machine
