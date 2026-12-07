import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls
import ProvableZdr.Llama2c.ChatLoop.PiecePrintf

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat.NativePrompt

/-- The ready formatter contract for a caller-owned string implies precisely the
    public return facts of the native prompt. Its key fixes the original call. -/
theorem pieceReady {l entry J c ptr bs phase}
    (h : PrintEntry l entry J c (.piece ptr bs) phase) :
    let first := decide (field c.mem stdout 32 64 = 0)
    ∃ key : (piecePrintfSpec l first).Ctx,
      (piecePrintfSpec l first).size key ≤ 3100 ∧
      (piecePrintfSpec l first).pre key c.args c.mem ∧
      ∀ o rs, (piecePrintfSpec l first).post key o rs →
        Printed l entry J c (.piece ptr bs) phase o rs := by
  obtain ⟨arg, nz, str, away, len⟩ := h.text ptr bs rfl
  obtain ⟨key, size, pre, post⟩ := piecePrintfReady h.abi h.format arg h.fs h.df
    h.rsp h.persistent h.stdio h.input h.task.current h.task.alone nz str away len h.budget
  refine ⟨key, size, pre, ?_⟩
  intro o rs returned
  obtain ⟨abi, df, history, per, io, input, spent, kept, space, fs, current, alone, _⟩ :=
    post o rs returned
  exact ⟨abi, df, history, per, io, input, ⟨current, alone⟩, spent, kept, space, fs⟩

/-- Run either template against the every-reply semantics, passing the result
    and the original physical return to the caller's continuation. -/
theorem formatterGame {l entry J c kind phase st t} {K : Knows} (L : Lifting Img.image K)
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {acc : List α} {b : Nat}
    (h : PrintEntry l entry J c kind phase)
    (en : Thread.enterFn Img.image "printf" c.args c.mem st = some t)
    (next : ∀ o rs, Printed l entry J c kind phase o rs →
      ∃ u, Thread.ret Img.image st o = .next u ∧
        CallsSegment L l.tid obs Q b (acc ++ callsObserved obs rs) u) :
    ∃ n, CallsSegment L l.tid obs Q n acc t := by
  cases kind with
  | assistant =>
    refine ⟨_, Llama2c.ChatLoop.stdoutPrintf .assistant L st obs (b := b) trivial h.abi h.format
      (by intro ptr bs eq; cases eq) h.fs h.df h.rsp h.persistent h.stdio
      h.input h.task h.budget t en ?_⟩
    intro o rs abi df hist per stdio input task spent kept space fs
    exact next o rs ⟨abi, df, hist, per, stdio, input, task, spent, kept, space, fs⟩
  | piece ptr bs =>
    obtain ⟨key, size, pre, post⟩ := pieceReady h
    obtain ⟨start, actual, run⟩ :=
      piecePrintfBudget l _ key c.args c.mem size pre st
    obtain rfl := Option.some.inj (en.symm.trans actual)
    have task : CallsTaskEntry t.cursor.store l.tid :=
      enterFn_store (Thread.Outcome.ofOption_eq_next.mpr actual) ▸ h.task
    exact ⟨_, Calls.resumeOrStop (run K L l.tid h.task.current h.task.alone α obs acc) task
      (fun o rs hp _ => next o rs (post o rs hp))
      (fun _ _ _ hp => (piecePrintfSpec_exit_false hp).elim)
      (fun _ _ _ hp => (piecePrintfSpec_fault_false hp).elim)⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
