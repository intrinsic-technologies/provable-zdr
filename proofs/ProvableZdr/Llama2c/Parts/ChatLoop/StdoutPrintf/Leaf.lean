import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Native
import ProvableZdr.Llama2c.ChatLoop.Output.PureFileTimers

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img ScratchDepth.Interior

/-- Every retained return frame, including main's final frame, resumes a
    particular linked basic block. The guard compares only the return tag. -/
private theorem retOn {st o v} (stack : ChatStack st) (ret : Thread.ret image st o = .next v)
    (m : KernelData) :
    Thread.ret image st {o with store := m} = .next (v.withStore m) := by
  have top : ∃ f b g tail, st = Frame.call f b g :: tail := by
    obtain ⟨frames, rfl, ok⟩ := stack
    cases frames with
    | nil => exact ⟨_, _, _, _, rfl⟩
    | cons fr rest =>
      obtain ⟨f, b, pc, rfl, _, _⟩ := ok fr List.mem_cons_self
      exact ⟨_, _, _, _, rfl⟩
  obtain ⟨f, b, g, tail, rfl⟩ := top
  simp only [Thread.ret_call] at ret ⊢
  split at ret
  · rename_i ok
    rw [ite_eq_left ok]
    obtain ⟨F, body, found, block, rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp ret)
    exact Thread.Outcome.ofOption_eq_next.mpr (Thread.enter_of_blocks found block ..)
  · contradiction

theorem mapEnd {l ds point src dest p x} (h : ChatSlice l ds point src p x)
    (next : ∀ {q y}, src q y → dest q y) : ChatSlice l ds point dest p x := by
  obtain ⟨live, here, go⟩ := h
  exact ⟨live, here, fun z => ⟨(go z).1, fun before moved eff =>
    ((go z).2 before moved eff).imp_right next⟩⟩

/-- Run the local epilogue through the actual RET. Any timer delivery is
    retained in the returned store while the saved register values and tag
    still identify the original output. -/
theorem finishPureEnd {l ds J visits p x t st entry rs dest B o v}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs) (exec : ExecWithin image B t o)
    (member : t.fn ∈ functions) (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (empty : t.stack = []) (stack : ChatStack st) (run : Running x l.tid (t.withStack st))
    (ret : Thread.ret image st o = .next v)
    (next : ∀ {q y u}, Cursor l ds J visits q y → NativeReplies l entry (ds ++ q) rs →
      TimersExpired o.store y.machine.external →
      Thread.ret image st {o with store := y.machine.external} = .next u →
      Running y l.tid u → dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨n, u, _, walked, returned⟩ := exec
  obtain ⟨lastEmpty, last⟩ := step_done_withStack returned st
  have steps : StepsN image (n+1) (t.withStack st) v := by
    have path := walked.append st
    rw [empty, lastEmpty, List.nil_append] at path
    exact path.trans (.succ (last.trans ret) (.zero _))
  have full : Running x l.tid (t.withStack (t.stack ++ st)) := by simpa only [empty, List.nil_append] using run
  have rel := running_relation cur.agrees full
  have mem : t.cursor.store = x.machine.external := rel.store
  have path : PurePath l (t.withStack st) (n+1) := by
    have h := formatterPurePath (l := l) walked rel.boundary member reach (by rw [empty]; simp [Frames])
      stack (mem ▸ cur.phys.kernel.filesApart)
    change PurePath l (t.withStack (t.stack ++ st)) n ∧ PurePath l (t.withStack (t.stack ++ st)) (n+1) at h
    rw [empty, List.nil_append] at h
    intro i a b hi prefixSteps moved
    exact h.2 hi prefixSteps moved
  apply mapEnd (transportWithLog pure cur run steps path log)
  rintro q y ⟨⟨here, actual, time⟩, records⟩
  exact next here records (ret_store ret ▸ time) (retOn stack ret _) actual


end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
