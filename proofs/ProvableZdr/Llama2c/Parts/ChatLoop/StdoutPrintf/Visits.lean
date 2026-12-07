import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Funds

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Output Output.Fwritex Musl.Fmt Musl.Fmt.Print

theorem assistantWrite {l ds J entry c d sp limit}
    (pure : PureTransport l ds) (writer : Writer l ds) (probe : Probe l ds)
    (file : Fwritex.fp c = stdout) (window : WriterWindow entry c d)
    (lo : 8 ≤ d) (hi : d+144 ≤ 32712)
    (ready : stdoutWriterSpec.pre ((stdoutWriterChoice l sp limit).context .direct c) c.args c.mem) :
    WriteActionRunner l ds J c "__fwritex"
      (stdoutWriterSpec.post ((stdoutWriterChoice l sp limit).context .direct c)) (ReturnGuard c) := by
  by_cases fits : (Fwritex.count c).toNat ≤
      (field (Fwritex.setup c) (Fwritex.fp c) 32 64 - Fwritex.writePos c (Fwritex.setup c)).toNat
  · have ctx : (stdoutWriterChoice l sp limit).context .direct c = .inl c := by
      simp only [stdoutWriterChoice, fits, ↓reduceIte]; rfl
    rw [ctx] at ready ⊢
    intro cur stack time en live _ accept
    exact fittingRunner pure ready.2 cur stack time en live trivial accept
  · let a : DirectContext := ⟨decide (field (Fwritex.setup c) stdout 72 64 = link "__stdout_write"), c, l, sp, Fwritex.setup c⟩
    have ctx : (stdoutWriterChoice l sp limit).context .direct c = .inr a := by
      simp only [stdoutWriterChoice, fits, ↓reduceIte]; rfl
    rw [ctx] at ready ⊢
    exact directAtWindow (a := a) pure writer probe ready.2 file window lo hi

theorem pieceWrite {l ds J entry c d sp limit}
    (pure : PureTransport l ds) (writer : Writer l ds) (probe : Probe l ds)
    (file : Fwritex.fp c = stdout) (window : WriterWindow entry c d)
    (lo : 8 ≤ d) (hi : d+192 ≤ 32712)
    (ready : stdoutWriterSpecFull.pre ((stdoutWriterChoiceFull l sp limit).context .direct c) c.args c.mem) :
    WriteActionRunner l ds J c "__fwritex"
      (stdoutWriterSpecFull.post ((stdoutWriterChoiceFull l sp limit).context .direct c)) (ReturnGuard c) := by
  by_cases overflow : (field (Fwritex.setup c) stdout 32 64 - Fwritex.writePos c (Fwritex.setup c)).toNat <
      (Fwritex.count c).toNat
  · let a : DirectContext := ⟨decide (field (Fwritex.setup c) stdout 72 64 = link "__stdout_write"), c, l, sp, Fwritex.setup c⟩
    have ctx : (stdoutWriterChoiceFull l sp limit).context .direct c = .inl (.inr a) := by
      simp only [stdoutWriterChoiceFull, overflow, ↓reduceIte]; rfl
    rw [ctx] at ready ⊢
    exact directAtWindow (a := a) pure writer probe ready.2 file window lo (by omega)
  · by_cases line : (Fwritex.lineMode c (Fwritex.setup c)).msb = false ∧ Fwritex.lineCount c ≠ 0
    · let a : DirectContext := ⟨decide (field (Fwritex.setup c) stdout 72 64 = link "__stdout_write"), c, l, sp, memStore (Fwritex.setup c) (Fwritex.childSlot c) Fwritex.linePC⟩
      have ctx : (stdoutWriterChoiceFull l sp limit).context .direct c = .inr a := by
        simp only [stdoutWriterChoiceFull, overflow, line.1, true_and, ↓reduceIte]
        exact ite_eq_left line.2
      rw [ctx] at ready ⊢
      intro cur stack time en live _ accept
      exact lineAtWindow (a := a) pure writer probe ready.2 file window lo hi cur stack time en live trivial accept
    · have ctx : (stdoutWriterChoiceFull l sp limit).context .direct c = .inl (.inl c) := by
        simp only [stdoutWriterChoiceFull, overflow, line, ↓reduceIte]; rfl
      rw [ctx] at ready ⊢
      intro cur stack time en live _ accept
      exact fittingRunner pure ready.2 cur stack time en live trivial accept

/-- Execute a visit at the exact caller frame certified by the emitting
    template. The earlier timer interval may extend into its prefix. -/
theorem runVisit {l ds J visits p x entry acc st t frame d cost post dest}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) acc) (stack : ChatStack st)
    (fr : Frames [frame]) (guard : ReturnGuard d (frame::st))
    (member : t.fn ∈ functions) (reach : Certificates.ChatCode.ReachExt.chatReach t.fn t.label)
    (time : TimersExpired t.cursor.store x.machine.external)
    (run : Running x l.tid ((t.withStore x.machine.external).withStack st))
    (arrive : ReachesChild t d .direct frame cost)
    (invoke : WriteActionRunner l ds J d "__fwritex" post (ReturnGuard d))
    (accept : ∀ o rs, post o rs → ∃ u, Thread.ret image (frame::st) o = .next u)
    (next : ∀ {q y o rs u}, NativeReplies l entry (ds ++ q) (acc ++ rs) → post o rs →
      Thread.ret image (frame::st) o = .next u → Running y l.tid u → Cursor l ds J visits q y →
      Chunk .output l ds J visits dest q y) :
    Chunk .output l ds J visits dest p x := by
  obtain ⟨kid, en, n, _, walk⟩ := arrive.path []
  have empty := arrive.start.empty
  have short : StepsN image n t kid := by simpa only [← empty, Thread.withStack_self] using walk
  have full : Running x l.tid ((t.withStore x.machine.external).withStack (t.stack ++ st)) := by
    simpa only [empty, List.nil_append] using run
  have callers := Thread.enterFn_stack_eq en
  have enFull : Thread.enterFn image "__fwritex" d.args d.mem (frame::st) =
      some (kid.withStack (kid.stack ++ st)) := by
    change Thread.enterFn image WriteAction.direct.name _ _ _ = _
    rw [Thread.enterFn_stack (stack := [frame]) (frame::st), en, callers]
    rfl
  apply followTimedSteps pure cur log short member reach (by rw [empty]; simp [Frames]) stack time full
  intro q y here records elapsed actual
  apply NativePrompt.bind (invoke here (fr.chatStack stack) (Thread.enterFn_store en ▸ elapsed)
    (Llama2c.Main.Exit.enterOn enFull _) actual guard accept)
  rintro q' y' ⟨o, rs, u, child, hp, ret, running, cursor⟩
  exact next (joinReplies records child) hp ret running cursor

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
