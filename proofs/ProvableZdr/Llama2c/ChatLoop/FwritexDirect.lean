import ProvableZdr.Llama2c.Musl.Stdio.FwritexSetup
import ProvableZdr.Llama2c.Musl.Stdio.FwritexTail
import ProvableZdr.Llama2c.ChatLoop.Output.FirstPipeCall
import ProvableZdr.Llama2c.ChatLoop.Output.PureFileTimers

/-! timer-aware direct-overflow and unified stdout `__fwritex` contracts.
    Used by the guide `printf` sites (whose strings contain no LF) so that
    `Fmt.Print.stdoutContractWithTimers` covers fitting buffered writes,
    first-use `__stdout_write` probes, and regular `__stdio_write` flushes. -/

namespace ProvableZdr.Llama2c.ChatLoop.Output.Fwritex

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Musl.Stdio Musl.Stdio.Fwritex PipeWrite Img

abbrev Out := CFG.Output Value KernelData Reg.count
abbrev Log := List (KernelState × Decision)

/-- Context for a direct-overflow `__fwritex` call on stdout. -/
structure DirectContext where
  first : Bool
  caller : Call
  launch : Launch
  space : AddressSpace
  epoch : KernelData

def DirectContext.firstCtx (a : DirectContext) (inner : Call) : FirstProbe.Context :=
  ⟨inner, a.launch, a.space, a.epoch⟩

def DirectContext.regularCtx (a : DirectContext) (inner : Call) : Writer :=
  ⟨inner, 1, a.launch.ports.sink, a.space, a.launch.tid⟩

structure DirectReady (a : DirectContext) : Prop where
  entry : Fwritex.Entry a.caller
  ret : a.caller.Returnable
  allowed : Towrite.denied (memLoad a.caller.mem (fp a.caller) 32) = false
  overflow : (field (setup a.caller) (fp a.caller) 32 64 - writePos a.caller (setup a.caller)).toNat <
    (Fwritex.count a.caller).toNat
  target : field (setup a.caller) (fp a.caller) 72 64 = link (writer a.first)
  current : a.caller.mem.current = some a.launch.tid
  callback : ∀ inner, TailChild a.caller inner (setup a.caller) →
    if a.first then FirstProbe.Room (a.firstCtx inner)
    else WriterEntry (a.regularCtx inner)

def DirectPost (a : DirectContext) (o : Out) (rs : Log) : Prop :=
  a.caller.Returns o ∧ o.values[22] = a.caller.args[22] ∧
    (word o.values 0 = 0 ∨ word o.values 0 = Fwritex.count a.caller) ∧
    ∃ inner, TailChild a.caller inner (setup a.caller) ∧
      if a.first then FirstProbe.spec.post (a.firstCtx inner) o rs
      else pipeWriteSpec.post (a.regularCtx inner) o rs

def directSpec : CallsSpec true where
  Ctx := DirectContext
  pre a v m := a.caller.Holds v m ∧ DirectReady a
  post := DirectPost

private theorem tailChildReturned {c inner m} (h : TailChild c inner m) (e : ExitFrame c m) {o}
    (abi : inner.Returns o) : c.Returns o := by
  have pc : inner.ret = c.ret := by
    unfold Call.ret; rw [h.memory, h.stack]
    simpa [Fwritex.spills, StackWords.readSaved, StackWords.slot] using e.saved 0 (by decide)
  exact ⟨abi.1.trans (congrArg (fun p : Ptr => some (⟨64, p⟩ : Value)) pc),
    abi.2.1.trans (congrArg (· + 8) h.stack), h.saved.trans abi.2.2⟩

private theorem route {a : DirectContext} (h : DirectReady a) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image "__fwritex" a.caller.args a.caller.mem s = some t ∧
      TailChild a.caller inner (setup a.caller) ∧
      ∀ u, Thread.enterFn image (writer a.first) inner.args inner.mem s = some u → StepsLe image 55 t u := by
  obtain ⟨t, v, start, front, regs, rax⟩ := setupEntry h.entry h.allowed s
  have file := WriteRequest.fileAccessOfSpace h.entry.file (setupFrame a.caller).space
  obtain ⟨w, test, wr, _⟩ := choose regs file s
  rw [rax, ite_eq_left h.overflow] at test
  obtain ⟨inner, child, go⟩ := tail wr (h.entry.exitSetup h.ret) file a.first h.target s
  refine ⟨t, inner, start, child, ?_⟩
  intro u entered
  rw [entered] at go
  exact ((front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__fwritex.counts 1).length ≤ 4))).trans
    (StepsLe.blockAt lookup go (by decide : max 1 (Fn.__fwritex.counts 10).length ≤ 10))).mono (by decide)

private theorem regularOutcome {a : DirectContext} {inner o rs} (h : DirectReady a)
    (hf : a.first = false) (child : TailChild a.caller inner (setup a.caller))
    (post : pipeWriteSpec.post (a.regularCtx inner) o rs) :
    DirectPost a o rs := by
  have post' := post
  obtain ⟨_, _, _, _, _, _, mid, _, pPost, _, eqO, _, df⟩ := post'
  have abi : inner.Returns o := eqO ▸ pPost.returned.abi
  have rc : word o.values 0 = 0 ∨ word o.values 0 = Fwritex.count a.caller := by
    have r := pPost.returned.result
    rw [eqO]; dsimp only
    rw [r]; split
    · exact .inl rfl
    · exact .inr child.count
  refine ⟨tailChildReturned child (h.entry.exitSetup h.ret) abi, df.trans child.df, rc, inner, child, ?_⟩
  simpa [hf] using post

private theorem firstOutcome {a : DirectContext} {inner o rs} (h : DirectReady a)
    (ht : a.first = true) (child : TailChild a.caller inner (setup a.caller))
    (post : FirstProbe.spec.post (a.firstCtx inner) o rs) :
    DirectPost a o rs := by
  have post' := post
  obtain ⟨abi, df, _, _, inner2, mid, _, _, _, _, _, sub, pPost, rax, _, _, _⟩ := post'
  obtain ⟨_, _, _, _, _, _, mid2, _, wPost, _, eqMid, _, _⟩ := pPost
  have rc : word o.values 0 = 0 ∨ word o.values 0 = Fwritex.count a.caller := by
    rw [rax, eqMid]; dsimp only
    rw [wPost.returned.result]; split
    · exact .inl rfl
    · exact .inr (sub.count.trans child.count)
  refine ⟨tailChildReturned child (h.entry.exitSetup h.ret) abi, df.trans child.df, rc, inner, child, ?_⟩
  simpa [ht] using post

/-- Bounded direct-overflow `__fwritex`, supporting both first-use
    `__stdout_write` and regular `__stdio_write` on the pipe sink. -/
theorem directBudget (limit : Nat) : CallsBudgetAt image "__fwritex" directSpec limit 150 := by
  rintro a _ _ _ ⟨⟨rfl, rfl⟩, h⟩ s
  obtain ⟨t, inner, start, child, go⟩ := route h s
  obtain ⟨_, eqSetup⟩ := (setupFrame a.caller).eq
  have memEq := child.memory.trans eqSetup
  cases hf : a.first
  · have ready : WriterEntry (a.regularCtx inner) := by
      have cb := h.callback inner child; simpa [hf] using cb
    obtain ⟨u, ent, body⟩ := pipeWriteBudget 0 (a.regularCtx inner) inner.args inner.mem
      (Nat.le_refl 0) ⟨⟨rfl, rfl⟩, ready⟩ s
    obtain ⟨j, cap, path⟩ := go u (by simpa [writer, hf] using ent)
    refine ⟨t, start, ?_⟩
    intro K L tid cur only α obs acc
    have nested : CallsTaskEntry inner.mem tid :=
      (show CallsTaskEntry a.caller.mem tid from ⟨cur, only⟩).of_tasks (by rw [memEq]) (by rw [memEq])
    have seg := Calls.mapEnd (body K L tid nested.current nested.alone α obs acc)
      (Q := fun observed z => CallsEnd image directSpec a s tid obs acc observed z K) (by
        intro observed z endpoint
        rcases endpoint with ((⟨F, o, rs, found, last, stack, what, post, log⟩ | ⟨_, _, impossible, _⟩) | ⟨_, _, impossible, _⟩)
        · exact CallsEnd.of_returnThread ⟨F, found, last, stack, what⟩ (regularOutcome h hf child post) log
        · exact impossible.elim
        · exact impossible.elim)
    exact (CallsInvariant.steps (fun loc => loc.enterFn start) path seg).mono (by omega)
  · have ready : FirstProbe.Room (a.firstCtx inner) := by
      have cb := h.callback inner child; simpa [hf] using cb
    obtain ⟨u, ent, body⟩ := FirstProbe.budget 0 (a.firstCtx inner) inner.args inner.mem
      (Nat.le_refl 0) ⟨⟨rfl, rfl⟩, ready⟩ s
    obtain ⟨j, cap, path⟩ := go u (by simpa [writer, hf] using ent)
    refine ⟨t, start, ?_⟩
    intro K L tid cur only α obs acc
    have nested : CallsTaskEntry inner.mem tid :=
      (show CallsTaskEntry a.caller.mem tid from ⟨cur, only⟩).of_tasks (by rw [memEq]) (by rw [memEq])
    have seg := Calls.mapEnd (body K L tid nested.current nested.alone α obs acc)
      (Q := fun observed z => CallsEnd image directSpec a s tid obs acc observed z K) (by
        intro observed z endpoint
        rcases endpoint with ((⟨F, o, rs, found, last, stack, what, post, log⟩ | ⟨_, _, impossible, _⟩) | ⟨_, _, impossible, _⟩)
        · exact CallsEnd.of_returnThread ⟨F, found, last, stack, what⟩ (firstOutcome h hf child post) log
        · exact impossible.elim
        · exact impossible.elim)
    exact (CallsInvariant.steps (fun loc => loc.enterFn start) path seg).mono (by omega)

theorem directContract : SatisfiesCalls image "__fwritex" directSpec :=
  fun limit => ⟨150, directBudget limit⟩

theorem directHistory {a o rs} (post : DirectPost a o rs) : ∀ r ∈ rs, replyRule r := by
  obtain ⟨_, _, _, inner, _, body⟩ := post
  cases hf : a.first
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at body
    exact writerHistory body
  · simp only [hf, ↓reduceIte] at body
    exact FirstProbe.history body

/-- Unified timer-aware `__fwritex` specification for newline-free stdout
    writes: `.inl c` takes the pure fitting buffer path (with timer expiries);
    `.inr d` takes the direct overflow path (`__stdout_write` or `__stdio_write`). -/
def stdoutWriterSpec : CallsSpec true where
  Ctx := Sum Call DirectContext
  size
    | .inl c => (Fwritex.count c).toNat
    | .inr _ => 0
  pre
    | .inl c, v, m => (Direction.pureFileWithTimers Fwritex.fittingSpec Call.args
        (fun x => (Fwritex.count x).toNat)).pre c v m
    | .inr d, v, m => directSpec.pre d v m
  post
    | .inl c, o, rs => (Direction.pureFileWithTimers Fwritex.fittingSpec Call.args
        (fun x => (Fwritex.count x).toNat)).post c o rs
    | .inr d, o, rs => directSpec.post d o rs

theorem stdoutWriterBudget (limit : Nat) :
    CallsBudgetAt image "__fwritex" stdoutWriterSpec limit (max (10 * limit + 73) 150) := by
  intro a v m size pre s
  cases a with
  | inl c =>
    obtain ⟨t, ent, body⟩ := Direction.fittingWriteWithTimers limit c v m size pre s
    refine ⟨t, ent, ?_⟩
    intro K L tid cur only α obs acc
    apply CallsSegment.mono (n := 10 * limit + 73) _ (Nat.le_max_left ..)
    apply Calls.mapEnd (body K L tid cur only α obs acc)
    intro observed z endpoint
    rcases endpoint with ((⟨F, o, rs, found, last, stack, what, post, log⟩ | ⟨_, _, impossible, _⟩) | ⟨_, _, impossible, _⟩)
    · exact CallsEnd.of_returnThread ⟨F, found, last, stack, what⟩ post log
    · exact impossible.elim
    · exact impossible.elim
  | inr d =>
    obtain ⟨t, ent, body⟩ := directBudget limit d v m (Nat.zero_le _) pre s
    refine ⟨t, ent, ?_⟩
    intro K L tid cur only α obs acc
    apply CallsSegment.mono (n := 150) _ (Nat.le_max_right ..)
    apply Calls.mapEnd (body K L tid cur only α obs acc)
    intro observed z endpoint
    rcases endpoint with ((⟨F, o, rs, found, last, stack, what, post, log⟩ | ⟨_, _, impossible, _⟩) | ⟨_, _, impossible, _⟩)
    · exact CallsEnd.of_returnThread ⟨F, found, last, stack, what⟩ post log
    · exact impossible.elim
    · exact impossible.elim

theorem stdoutWriterContract : SatisfiesCalls image "__fwritex" stdoutWriterSpec :=
  fun limit => ⟨_, stdoutWriterBudget limit⟩

theorem stdoutWriterHistory {a o rs} (post : stdoutWriterSpec.post a o rs) :
    ∀ r ∈ rs, replyRule r := by
  cases a with
  | inl c =>
    obtain ⟨rfl, _⟩ := post
    intro _ h; cases h
  | inr d => exact directHistory post

end ProvableZdr.Llama2c.ChatLoop.Output.Fwritex
