import ProvableZdr.Llama2c.ChatLoop.FwritexDirect
import ProvableZdr.Llama2c.ChatLoop.Output.FirstBoundary
import ProvableZdr.Llama2c.ChatLoop.Output.Direction
import ProvableZdr.Llama2c.Musl.Stdio.FwritexLineSite
import ProvableZdr.Llama2c.Musl.Stdio.FwritexSuffix
import ProvableZdr.Llama2c.Musl.Stdio.FwritexFitting

/-! timer-aware line-buffered `__fwritex` contract (`lineSpec`, `lineBudget`)
    and unified full stdout writer contract (`stdoutWriterSpecFull`,
    `stdoutWriterBudgetFull`, `stdoutWriterContractFull`) covering all three
    `__fwritex` branches on pipe-backed stdout:
    1. fitting buffered copy (`pureFileWithTimers Fwritex.fittingSpec`),
    2. direct overflow (`directSpec`, first-use `__stdout_write` or regular `__stdio_write`),
    3. line-buffered LF split (`lineSpec`, first-use `__stdout_write` or regular `__stdio_write`
       for the prefix through the last `'\n'`, followed by optional `memcpy` of the suffix).

    This unlocks `printf("%s", piece)` for arbitrary decoded tokenizer pieces
    (including pieces containing `'\n'`, such as newline tokens). -/

namespace ProvableZdr.Llama2c.ChatLoop.Output.Fwritex

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Musl.Stdio Musl.Stdio.Fwritex PipeWrite Img StackWords

abbrev lineAfter (c : Call) : Ptr := Fwritex.src c + Fwritex.lineLength c
abbrev lineLeft (c : Call) : Ptr := Fwritex.count c - Fwritex.lineLength c

theorem lineNat (c : Call) : (Fwritex.lineLength c).toNat = Fwritex.lineCount c := by
  have small := Fwritex.throughLF_le c c.mem (Fwritex.count c).toNat
  have cap := (Fwritex.count c).isLt
  rw [Fwritex.lineLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fwritex.lineCount; omega)]

theorem leftNat (c : Call) : (lineLeft c).toNat = (Fwritex.count c).toNat - Fwritex.lineCount c := by
  have small := Fwritex.throughLF_le c c.mem (Fwritex.count c).toNat
  unfold lineLeft
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [lineNat]; exact small)), lineNat]

/-- Post-callback geometry for copying the suffix after the last `'\n'` into the
    FILE buffer when the line-buffered writer flushed the entire prefix. -/
structure LineRestGeometry (c : Call) (m : KernelData) : Prop where
  copy : Fwritex.CopyRoom c m (Fwritex.writePos c m) (lineAfter c) (lineLeft c).toNat
  buffer : Apart m (Fwritex.writePos c m) (lineLeft c).toNat (Fwritex.fp c) Musl.Stdio.fileBytes
  stack : ∀ i : Fwritex.Slot, Apart m (StackWords.slot c i) 8 (Fwritex.writePos c m) (lineLeft c).toNat

theorem LineRestGeometry.tail {c m} (g : LineRestGeometry c m) (entry : Fwritex.Entry c)
    (frame : Fwritex.ExitFrame c m) (view : Memory.space m = Memory.space c.mem) :
    Fwritex.TailRoom c m (lineAfter c) (Fwritex.writePos c m) (lineLeft c) := by
  have file := WriteRequest.fileAccessOfSpace entry.file view
  refine ⟨file, frame, g.copy, ?_, ?_⟩
  · intro i hi w hw
    simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Apart.of_space' view (entry.room.apart i 6 (by intro eq; subst i; contradiction))
    · exact g.stack i
    · exact Apart.of_space' view (entry.file.apartFrame (entry.apart i) 40 8 (by decide) (by decide))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Apart.of_space' view (entry.file.apartFrame (entry.apart 6) 40 8 (by decide) (by decide)).symm
    · exact (file.apartFrame g.buffer 40 8 (by decide) (by decide)).symm

/-- Preconditions for the line-buffered LF-splitting branch of `__fwritex` on v5
    stdout (`first = true` uses `__stdout_write`; `first = false` uses `__stdio_write`). -/
structure LineReady (a : DirectContext) extends Fwritex.Fitting a.caller where
  line : (Fwritex.lineMode a.caller (Fwritex.setup a.caller)).msb = false
  nonempty : Fwritex.lineCount a.caller ≠ 0
  ret : a.caller.Returnable
  direction : a.caller.args[22].get 1 = 0
  target : field (Fwritex.setup a.caller) (Fwritex.fp a.caller) 72 64 = link (Fwritex.writer a.first)
  current : a.caller.mem.current = some a.launch.tid
  callback : ∀ v inner, Fwritex.Registers a.caller v →
    Fwritex.LineChild a.caller (Fwritex.lineLength a.caller) v (Fwritex.setup a.caller) inner →
    if a.first then FirstProbe.Room (a.firstCtx inner)
    else WriterEntry (a.regularCtx inner)
  saved : ∀ v inner, Fwritex.Registers a.caller v →
    Fwritex.LineChild a.caller (Fwritex.lineLength a.caller) v (Fwritex.setup a.caller) inner →
    if a.first then
      ∀ probeBefore m deep, FirstProbe.Probed (a.firstCtx inner) probeBefore m →
        StdoutWrite.Child inner Syscalls.Errno.ENOTTY.result m deep →
        ∀ i : Fwritex.Slot, i.val ≤ 5 →
          ∀ r ∈ StdoutWrite.writes inner ++ WriteRequest.footprint deep,
            Apart inner.mem (StackWords.slot a.caller i) 8 r.1 r.2
    else
      ∀ i : Fwritex.Slot, i.val ≤ 5 →
        ∀ r ∈ WriteRequest.footprint inner,
          Apart inner.mem (StackWords.slot a.caller i) 8 r.1 r.2
  suffix : ∀ v inner mid rs, Fwritex.Registers a.caller v →
    Fwritex.LineChild a.caller (Fwritex.lineLength a.caller) v (Fwritex.setup a.caller) inner →
    (if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
     else pipeWriteSpec.post (a.regularCtx inner) mid rs) →
    word mid.values 0 = Fwritex.lineLength a.caller →
    LineRestGeometry a.caller mid.store

/-- Post-callback outcome of the `__fwritex` line-buffered suffix before physical
    return timer expiries. -/
inductive LineResult (c : Call) (mid native : Out) : Prop where
  | failed (zero : word mid.values 0 = 0) (out : word native.values 0 = 0) (memory : native.store = mid.store)
  | sent (amount : word mid.values 0 = Fwritex.lineLength c)
      (suffix : Fwritex.CopyPost c mid.store (lineAfter c) (Fwritex.writePos c mid.store) (lineLeft c) native)

theorem LineResult.amount {c mid native} (h : LineResult c mid native) :
    word native.values 0 = 0 ∨ word native.values 0 = Fwritex.count c := by
  cases h with
  | failed _ zero _ => exact .inl zero
  | sent _ copy => exact .inr copy.result

def LinePost (a : DirectContext) (o : Out) (rs : Log) : Prop :=
  a.caller.Returns o ∧ o.values[22] = a.caller.args[22] ∧
    (word o.values 0 = 0 ∨ word o.values 0 = Fwritex.count a.caller) ∧
    ∃ (v : Regs) (inner : Call) (mid native : Out),
      Fwritex.Registers a.caller v ∧ word v 3 = Fwritex.lineLength a.caller ∧
      Fwritex.LineChild a.caller (Fwritex.lineLength a.caller) v (Fwritex.setup a.caller) inner ∧
      (if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
       else pipeWriteSpec.post (a.regularCtx inner) mid rs) ∧
      LineResult a.caller mid native ∧
      o = { native with store := o.store } ∧
      TimersExpired native.store o.store

def lineSpec : CallsSpec true where
  Ctx := DirectContext
  size a := (Fwritex.count a.caller).toNat
  pre a v m := a.caller.Holds v m ∧ LineReady a
  post := LinePost

private theorem lineChildGuard {c n v m inner} (h : Fwritex.LineChild c n v m inner)
    (wr : Writable Img.code m (Fwritex.childSlot c) 8) : inner.ret = Fwritex.linePC := by
  unfold Call.ret
  rw [h.memory, h.stack]
  exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr

private theorem lineChildRetStep {c v n m inner o} (h : Fwritex.LineChild c n v m inner)
    (wr : Writable Img.code m (Fwritex.childSlot c) 8) (abi : inner.Returns o)
    (s : List (Frame KernelData)) :
    Thread.ret image (Fwritex.lineFrames s) o =
      .next (Fwritex.block 15 Fn.__fwritex.b15 o.values o.store s) := by
  have tag := abi.1.trans (congrArg (fun r : Ptr => some (⟨64, r⟩ : Value)) (lineChildGuard h wr))
  unfold Fwritex.lineFrames
  rw [Thread.ret_call, tag, ite_eq_left (by decide), Thread.enter_of_func Fwritex.lookup]
  rfl

private theorem lineChildResume {c v m n inner o} (h : Fwritex.LineChild c n v m inner)
    (r : Fwritex.Registers c v) (splitAt : word v 3 = n)
    (abi : inner.Returns o) (df : o.values[22] = inner.args[22]) :
    Fwritex.Registers c o.values ∧ word o.values 3 = n := by
  have k := h.saved.trans abi.2.2
  refine ⟨⟨?_, k.2.2.1.trans r.file, k.2.1.trans r.source, k.2.2.2.1.trans r.len,
    df.trans (h.df.trans r.df), k.2.2.2.2.2.1.trans r.high, k.2.2.2.2.2.2.trans r.ctrl⟩,
    k.1.trans splitAt⟩
  rw [abi.2.1, h.stack]; unfold Fwritex.childSlot StackWords.slot; dsimp; bv_omega

private theorem lineAfterWriter {a : DirectContext} {v inner mid rs}
    (h : LineReady a) (live : Fwritex.Registers a.caller v)
    (child : Fwritex.LineChild a.caller (Fwritex.lineLength a.caller) v (Fwritex.setup a.caller) inner)
    (body : if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
            else pipeWriteSpec.post (a.regularCtx inner) mid rs) :
    inner.Returns mid ∧ mid.values[22] = inner.args[22] ∧
      (word mid.values 0 = 0 ∨ word mid.values 0 = Fwritex.lineLength a.caller) ∧
      Fwritex.ExitFrame a.caller mid.store ∧
      Memory.space mid.store = Memory.space a.caller.mem := by
  have push := KeptBytes.store (Fwritex.setup a.caller) (Fwritex.childSlot a.caller) Fwritex.linePC
  have link : KeptBytes (Fwritex.setup a.caller) inner.mem [(Fwritex.childSlot a.caller, 8)] :=
    child.memory ▸ push
  have setupView := (Fwritex.setupFrame a.caller).space
  have frame0 := (h.entry.exitSetup h.ret).kept link (by
    intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' setupView (h.entry.room.apart i 6 (by intro eq; subst i; contradiction)))
  have cb := h.callback v inner live child
  have sv := h.saved v inner live child
  cases hf : a.first with
  | false =>
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at body cb sv
    have body' := body
    obtain ⟨_, _, _, _, _, _, wMid, _, wPost, _, eqMid, _, df⟩ := body'
    obtain ⟨_, _, _, _, _, _, bnd⟩ := writerBoundaryAtReturn body cb.scratch
    have rc : word mid.values 0 = 0 ∨ word mid.values 0 = Fwritex.lineLength a.caller := by
      have r := wPost.returned.result
      rw [eqMid]; dsimp only; rw [r]
      split
      · exact .inl rfl
      · exact .inr child.count
    refine ⟨bnd.abi, df, rc, ⟨?_, ?_, frame0.low⟩, bnd.space.trans (link.space.trans setupView)⟩
    · intro i hi; exact ⟨(frame0.read i hi).1, Accessible.of_space' bnd.space (frame0.read i hi).2⟩
    · intro i hi
      exact (bnd.saved (StackWords.slot a.caller i) 64 (frame0.read i hi).1 (sv i hi)).trans (frame0.saved i hi)
  | true =>
    simp only [hf, ↓reduceIte] at body cb sv
    have body' := body
    obtain ⟨abi, df, _, _, deep0, mid0, _, _, _, _, _, sub0, pPost0, rax0, _, _, _⟩ := body'
    obtain ⟨_, _, _, _, _, _, mid2, _, wPost2, _, eqMid0, _, _⟩ := pPost0
    have rc : word mid.values 0 = 0 ∨ word mid.values 0 = Fwritex.lineLength a.caller := by
      rw [rax0, eqMid0]; dsimp only; rw [wPost2.returned.result]
      split
      · exact .inl rfl
      · exact .inr (sub0.count.trans child.count)
    obtain ⟨probeBefore, m0, deep, _, _, _, _, probed, _, sub, _, _, bnd⟩ := FirstProbe.boundary cb body
    refine ⟨abi, df, rc, ⟨?_, ?_, frame0.low⟩, bnd.space.trans (link.space.trans setupView)⟩
    · intro i hi; exact ⟨(frame0.read i hi).1, Accessible.of_space' bnd.space (frame0.read i hi).2⟩
    · intro i hi
      exact (bnd.saved (StackWords.slot a.caller i) 64 (frame0.read i hi).1 (sv probeBefore m0 deep probed sub i hi)).trans (frame0.saved i hi)

private theorem lineReturnV5 {a : DirectContext} {v inner mid rs}
    (h : LineReady a) (r : Fwritex.Registers a.caller v) (idx : word v 3 = Fwritex.lineLength a.caller)
    (child : Fwritex.LineChild a.caller (Fwritex.lineLength a.caller) v (Fwritex.setup a.caller) inner)
    (body : if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
            else pipeWriteSpec.post (a.regularCtx inner) mid rs) :
    ∃ native, ExecWithin image (4 * (Fwritex.count a.caller).toNat + 32)
        (Fwritex.block 15 Fn.__fwritex.b15 mid.values mid.store) native ∧
      a.caller.Returns native ∧ native.values[22] = a.caller.args[22] ∧
      LineResult a.caller mid native := by
  obtain ⟨abi, midDf, amount, frame, view⟩ := lineAfterWriter h r child body
  obtain ⟨restore, cut⟩ := lineChildResume child r idx abi midDf
  obtain ⟨w, test, wr, rax, bx⟩ := Fwritex.lineTest restore []
  rw [cut] at test
  rcases amount with zero | sent
  · have lt' : (word mid.values 0).toNat < (Fwritex.lineLength a.caller).toNat := by
      rw [zero, lineNat]; exact Nat.pos_of_ne_zero h.nonempty
    rw [ite_eq_left lt'] at test
    obtain ⟨native, path, ret, val, store⟩ := Fwritex.finish frame wr.sp wr.high wr.ctrl
    have chain : ExecWithin image (4 * (Fwritex.count a.caller).toNat + 32)
        (Fwritex.block 15 Fn.__fwritex.b15 mid.values mid.store) native :=
      ((StepsLe.blockAt Fwritex.lookup test (by decide : max 1 (Fn.__fwritex.counts 15).length ≤ 2)).exec path).mono (by omega)
    have dfOut : native.values[22] = mid.values[22] :=
      Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Fwritex.lookup
        (b := 15) (body := Fn.__fwritex.b15 place___fwritex) rfl chain
    have dfAll : native.values[22] = a.caller.args[22] :=
      dfOut.trans (midDf.trans (child.df.trans r.df))
    exact ⟨native, chain, ret, dfAll, .failed zero (val.trans (rax.trans zero)) store⟩
  · rw [sent, ite_eq_right (Nat.lt_irrefl _)] at test
    have geom := h.suffix v inner mid rs r child body sent
    have tail := geom.tail h.entry frame view
    obtain ⟨x, go, dst, src, len, total, file, sp, df, high, ctrl⟩ :=
      Fwritex.suffix wr (bx.trans cut) tail.file []
    obtain ⟨native, path, post⟩ :=
      Fwritex.copyReturn tail (df ▸ h.direction) sp file total src dst len high ctrl
    have chain0 := ((StepsLe.blockAt Fwritex.lookup test (by decide : max 1 (Fn.__fwritex.counts 15).length ≤ 2)).trans
      (StepsLe.blockAt Fwritex.lookup go (by decide : max 1 (Fn.__fwritex.counts 16).length ≤ 5))).exec path
    have chain : ExecWithin image (4 * (Fwritex.count a.caller).toNat + 32)
        (Fwritex.block 15 Fn.__fwritex.b15 mid.values mid.store) native := by
      refine chain0.mono ?_
      unfold Memcpy.bound; rw [leftNat]; omega
    have dfOut : native.values[22] = mid.values[22] :=
      Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen Fwritex.lookup
        (b := 15) (body := Fn.__fwritex.b15 place___fwritex) rfl chain
    have dfAll : native.values[22] = a.caller.args[22] :=
      dfOut.trans (midDf.trans (child.df.trans r.df))
    exact ⟨native, chain, post.abi, dfAll, .sent sent post⟩

/-- Bounded timer-aware line-buffered `__fwritex`, supporting both first-use
    `__stdout_write` and regular `__stdio_write` on the pipe sink. -/
theorem lineBudget (lim : Nat) :
    CallsBudgetAt image "__fwritex" lineSpec lim (10 * lim + 180) := by
  rintro a _ _ sz ⟨⟨rfl, rfl⟩, h⟩ s
  obtain ⟨t, w, start, front, regs, _, idx⟩ := Fwritex.fittingEntry h.toFitting s
  rw [ite_eq_left ⟨h.line, h.nonempty⟩] at front
  have geometry := Fwritex.setupFrame a.caller
  have wr := geometry.writable (h.entry.room.write 6 (by decide))
  have accessible := WriteRequest.fileAccessOfSpace h.entry.file geometry.space
  obtain ⟨inner, child, call⟩ :=
    Fwritex.lineDispatch regs (idx h.line) accessible a.first h.target wr s
  have fr := geometry.trans (KeptBytes.store (Fwritex.setup a.caller) (Fwritex.childSlot a.caller) Fwritex.linePC)
  obtain ⟨_, storeEq⟩ := fr.eq
  have inputEq := child.memory.trans storeEq
  change (Fwritex.count a.caller).toNat ≤ lim at sz
  cases hf : a.first with
  | false =>
    have ready : WriterEntry (a.regularCtx inner) := by
      have cb := h.callback w inner regs child; simpa [hf] using cb
    obtain ⟨u, entered, run⟩ := pipeWriteBudget 0 (a.regularCtx inner) inner.args inner.mem
      (Nat.le_refl 0) ⟨⟨rfl, rfl⟩, ready⟩ (Fwritex.lineFrames s)
    have ent' : Thread.enterFn image (Fwritex.writer a.first) inner.args inner.mem (Fwritex.lineFrames s) = some u := by
      simpa [Fwritex.writer, hf] using entered
    rw [ent'] at call
    have route := front.trans (StepsLe.blockAt Fwritex.lookup call (by decide : max 1 (Fn.__fwritex.counts 14).length ≤ 4))
    obtain ⟨j, cap, path⟩ := route
    refine ⟨t, start, ?_⟩
    intro K L tid cur only α obs acc
    have nested : CallsTaskEntry inner.mem tid :=
      (show CallsTaskEntry a.caller.mem tid from ⟨cur, only⟩).of_tasks (by rw [inputEq]) (by rw [inputEq])
    have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr ent')
    have tail : CallsSegment L tid obs (CallsEnd (K := K) image lineSpec a s tid obs acc)
        (71 + (4 * (Fwritex.count a.caller).toNat + 32 + 1)) acc u := by
      apply Calls.resumeOrStop (b := 4 * (Fwritex.count a.caller).toNat + 32)
        (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
      · intro mid rs post _
        have post' : if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
            else pipeWriteSpec.post (a.regularCtx inner) mid rs := by simpa [hf] using post
        have abiIn : inner.Returns mid := (lineAfterWriter h regs child post').1
        obtain ⟨native, exec, retNative, dfNative, res⟩ :=
          lineReturnV5 h regs (idx h.line) child post'
        refine ⟨_, lineChildRetStep child wr abiIn s, ?_⟩
        apply CallReturn.segmentReturning exec rfl s (fun loc => loc "__fwritex" _ 15 _ Fwritex.lookup rfl)
        intro u' k elapsed ret
        exact CallsEnd.of_returnThread ret
          ⟨retNative, dfNative, res.amount, w, inner, mid, native, regs, idx h.line, child,
           post', res, rfl, elapsed⟩ rfl
      · intro _ _ _ impossible; exact impossible.elim
      · intro _ _ _ impossible; exact impossible.elim
    change j ≤ 6 * (Fwritex.count a.caller).toNat + 48 + 4 at cap
    exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono (by omega)
  | true =>
    have ready : FirstProbe.Room (a.firstCtx inner) := by
      have cb := h.callback w inner regs child; simpa [hf] using cb
    obtain ⟨u, entered, run⟩ := FirstProbe.budget 0 (a.firstCtx inner) inner.args inner.mem
      (Nat.le_refl 0) ⟨⟨rfl, rfl⟩, ready⟩ (Fwritex.lineFrames s)
    have ent' : Thread.enterFn image (Fwritex.writer a.first) inner.args inner.mem (Fwritex.lineFrames s) = some u := by
      simpa [Fwritex.writer, hf] using entered
    rw [ent'] at call
    have route := front.trans (StepsLe.blockAt Fwritex.lookup call (by decide : max 1 (Fn.__fwritex.counts 14).length ≤ 4))
    obtain ⟨j, cap, path⟩ := route
    refine ⟨t, start, ?_⟩
    intro K L tid cur only α obs acc
    have nested : CallsTaskEntry inner.mem tid :=
      (show CallsTaskEntry a.caller.mem tid from ⟨cur, only⟩).of_tasks (by rw [inputEq]) (by rw [inputEq])
    have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr ent')
    have tail : CallsSegment L tid obs (CallsEnd (K := K) image lineSpec a s tid obs acc)
        (95 + (4 * (Fwritex.count a.caller).toNat + 32 + 1)) acc u := by
      apply Calls.resumeOrStop (b := 4 * (Fwritex.count a.caller).toNat + 32)
        (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
      · intro mid rs post _
        have post' : if a.first then FirstProbe.spec.post (a.firstCtx inner) mid rs
            else pipeWriteSpec.post (a.regularCtx inner) mid rs := by simpa [hf] using post
        have abiIn : inner.Returns mid := (lineAfterWriter h regs child post').1
        obtain ⟨native, exec, retNative, dfNative, res⟩ :=
          lineReturnV5 h regs (idx h.line) child post'
        refine ⟨_, lineChildRetStep child wr abiIn s, ?_⟩
        apply CallReturn.segmentReturning exec rfl s (fun loc => loc "__fwritex" _ 15 _ Fwritex.lookup rfl)
        intro u' k elapsed ret
        exact CallsEnd.of_returnThread ret
          ⟨retNative, dfNative, res.amount, w, inner, mid, native, regs, idx h.line, child,
           post', res, rfl, elapsed⟩ rfl
      · intro _ _ _ impossible; exact impossible.elim
      · intro _ _ _ impossible; exact impossible.elim
    change j ≤ 6 * (Fwritex.count a.caller).toNat + 48 + 4 at cap
    exact (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono (by omega)

theorem lineContract : SatisfiesCalls image "__fwritex" lineSpec :=
  fun lim => ⟨_, lineBudget lim⟩

theorem lineHistory {a o rs} (post : LinePost a o rs) : ∀ r ∈ rs, replyRule r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, body, _, _, _⟩ := post
  cases hf : a.first
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at body
    exact writerHistory body
  · simp only [hf, ↓reduceIte] at body
    exact FirstProbe.history body

/-- Unified timer-aware `__fwritex` specification covering ALL stdout paths:
    - `.inl (.inl c)` fitting buffered write (`pureFileWithTimers Fwritex.fittingSpec`),
    - `.inl (.inr d)` direct overflow (`directSpec`),
    - `.inr d` line-buffered LF split (`lineSpec`). -/
def stdoutWriterSpecFull : CallsSpec true where
  Ctx := Sum (Sum Call DirectContext) DirectContext
  size
    | .inl a => stdoutWriterSpec.size a
    | .inr a => lineSpec.size a
  pre
    | .inl a, v, m => stdoutWriterSpec.pre a v m
    | .inr a, v, m => lineSpec.pre a v m
  post
    | .inl a, o, rs => stdoutWriterSpec.post a o rs
    | .inr a, o, rs => lineSpec.post a o rs

theorem stdoutWriterBudgetFull (limit : Nat) :
    CallsBudgetAt image "__fwritex" stdoutWriterSpecFull limit (10 * limit + 180) := by
  intro a v m size pre s
  cases a with
  | inl b =>
    obtain ⟨t, ent, body⟩ := stdoutWriterBudget limit b v m size pre s
    refine ⟨t, ent, ?_⟩
    intro K L tid cur only α obs acc
    apply CallsSegment.mono (n := max (10 * limit + 73) 150) _ (by omega)
    apply Calls.mapEnd (body K L tid cur only α obs acc)
    intro observed z endpoint
    rcases endpoint with ((⟨F, o, rs, found, last, stack, what, post, log⟩ | ⟨_, _, impossible, _⟩) | ⟨_, _, impossible, _⟩)
    · exact CallsEnd.of_returnThread ⟨F, found, last, stack, what⟩ post log
    · exact impossible.elim
    · exact impossible.elim
  | inr d =>
    obtain ⟨t, ent, body⟩ := lineBudget limit d v m size pre s
    refine ⟨t, ent, ?_⟩
    intro K L tid cur only α obs acc
    apply Calls.mapEnd (body K L tid cur only α obs acc)
    intro observed z endpoint
    rcases endpoint with ((⟨F, o, rs, found, last, stack, what, post, log⟩ | ⟨_, _, impossible, _⟩) | ⟨_, _, impossible, _⟩)
    · exact CallsEnd.of_returnThread ⟨F, found, last, stack, what⟩ post log
    · exact impossible.elim
    · exact impossible.elim

theorem stdoutWriterContractFull : SatisfiesCalls image "__fwritex" stdoutWriterSpecFull :=
  fun limit => ⟨_, stdoutWriterBudgetFull limit⟩

theorem stdoutWriterHistoryFull {a o rs} (post : stdoutWriterSpecFull.post a o rs) :
    ∀ r ∈ rs, replyRule r := by
  cases a with
  | inl b => exact stdoutWriterHistory post
  | inr d => exact lineHistory post

end ProvableZdr.Llama2c.ChatLoop.Output.Fwritex
