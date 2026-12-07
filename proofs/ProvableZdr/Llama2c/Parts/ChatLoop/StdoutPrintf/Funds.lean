import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf.Line
import ProvableZdr.Llama2c.ChatLoop.PiecePrintf

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio Parts.Chat Parts.Chat.NativePrompt
open Img Output Output.Fwritex

/-- The musl stderr FILE has a zero-capacity buffer. Its two Musl.Stdio.pending-byte
    pointers coincide in both the unopened and oriented states. -/
theorem stderrEmpty {m} (rep : FileRep m stderr .stderr) : Musl.Stdio.pending m stderr = 0 := by
  unfold Musl.Stdio.pending
  rcases rep.writeBounds with ⟨base, pos, _⟩ | ⟨lo, _, mid, hi⟩
  · rw [base, pos]; rfl
  · change _ ≤ _ + 0 at hi
    omega

private abbrev errCell (off : Nat) : Ptr := stderr + BitVec.ofNat 64 off

private theorem errStatic {off} (h : off ∈ [40, 56]) : (errCell off).toNat + 8 ≤ 0x419000 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

private theorem depthAdd (base : Ptr) (d n : Nat) :
    base - BitVec.ofNat 64 d - BitVec.ofNat 64 n = base - BitVec.ofNat 64 (d+n) := by
  rw [BitVec.ofNat_add]; bv_omega

/-- Geometry used at each emitting site, including a first-use probe's nested
    writer. Only the stack window and the empty stderr window are needed in
    addition to the queued-byte bound already present in WriterEntry. -/
structure WriterWindow (entry : KernelState) (c : Call) (d : Nat) : Prop where
  stack : Llama2c.Calls.Window c.mem (mainBase entry + 968) 32712 56
  low : 0x419000 ≤ (mainBase entry + 968).toNat - 32712
  rsp : c.rsp = mainBase entry + 968 - BitVec.ofNat 64 d
  empty : Musl.Stdio.pending c.mem stderr = 0

theorem WriterWindow.ofEntry {entry l H c d} (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] {l.initial with external := c.mem})
    (rsp : c.rsp = mainBase entry + 968 - BitVec.ofNat 64 d) : WriterWindow entry c d :=
  ⟨p.window, p.layout.stackBase, rsp, stderrEmpty stdio.staticErr⟩

private theorem WriterWindow.stackApart {entry c d} (w : WriterWindow entry c d)
    {off n k bytes} (static : (errCell off).toNat + 8 ≤ 0x419000)
    (depth : d + k ≤ 32712) (fits : bytes ≤ d + k)
    (ptr : n = c.rsp - BitVec.ofNat 64 k) : Apart c.mem (errCell off) 8 n bytes := by
  have bound := w.stack.high
  have floor := w.low
  have addr : n.toNat = (mainBase entry + 968).toNat - (d+k) := by
    rw [ptr, w.rsp, depthAdd]; exact w.stack.at_ depth
  exact w.stack.injective.apart (Nat.le_trans static (by decide)) (by omega)
    (.inl (by change (errCell off).toNat + 8 ≤ n.toNat; omega))

private theorem WriterWindow.stdoutApart {entry c d} (w : WriterWindow entry c d)
    {off r} (h : off ∈ [40, 56]) (hr : Within r (stdout, fileBytes)) :
    Apart c.mem (errCell off) 8 r.1 r.2 := by
  have inside : Within (errCell off, 8) (stderr, fileBytes) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> (unfold Within; decide)
  exact w.stack.injective.apart (Nat.le_trans (errStatic h) (by decide)) (Nat.le_trans hr.2 (by decide))
    (NumDisjoint.within inside hr (by unfold NumDisjoint; decide))

private theorem currentAndPipes {m k} (time : TimersExpired m k) :
    k.current = m.current ∧ k.pipes = m.pipes := by
  induction time with
  | refl => exact ⟨rfl, rfl⟩
  | expire _ _ _ _ _ ih => exact ih

theorem creditOfWindow {l entry c d sp} (w : WriterWindow entry c d)
    (lo : 8 ≤ d) (hi : d + 112 ≤ 32712)
    (ready : PipeWrite.WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩) : CallbackCredit l c := by
  intro prior k time phase
  obtain ⟨q, found, _, bound⟩ := ready.pipe.sink.queue
  obtain ⟨_, written⟩ := (WriteRequest.frame c).eq
  have tc : prior.current = (WriteRequest.prepared c).current ∧ prior.pipes = (WriteRequest.prepared c).pipes := by
    exact currentAndPipes time
  have memory := phase.memory (tc.1.trans (written ▸ ready.current))
  have load (off : Nat) (h : off ∈ [40, 56]) : field k stderr off 64 = field c.mem stderr off 64 := by
    unfold field
    rw [Musl.memLoad_of_memory (memory.1.trans time.memory.1) (memory.2.trans time.memory.2.1)]
    apply (WriteRequest.frame c).load (Nat.le_trans (errStatic h) (by decide))
    intro r hr
    obtain ⟨⟨i,v⟩, _, rfl⟩ := List.mem_map.mp hr
    have index := i.isLt
    exact w.stackApart (errStatic h) (k := 8*i.val) (by omega) (by omega) rfl
  have empty : stderrPending {l.initial with external := k} = 0 := by
    change (field k stderr 40 64).toNat - (field k stderr 56 64).toNat = 0
    rw [load 40 (by decide), load 56 (by decide)]
    exact w.empty
  have pipes : k.pipes = c.mem.pipes := by
    obtain ⟨_, _, _, _, _, rfl⟩ := phase
    exact tc.2.trans (by rw [written])
  have found' : k.pipe? l.ports.sink = some q := by simpa only [KernelData.pipe?, pipes] using found
  simpa [empty, Spec.Llama2c.pipeBytes, found', Pipe.queued] using bound

private theorem WriterWindow.probe {entry a d} {before m child} (w : WriterWindow entry a.caller d)
    (lo : 8 ≤ d) (hi : d+32 ≤ 32712) (file : word a.caller.args 7 = stdout)
    (io : FirstProbe.Probed a before m) (ch : StdoutWrite.Child a.caller Syscalls.Errno.ENOTTY.result m child) :
    WriterWindow entry child (d+32) := by
  have pref := io.prefix ch
  have cell (off : Nat) (h : off ∈ [40, 56]) :
      field child.mem stderr off 64 = field a.caller.mem stderr off 64 := by
    apply pref.load _ _ (Nat.le_trans (errStatic h) (by decide))
    intro r hr
    simp only [StdoutWrite.writes, file, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact w.stdoutApart h (by unfold Within; decide)
    · exact w.stackApart (errStatic h) (k := 16) (by omega) (by omega) rfl
    · exact w.stdoutApart h (by unfold Within; decide)
    · exact w.stackApart (errStatic h) (k := 32) hi (by omega) rfl
  refine ⟨w.stack.of_space pref.space, w.low, ?_, ?_⟩
  · rw [ch.stack, w.rsp]; exact depthAdd _ d 32
  · unfold Musl.Stdio.pending; rw [cell 40 (by decide), cell 56 (by decide)]; exact w.empty

theorem fundsOfWindow {entry a inner d} (w : WriterWindow entry inner d)
    (lo : 8 ≤ d) (hi : d + 144 ≤ 32712) (file : word inner.args 7 = stdout)
    (ready : if a.first then FirstProbe.Room (a.firstCtx inner) else PipeWrite.WriterEntry (a.regularCtx inner)) :
    CallbackFunds a inner := by
  unfold CallbackFunds
  split <;> rename_i hf
  · rw [ite_eq_left hf] at ready
    constructor
    · have ptr : inner.rsp - 16 = mainBase entry + 968 - BitVec.ofNat 64 (d+16) := by
        rw [w.rsp]; exact depthAdd _ d 16
      rw [ptr]; exact w.stack.writeAt (by omega) (by omega)
    · intro before m child io ch
      exact creditOfWindow (w.probe lo (by omega) file io ch) (by omega) (by omega)
        (ready.child before m io child ch).1
  · rw [ite_eq_right hf] at ready
    exact creditOfWindow w lo (by omega) ready


private theorem WriterWindow.setupCell {entry c d} (w : WriterWindow entry c d)
    (lo : 8 ≤ d) (hi : d+48 ≤ 32712) (file : Fwritex.fp c = stdout)
    {off} (h : off ∈ [40,56]) :
    field (Fwritex.setup c) stderr off 64 = field c.mem stderr off 64 := by
  apply (Fwritex.setupFrame c).load (Nat.le_trans (errStatic h) (by decide))
  intro r hr
  rcases List.mem_append.mp hr with spills | mode
  · obtain ⟨⟨i,v⟩, _, rfl⟩ := List.mem_map.mp spills
    have idx := i.isLt
    exact w.stackApart (errStatic h) (k := 8*i.val) (by omega) (by omega) rfl
  · split at mode
    · simp only [Fwritex.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at mode
      rcases mode with rfl | stream
      · exact w.stackApart (errStatic h) (k := 48) hi (by omega) rfl
      · apply w.stdoutApart h
        rcases stream with rfl | rfl | rfl | rfl | rfl <;> (rw [file]; unfold Within; decide)
    · cases mode

/-- Retain the window through the core frame and the literal CALL's stores. -/
theorem WriterWindow.literal {entry c m d v p f n bs} (w : WriterWindow entry c 4000)
    (setup : KeptBytes c.mem m [(Musl.Fmt.Print.coreBase c,328)])
    (site : Musl.Fmt.Print.LiteralSite v m (Musl.Fmt.Print.coreBase c) p f n bs d) :
    WriterWindow entry d 4336 := by
  have geom := setup.trans site.footprint
  have eq : d.rsp = c.rsp - 336 := by rw [site.sp]; unfold Musl.Fmt.Print.coreBase; bv_omega
  have cell (off : Nat) (h : off ∈ [40,56]) : field d.mem stderr off 64 = field c.mem stderr off 64 := by
    apply geom.load (Nat.le_trans (errStatic h) (by decide))
    intro r hr
    simp only [Musl.Fmt.Print.parserWrites, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact w.stackApart (errStatic h) (k := 328) (by decide) (by decide : 328 ≤ 4000 + 328) rfl
    · exact w.stackApart (errStatic h) (k := 328) (by decide) (by decide : 328 ≤ 4000 + 328) rfl
    · exact w.stackApart (errStatic h) (k := 336) (by decide) (by decide : 8 ≤ 4000 + 336) (by unfold Musl.Fmt.Print.coreBase; bv_omega)
  refine ⟨w.stack.of_space geom.space, w.low, ?_, ?_⟩
  · rw [eq, w.rsp]; bv_omega
  · unfold Musl.Stdio.pending; rw [cell 40 (by decide), cell 56 (by decide)]; exact w.empty

theorem WriterWindow.tailChild {entry c d inner} (w : WriterWindow entry c d)
    (lo : 8 ≤ d) (hi : d+48 ≤ 32712) (file : Fwritex.fp c = stdout)
    (child : Fwritex.TailChild c inner (Fwritex.setup c)) : WriterWindow entry inner d := by
  refine ⟨w.stack.of_space (child.memory ▸ (Fwritex.setupFrame c).space), w.low, child.stack.trans w.rsp, ?_⟩
  rw [child.memory]; unfold Musl.Stdio.pending
  rw [w.setupCell lo hi file (by decide : 40 ∈ [40,56]), w.setupCell lo hi file (by decide : 56 ∈ [40,56])]
  exact w.empty

theorem WriterWindow.lineChild {entry c d inner v n} (w : WriterWindow entry c d)
    (lo : 8 ≤ d) (hi : d+48 ≤ 32712) (file : Fwritex.fp c = stdout)
    (child : Fwritex.LineChild c n v (Fwritex.setup c) inner) : WriterWindow entry inner (d+48) := by
  have link := KeptBytes.store (Fwritex.setup c) (Fwritex.childSlot c) Fwritex.linePC
  rw [← child.memory] at link
  have view := (Fwritex.setupFrame c).space
  have cell (off : Nat) (h : off ∈ [40,56]) :
      field inner.mem stderr off 64 = field c.mem stderr off 64 := by
    apply Eq.trans _ (w.setupCell lo hi file h)
    apply link.load (Nat.le_trans (errStatic h) (by decide))
    intro r hr; obtain rfl := List.mem_singleton.mp hr
    exact Apart.of_space' view (w.stackApart (errStatic h) (k := 48) hi (by omega) rfl)
  refine ⟨w.stack.of_space (link.space.trans view), w.low, ?_, ?_⟩
  · rw [child.stack]; unfold Fwritex.childSlot StackWords.slot; rw [w.rsp]; exact depthAdd _ d 48
  · unfold Musl.Stdio.pending; rw [cell 40 (by decide), cell 56 (by decide)]; exact w.empty

/-- Both empty writers in a %s conversion select the fitting branch.
    Neither their FILE bookkeeping nor the timers at RET consume stderr room. -/
theorem emptyPieceContext {l sp limit c} (zero : Fwritex.count c = 0) :
    (stdoutWriterChoiceFull l sp limit).context .direct c = .inl (.inl c) := by
  have lf : Fwritex.lineCount c = 0 := by unfold Fwritex.lineCount; rw [zero]; rfl
  simp [stdoutWriterChoiceFull, zero, lf] <;> rfl

theorem WriterWindow.emptyReturn {entry c d l sp limit o rs} (w : WriterWindow entry c d)
    (lo : 8 ≤ d) (hi : d + 48 ≤ 32712) (file : Fwritex.fp c = stdout)
    (zero : Fwritex.count c = 0)
    (post : stdoutWriterSpecFull.post ((stdoutWriterChoiceFull l sp limit).context .direct c) o rs) :
    rs = [] ∧ WriterWindow entry {c with mem := o.store} d := by
  rw [emptyPieceContext zero] at post
  obtain ⟨log, _, native, hp, _, time⟩ := post
  change Fwritex.FittingPost c native at hp
  have cell (off : Nat) (h : off ∈ [40,56]) : field o.store stderr off 64 = field c.mem stderr off 64 := by
    unfold field
    rw [Musl.memLoad_of_memory time.memory.1 time.memory.2.1]
    apply Eq.trans _ (w.setupCell lo hi file h)
    apply hp.copy.frame.load (Nat.le_trans (errStatic h) (by decide))
    intro r hr
    simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    apply Apart.of_space' (Fwritex.setupFrame c).space
    rcases hr with rfl | rfl | rfl
    · exact w.stackApart (errStatic h) (k := 48) hi (by omega) rfl
    · intro i _ j hj; rw [zero] at hj; exact (Nat.not_lt_zero j hj).elim
    · apply w.stdoutApart h; rw [file]; unfold Within; decide
  refine ⟨log, w.stack.of_space ((congrArg (·.getD {}) time.memory.1).trans hp.frame.space), w.low, w.rsp, ?_⟩
  change Musl.Stdio.pending o.store stderr = 0
  unfold Musl.Stdio.pending
  rw [cell 40 (by decide), cell 56 (by decide)]
  exact w.empty

theorem WriterWindow.afterStores {entry c d child d' writes} (w : WriterWindow entry c d)
    (frame : KeptBytes c.mem child.mem writes)
    (foot : ∀ r ∈ writes, ∃ k : Nat, k ≤ 32712 ∧ r.2 ≤ k ∧ r.1 = mainBase entry + 968 - BitVec.ofNat 64 k)
    (rsp : child.rsp = mainBase entry + 968 - BitVec.ofNat 64 d') : WriterWindow entry child d' := by
  have cell (off : Nat) (h : off ∈ [40,56]) : field child.mem stderr off 64 = field c.mem stderr off 64 := by
    apply frame.load (Nat.le_trans (errStatic h) (by decide))
    intro r hr
    obtain ⟨k, bounded, size, addr⟩ := foot r hr
    have nat : r.1.toNat = (mainBase entry + 968).toNat - k := by rw [addr]; exact w.stack.at_ bounded
    have floor := w.low
    have top := w.stack.high
    have low := w.stack.low
    have small := errStatic h
    exact w.stack.injective.apart (Nat.le_trans small (by decide)) (by omega)
      (.inl (by change (errCell off).toNat + 8 ≤ r.1.toNat; omega))
  refine ⟨w.stack.of_space frame.space, w.low, rsp, ?_⟩
  unfold Musl.Stdio.pending
  rw [cell 40 (by decide), cell 56 (by decide)]
  exact w.empty

theorem directAtWindow {a : DirectContext} {ds J entry d}
    (pure : PureTransport a.launch ds) (writeBody : Writer a.launch ds) (probeBody : Probe a.launch ds)
    (ready : DirectReady a) (file : Fwritex.fp a.caller = stdout)
    (w : WriterWindow entry a.caller d) (lo : 8 ≤ d) (hi : d+144 ≤ 32712) :
    WriteActionRunner a.launch ds J a.caller "__fwritex" (DirectPost a) (ReturnGuard a.caller) := by
  apply directRunner pure writeBody probeBody ready file
  intro inner child
  exact fundsOfWindow (w.tailChild lo (by omega) file child) lo hi (child.file.trans file) (ready.callback inner child)

theorem lineAtWindow {a : DirectContext} {ds J entry d}
    (pure : PureTransport a.launch ds) (writeBody : Writer a.launch ds) (probeBody : Probe a.launch ds)
    (ready : LineReady a) (file : Fwritex.fp a.caller = stdout)
    (w : WriterWindow entry a.caller d) (lo : 8 ≤ d) (hi : d+192 ≤ 32712) :
    WriteActionRunner a.launch ds J a.caller "__fwritex" (LinePost a) := by
  apply lineRunner pure writeBody probeBody ready file
  intro v inner regs child
  exact fundsOfWindow (w.lineChild lo (by omega) file child) (by omega) (by omega)
    (child.file.trans file) (ready.callback v inner regs child)

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutPrintf
