import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output
import ProvableZdr.Llama2c.ChatLoop.Output.PureFileTimers

namespace ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.ChatLoop Llama2c.Calls
open Parts.Chat Parts.Chat.NativePrompt
set_option maxRecDepth 8192

theorem bv_sub_add_lp (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega

private theorem pipeFrame_of_kept {l m m' W} (fr : KeptBytes m m' W)
    (h : PipeFrame l { l.initial with external := m }) :
    PipeFrame l { l.initial with external := m' } := by
  obtain ⟨_, rfl⟩ := fr.eq
  exact ⟨h.stdin, h.stdout, h.stderr, h.identities, h.source, h.closed, h.sink, h.reader⟩

private theorem fileSystem_afterTimers {m k : KernelData} (el : TimersExpired m k) :
    k.fileSystem = m.fileSystem := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem memByte_afterTimers {m k : KernelData} (el : TimersExpired m k)
    (x : Ptr) (hx : x.toNat < Memory.userLimit) :
    memByte k x = memByte m x := by
  rw [memByte_kernel _ _ hx, memByte_kernel _ _ hx]
  have hs : Memory.space k = Memory.space m := by simp [Memory.space, el.memory.1]
  rw [hs, el.memory.2.1]

private theorem stdoutBytesKept_afterTimers {entry sp m k1 k2}
    (h : StdoutBytesKept entry sp m k1) (el : TimersExpired k1 k2) :
    StdoutBytesKept entry sp m k2 :=
  fun x hx h1 h2 h3 h4 => (memByte_afterTimers el x hx).trans (h x hx h1 h2 h3 h4)

private theorem taskEntry_of_kept_lp {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact h.of_tasks (by rw [eq]) (by rw [eq])

private theorem taskEntry_afterTimers_lp {m k : KernelData} {tid : Tid}
    (el : TimersExpired m k) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid :=
  h.of_tasks el.memory.2.2.1 el.memory.2.2.2

private theorem stdout_pending_advance_spent {l : Launch} {m k : KernelData} {W : List Range}
    (inj : AllInjective m) (fr : KeptBytes m k W)
    (hOut : ∀ w ∈ W, StdoutWriteRange w)
    (hPend : Musl.Stdio.pending k stdout = Musl.Stdio.pending m stdout + 1) :
    Loop.pipeSpent l k = Loop.pipeSpent l m + 1 := by
  obtain ⟨_, eq⟩ := fr.eq
  have hSink : k.pipe? l.ports.sink = m.pipe? l.ports.sink := by simp [KernelData.pipe?, eq]
  have hErrField (off : Nat) (ho : off = 40 ∨ off = 56) :
      field k stderr off 64 = field m stderr off 64 := by
    have hBound : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by
      rcases ho with rfl | rfl <;> decide
    have hDisjOut : NumDisjoint (stderr + BitVec.ofNat 64 off, 8) (stdout, Musl.Stdio.fileBytes) := by
      rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)
    have hDisjBuf : NumDisjoint (stderr + BitVec.ofNat 64 off, 8) (0x417c00, 1032) := by
      rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)
    have hDisjErr : NumDisjoint (stderr + BitVec.ofNat 64 off, 8) (0x4180ac, 4) := by
      rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)
    apply fr.load (Nat.le_trans hBound (by decide))
    intro w hw
    rcases hOut w hw with hSt | hO | hB | hE
    · exact inj.apart (Nat.le_trans hBound (by decide)) hSt.2 (.inl (Nat.le_trans hBound hSt.1))
    · exact inj.apart (Nat.le_trans hBound (by decide)) (Nat.le_trans hO.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hO hDisjOut)
    · exact inj.apart (Nat.le_trans hBound (by decide)) (Nat.le_trans hB.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hB hDisjBuf)
    · exact inj.apart (Nat.le_trans hBound (by decide)) (Nat.le_trans hE.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hE hDisjErr)
  have hErrPend : Musl.Stdio.pending k stderr = Musl.Stdio.pending m stderr := by
    unfold Musl.Stdio.pending; rw [hErrField 40 (.inl rfl), hErrField 56 (.inr rfl)]
  unfold Loop.pipeSpent pipeWritten stdoutPending stderrPending filePending
  simp only [Spec.Llama2c.pipeBytes, hSink]
  change _ + Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    _ + Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr + 1
  rw [hPend, hErrPend]; omega

private theorem pipeInputWindow_of_stdoutWrites {l : Launch} {entry : KernelState} {m k : KernelData}
    {W : List Range} {rem : List UInt8}
    (p : ChatPersistent l entry m) (hInRep : FileRep m stdin .stdin)
    (hInput : PipeInputWindow l { l.initial with external := m } rem)
    (fr : KeptBytes m k W)
    (hOut : ∀ w ∈ W, StdoutWriteRange w) :
    PipeInputWindow l { l.initial with external := k } rem := by
  obtain ⟨_, eq⟩ := fr.eq
  have hSource : k.pipe? l.ports.source = m.pipe? l.ports.source := by simp [KernelData.pipe?, eq]
  have hRangeApart {a : Ptr} {n : Nat}
      (hLow : a.toNat + n ≤ 0x419000)
      (hO : NumDisjoint (a, n) (stdout, Musl.Stdio.fileBytes))
      (hB : NumDisjoint (a, n) (0x417c00, 1032))
      (hE : NumDisjoint (a, n) (0x4180ac, 4)) :
      ∀ w ∈ W, Apart m a n w.1 w.2 := by
    intro w hw
    rcases hOut w hw with hSt | hOw | hBw | hEw
    · exact p.window.injective.apart (Nat.le_trans hLow (by decide)) hSt.2 (.inl (Nat.le_trans hLow hSt.1))
    · exact p.window.injective.apart (Nat.le_trans hLow (by decide)) (Nat.le_trans hOw.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hOw hO)
    · exact p.window.injective.apart (Nat.le_trans hLow (by decide)) (Nat.le_trans hBw.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hBw hB)
    · exact p.window.injective.apart (Nat.le_trans hLow (by decide)) (Nat.le_trans hEw.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hEw hE)
  have hIn8 : field k stdin 8 64 = field m stdin 8 64 :=
    fr.load (by decide) (hRangeApart (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide))
  have hIn16 : field k stdin 16 64 = field m stdin 16 64 :=
    fr.load (by decide) (hRangeApart (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide))
  obtain ⟨buf, hBuf, hEq⟩ := hInput
  have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + buf.length := hBuf.extent
  have hUL : 0x417be8 ≤ Memory.userLimit := by decide
  refine ⟨buf, ⟨by change (field k stdin 16 64).toNat = (field k stdin 8 64).toNat + buf.length; rw [hIn8, hIn16]; exact hExt,
    fun hne => by change Readable k (field k stdin 8 64) buf.length; rw [hIn8]; exact fr.readable (hBuf.readable hne),
    fun i hi => by
      change memLoad k (field k stdin 8 64 + BitVec.ofNat 64 i) 8 = buf[i].toBitVec
      rw [hIn8]
      have hBufA : (FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by unfold FileKind.buffer; decide
      have hCap : FileKind.stdin.capacity = 1024 := rfl
      have hByteBounds : 0x4177e8 ≤ (field m stdin 8 64 + BitVec.ofNat 64 i).toNat ∧
          (field m stdin 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ 0x417be8 := by
        rcases hInRep.readBounds with ⟨h8, h16⟩ | ⟨hLo, _, hHi⟩
        · rw [h8, h16] at hExt; omega
        · rw [hBufA] at hLo; rw [hBufA, hCap] at hHi
          have hEnd : (field m stdin 8 64).toNat + buf.length ≤ 0x417be8 := by omega
          have hA := toNat_add_ofNat (a := field m stdin 8 64) (n := buf.length) (by omega) hi
          rw [hA]; omega
      have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x4177e8 := by decide
      have hC00Lo : (0x417be8 : Nat) ≤ (0x417c00 : Ptr).toNat := by decide
      have hErrLo : (0x417be8 : Nat) ≤ (0x4180ac : Ptr).toNat := by decide
      have hByteEq : memLoad k (field m stdin 8 64 + BitVec.ofNat 64 i) 8 =
          memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 :=
        fr.load (by omega) (hRangeApart (by omega)
          (.inr (by dsimp only; omega))
          (.inl (by dsimp only; omega))
          (.inl (by dsimp only; omega)))
      exact hByteEq.trans (hBuf.bytes i hi)⟩,
    by simpa only [Spec.Llama2c.pipeBytes, hSource] using hEq⟩

private theorem chatInput_of_stdoutWrites {l : Launch} {entry : KernelState} {m k : KernelData}
    {W : List Range} {phase}
    (p : ChatPersistent l entry m) (hInRep : FileRep m stdin .stdin)
    (hInput : ChatInputAt l { l.initial with external := m } phase)
    (fr : KeptBytes m k W)
    (hOut : ∀ w ∈ W, StdoutWriteRange w) :
    ChatInputAt l { l.initial with external := k } phase :=
  pipeInputWindow_of_stdoutWrites p hInRep hInput fr hOut

private theorem stdinWindow_of_stdoutWrites {l : Launch} {entry : KernelState} {m k : KernelData}
    {W : List Range}
    (p : ChatPersistent l entry m) (hInRep : FileRep m stdin .stdin)
    (hInput : StdinWindow l { l.initial with external := m })
    (fr : KeptBytes m k W)
    (hOut : ∀ w ∈ W, StdoutWriteRange w) :
    StdinWindow l { l.initial with external := k } := by
  obtain ⟨n, hn⟩ := hInput
  exact ⟨n, pipeInputWindow_of_stdoutWrites p hInRep hn fr hOut⟩

private theorem stdoutWriteRange_of_bufByte {args m} {rep : FileRep m stdout .stdout}
    (hNe : Putchar.pos ⟨args, m⟩ ≠ Putchar.last ⟨args, m⟩) :
    Within (field m stdout 40 64, 1) (0x417c00, 1032) := by
  rcases rep.writeBounds with ⟨_, hp, hl⟩ | ⟨h1, h2, h3, h4⟩
  · exact (hNe (hp.trans hl.symm)).elim
  · have hBufA : (FileKind.stdout.buffer stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
    have hCap : FileKind.stdout.capacity = 1024 := rfl
    rw [hBufA] at h1; rw [hBufA, hCap] at h4
    have hNeNat : (field m stdout 40 64).toNat ≠ (field m stdout 32 64).toNat :=
      fun he => hNe (BitVec.eq_of_toNat_eq he)
    unfold Within; dsimp only
    change (0x417c00 : Ptr).toNat ≤ _ ∧ _ ≤ (0x417c00 : Ptr).toNat + 1032
    have hC00 : (0x417c00 : Ptr).toNat = 0x417c00 := by decide
    omega


/-- The fast path writes the newline byte and advances the FILE cursor.
    Timer expiry preserves the call's frame and its one-byte charge. -/
theorem buffered {l entry H p phase} (h : FileEntry .newline l entry H p phase)
    (hLine : ¬ Putchar.line p) (hPosEq : Putchar.pos p ≠ Putchar.last p) :
    Putchar.BufferedRoom p ∧ ∀ o rs,
      (Output.Direction.pureFileWithTimers Putchar.spec Call.args (fun _ => 0)).post p o rs →
      FileReturn .newline l entry H p phase o rs := by
  have pP := h.alive
  have stdioP := h.stdio
  have hAccP := pP.stdoutAccess stdioP.staticOut
  have hFinalCap := h.credit
  have inputP := h.input
  have taskP := h.current
  have hLow := pP.window.low
  have hHi := pP.window.high
  have hSb := pP.layout.stackBase
  have hSpEq := chatCaller_sp_eq entry
  have hPRspNat : p.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [h.rsp]; exact pP.window.at_ (by decide : 3360 ≤ 32712)
  have hStack : p.rsp = Alloc.sp (chatCaller entry) - 8 := by
    rw [h.rsp, hSpEq]; bv_omega
  have hBufWithin : Within (Putchar.pos p, 1) (0x417c00, 1032) :=
    stdoutWriteRange_of_bufByte (rep := stdioP.staticOut) hPosEq
  have hRoom : Putchar.BufferedRoom p := by
    have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have hBufHi : (0x417c00 : Ptr).toNat + 1032 ≤ 0x419000 := by decide
    have hBufDisjOut : NumDisjoint (0x417c00, 1032) (stdout, Musl.Stdio.fileBytes) := by unfold NumDisjoint; decide
    refine {
      rep := stdioP.staticOut
      file := hAccP
      nonline := hLine
      room := hPosEq
      ret := h.ret
      retFile := pP.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
      retByte := pP.window.injective.apart (by omega) (Nat.le_trans hBufWithin.2 (by decide))
        (.inr (by dsimp only; have := hBufWithin.2; dsimp only at this; omega))
      byteFile := pP.window.injective.apart (Nat.le_trans hBufWithin.2 (by decide)) (by decide)
        (NumDisjoint.within hBufWithin ⟨Nat.le_refl _, Nat.le_refl _⟩ hBufDisjOut)
    }
  refine ⟨hRoom, ?_⟩
  rintro o rs ⟨rfl, hDfO, native, hBP, hEqO, hEl⟩
  have hAbi : p.Returns o := by rw [hEqO]; exact hBP.abi
  have hFr : KeptBytes p.mem native.store (Putchar.writes p) := hBP.memory ▸ Putchar.frame p
  have hWts : ∀ w ∈ Putchar.writes p,
      ChatLocalWrite entry w ∧ StdoutWriteRange w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      (Within w (stdout, Musl.Stdio.fileBytes) ∨ Within w (0x417c00, 1032)) := by
    intro w hw
    unfold Putchar.writes at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hSN : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
      rw [hSpEq, bv_sub_add_lp _ 3352 1167 (by decide)]; exact pP.window.at_ (by decide : 2185 ≤ 32712)
    rcases hw with rfl | rfl
    · have hW : Within (stdout + 40, 8) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
      have hHiW : (stdout + 40).toNat + 8 ≤ 0x419000 := by decide
      exact ⟨.inr (.inr (.inl hW)), .inr (.inl hW), by unfold NumDisjoint; decide,
        .inr (by dsimp only; omega), .inl hW⟩
    · have hHiW : (Putchar.pos p).toNat + 1 ≤ 0x419000 :=
        Nat.le_trans hBufWithin.2 (by decide)
      have hDisjIn : NumDisjoint (stdin, Musl.Stdio.fileBytes) (0x417c00, 1032) := by unfold NumDisjoint; decide
      exact ⟨.inr (.inr (.inr (.inr (.inr (.inl hBufWithin))))), .inr (.inr (.inl hBufWithin)),
        NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hBufWithin hDisjIn,
        .inr (by dsimp only; omega), .inr hBufWithin⟩
  have pN := pP.afterLocalWrites hFr (fun w hw => (hWts w hw).1)
    (fun w hw => (hWts w hw).2.2.1) (fun w hw => (hWts w hw).2.2.2.1)
  have hRepN : FileRep native.store stdout .stdout ∧
      Musl.Stdio.pending native.store stdout = Musl.Stdio.pending p.mem stdout + 1 := by
    apply stdioP.staticOut.advanceOutput (.inl rfl) hFr.space 1 hRoom.window.2.1 hRoom.window.2.2 hBP.position
    intro off bits lo hi outside
    apply hFr.load (hAccP.readAt off _ hi lo).1
    intro w hw
    simp only [Putchar.writes, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hAccP.apartAt off _ 40 8 hi (by decide) lo (by decide) outside
    · exact (hAccP.apartFrame hRoom.byteFile off _ hi lo).symm
  have hSpentN : Loop.pipeSpent l native.store = Loop.pipeSpent l p.mem + 1 :=
    stdout_pending_advance_spent pP.window.injective hFr (fun w hw => (hWts w hw).2.1) hRepN.2
  have hStdioN : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := native.store } := by
    obtain ⟨_, eq⟩ := hFr.eq
    exact stdioInv_of_stdout_update stdioP pP (by rw [eq]; rfl) (pipeFrame_of_kept hFr stdioP.pipes)
      hRepN.1 (stdinWindow_of_stdoutWrites pP stdioP.staticIn stdioP.input hFr (fun w hw => (hWts w hw).2.1))
      (by rw [hSpentN]; exact hFinalCap) (fun w hw => (hWts w hw).2.1) hFr.bytes
  have hInN := chatInput_of_stdoutWrites pP stdioP.staticIn inputP hFr (fun w hw => (hWts w hw).2.1)
  have hTaskN := taskEntry_of_kept_lp hFr taskP
  have hSbkN : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) p.mem native.store :=
    StdoutBytesKept.of_bytes pP hFr.bytes
      (fun w hw => by
        rcases (hWts w hw).2.2.2.2 with h1 | h2
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl h2))) (by rw [← hStack]; omega)
  obtain ⟨_, eq⟩ := hFr.eq
  refine ⟨hAbi, hDfO, Public.history.empty, pN.afterTimers hEl,
    Loop.stdioAfterTimers hStdioN hEl, Guide.windowAfterTimers hEl hInN,
    taskEntry_afterTimers_lp hEl hTaskN, ?_, stdoutBytesKept_afterTimers hSbkN hEl,
    hEl.memory.1.trans (by rw [eq]; rfl), (fileSystem_afterTimers hEl).trans (by rw [eq])⟩
  rw [Guide.spentAfterTimers l hEl, hSpentN]
  exact Nat.le_refl _

theorem bv_sub_sub_ps (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

theorem subWindow_ps {m : KernelData} {rsp : Ptr} {below above k b a : Nat}
    (w : Llama2c.Calls.Window m rsp below above)
    (hk : k + b ≤ below) (ha : a ≤ k + above) :
    Llama2c.Calls.Window m (rsp - BitVec.ofNat 64 k) b a := by
  have hLow := w.low; have hHi := w.high
  have baseNat : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := w.at_ (by omega)
  have loEq : (rsp - BitVec.ofNat 64 k) - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (k + b) :=
    bv_sub_sub_ps rsp k b
  refine ⟨by omega, by omega, ?_, ?_, w.injective⟩
  · rw [loEq]; exact w.readAt hk (by omega)
  · rw [loEq]; exact w.writeAt hk (by omega)

theorem overflowEntry {l entry H p c}
    (pP : ChatPersistent l entry p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hPRet : p.Returnable) (tail : Putchar.Tail p c) :
    Overflow.Entry c := by
  have hLow := pP.window.low; have hHi := pP.window.high; have hSb := pP.layout.stackBase
  have hCRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := tail.stack.trans hPRsp
  have hW : Llama2c.Calls.Window c.mem c.rsp 32 8 :=
    tail.memory.symm ▸ hCRsp ▸ subWindow_ps pP.window (k := 3360) (b := 32) (a := 8) (by decide) (by decide)
  refine ⟨by unfold Overflow.fp; rw [tail.file, tail.memory]; exact pP.stdoutAccess stdioP.staticOut,
    ⟨fun i => hW.readAt (k := 8 * i.val) (by have := i.isLt; omega) (by have := i.isLt; omega),
     fun i hi0 => hW.writeAt (k := 8 * i.val) (by have := i.isLt; omega)
       (by have := i.isLt; have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)); omega),
     fun i j hij => hW.apartAt (k := 8 * i.val) (k' := 8 * j.val) (by have := i.isLt; omega) (by have := j.isLt; omega)
       (by have := i.isLt; omega) (by have := j.isLt; omega) (by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega)⟩,
    fun i => ?_, by unfold Call.Returnable Call.ret; rw [tail.stack, tail.memory]; exact hPRet⟩
  unfold Overflow.fp; rw [tail.file, tail.memory]
  have hi := i.isLt
  have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
    unfold StackWords.slot; rw [hCRsp, bv_sub_sub_ps]
  have hSNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
    rw [hSlotEq]; exact pP.window.at_ (by omega)
  have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  exact pP.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))

theorem overflowSetup {l entry H p c phase}
    (pP : ChatPersistent l entry p.mem)
    (stdioP : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := p.mem })
    (inputP : ChatInputAt l { l.initial with external := p.mem } phase)
    (taskP : CallsTaskEntry p.mem l.tid)
    (hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (tail : Putchar.Tail p c) :
    let mS := Overflow.setup c
    ChatPersistent l entry mS ∧
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mS } ∧
    ChatInputAt l { l.initial with external := mS } phase ∧
    CallsTaskEntry mS l.tid ∧
    Loop.pipeSpent l mS = Loop.pipeSpent l p.mem ∧
    StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) p.mem mS ∧
    field mS stdout 72 64 = field p.mem stdout 72 64 ∧
    field mS stdout 144 32 = field p.mem stdout 144 32 ∧
    (Overflow.fresh c → field mS stdout 40 64 = 0x417c08 ∧ field mS stdout 32 64 = 0x417c08 + 1024) ∧
    (¬ Overflow.fresh c → field mS stdout 40 64 = field p.mem stdout 40 64 ∧
      field mS stdout 32 64 = field p.mem stdout 32 64) := by
  intro mS
  have hLow := pP.window.low; have hHi := pP.window.high; have hSb := pP.layout.stackBase
  have hCRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := tail.stack.trans hPRsp
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pP.window.at_ (by decide : 3352 ≤ 32712)
  have hSentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
    rw [hSpEq, bv_sub_add_lp _ 3352 1167 (by decide)]; exact pP.window.at_ (by decide : 2185 ≤ 32712)
  have hSlot1Eq : StackWords.slot c (1 : Overflow.Slot) = (mainBase entry + 968) - BitVec.ofNat 64 3368 := by
    unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 8
  have hSlot2Eq : StackWords.slot c (2 : Overflow.Slot) = (mainBase entry + 968) - BitVec.ofNat 64 3376 := by
    unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 16
  have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
    unfold Overflow.byteSlot; rw [hSlot2Eq]; change (_ + BitVec.ofNat 64 7) = _; exact bv_sub_add_lp _ 3376 7 (by decide)
  have hChildEq : Overflow.childSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3392 := by
    unfold Overflow.childSlot StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 32
  have hBase : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hSpEq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, bv_sub_sub_ps]; exact pP.window.at_ (by decide : 3360 ≤ 32712)
  have hSetupFr : KeptBytes p.mem mS (Overflow.setupWrites c) := tail.memory ▸ Overflow.setupFrame c
  have hFp : Overflow.fp c = stdout := tail.file
  have hSetupFacts : ∀ w ∈ Overflow.setupWrites c,
      ChatLocalWrite entry w ∧ StdoutWriteRange w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      (((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry) - 8).toNat) ∨
        Within w (stdout, Musl.Stdio.fileBytes)) := by
    intro w hw
    unfold Overflow.setupWrites Overflow.entryWrites Overflow.modeWrites at hw
    rw [hFp] at hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hOutBounds : (stdout + 136).toNat + 4 ≤ 0x419000 ∧ (stdout + 8).toNat + 16 ≤ 0x419000 ∧
        (stdout + 56).toNat + 8 ≤ 0x419000 ∧ (stdout + 32).toNat + 16 ≤ 0x419000 := by decide
    rcases hw with (rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
    · have sf := pP.belowChatSp_facts (w := (StackWords.slot c (1 : Overflow.Slot), 8)) (k := 3368)
        (by decide) (by decide) (by dsimp only; decide) hSlot1Eq
      have hN : (StackWords.slot c (1 : Overflow.Slot)).toNat = (mainBase entry + 968).toNat - 3368 := by
        rw [hSlot1Eq]; exact pP.window.at_ (by decide : 3368 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · have sf := pP.belowChatSp_facts (w := (Overflow.byteSlot c, 1)) (k := 3369)
        (by decide) (by decide) (by dsimp only; decide) hByteEq
      have hN : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
        rw [hByteEq]; exact pP.window.at_ (by decide : 3369 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    · have sf := pP.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392)
        (by decide) (by decide) (by dsimp only; decide) hChildEq
      have hN : (Overflow.childSlot c).toNat = (mainBase entry + 968).toNat - 3392 := by
        rw [hChildEq]; exact pP.window.at_ (by decide : 3392 ≤ 32712)
      exact ⟨sf.1, .inl sf.2.2.2, sf.2.1, sf.2.2.1, .inl ⟨by dsimp only; omega, by dsimp only; omega⟩⟩
    all_goals
      exact ⟨.inr (.inr (.inl (by unfold Within; decide))), .inr (.inl (by unfold Within; decide)),
        by unfold NumDisjoint; decide, .inr (by dsimp only; omega), .inr (by unfold Within; decide)⟩
  have pS := pP.afterLocalWrites hSetupFr (fun w hw => (hSetupFacts w hw).1)
    (fun w hw => (hSetupFacts w hw).2.2.1) (fun w hw => (hSetupFacts w hw).2.2.2.1)
  have hSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) p.mem mS :=
    StdoutBytesKept.of_bytes pP hSetupFr.bytes
      (fun w hw => by rcases (hSetupFacts w hw).2.2.2.2 with h1 | h2; exact .inl h1; exact .inr (.inl h2)) (by omega)
  have hInS := chatInput_of_stdoutWrites pP stdioP.staticIn inputP hSetupFr (fun w hw => (hSetupFacts w hw).2.1)
  have hTaskS := taskEntry_of_kept_lp hSetupFr taskP
  have hStagedFr : KeptBytes p.mem (Overflow.staged c) (Overflow.entryWrites c) := tail.memory ▸ Overflow.stageFrame c
  have hStagedHigh : ∀ w ∈ Overflow.entryWrites c, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw; simp only [Overflow.entryWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact (pP.belowChatSp_facts (w := (StackWords.slot c (1 : Overflow.Slot), 8)) (k := 3368) (by decide) (by decide) (by dsimp only; decide) hSlot1Eq).2.2.2
    · exact (pP.belowChatSp_facts (w := (Overflow.byteSlot c, 1)) (k := 3369) (by decide) (by decide) (by dsimp only; decide) hByteEq).2.2.2
  have hStagedLoad (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field (Overflow.staged c) stdout off bits = field p.mem stdout off bits := by
    have hA := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
    have hOutE : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    apply hStagedFr.load (by rw [hA]; omega)
    intro w hw; exact pP.apartFromStatic (by rw [hA]; omega) (hStagedHigh w hw)
  have hStagedRep : FileRep (Overflow.staged c) stdout .stdout := by
    have hOld := stdioP.staticOut
    apply hOld.words (hStagedFr.readable hOld.readable) (hStagedFr.writable hOld.writable)
      (hStagedFr.readable hOld.bufRead) (hStagedFr.writable hOld.bufWrite)
    intro off bits hMem; have hFit := repWordsFit _ hMem; exact hStagedLoad off bits hFit.1 hFit.2
  have hSetupFields :
      FileRep mS stdout .stdout ∧ Musl.Stdio.pending mS stdout = Musl.Stdio.pending p.mem stdout ∧
      field mS stdout 72 64 = field p.mem stdout 72 64 ∧ field mS stdout 144 32 = field p.mem stdout 144 32 ∧
      (Overflow.fresh c → field mS stdout 40 64 = 0x417c08 ∧ field mS stdout 32 64 = 0x417c08 + 1024) ∧
      (¬ Overflow.fresh c → field mS stdout 40 64 = field p.mem stdout 40 64 ∧
        field mS stdout 32 64 = field p.mem stdout 32 64) := by
    by_cases hFr : Overflow.fresh c
    · have hEqMS : mS = Overflow.opened c := by simp [mS, Overflow.setup, hFr]
      rw [hEqMS]
      have hLinkFr : KeptBytes (Overflow.staged c) (Overflow.modeLink c) [(Overflow.childSlot c, 8)] := KeptBytes.store _ _ _
      have hLinkHi := (pP.belowChatSp_facts (w := (Overflow.childSlot c, 8)) (k := 3392) (by decide) (by decide) (by dsimp only; decide) hChildEq).2.2.2
      have hLinkLoad (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
          field (Overflow.modeLink c) stdout off bits = field p.mem stdout off bits := by
        have hA := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
        have hOutE : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        exact (hLinkFr.load (by rw [hA]; omega) fun w hw => by
          obtain rfl := List.mem_singleton.mp hw
          exact Apart.of_space' hStagedFr.space (pP.apartFromStatic (by rw [hA]; omega) hLinkHi)).trans
          (hStagedLoad off bits hlo hhi)
      have hLinkRep : FileRep (Overflow.modeLink c) stdout .stdout := by
        apply hStagedRep.words (hLinkFr.readable hStagedRep.readable) (hLinkFr.writable hStagedRep.writable)
          (hLinkFr.readable hStagedRep.bufRead) (hLinkFr.writable hStagedRep.bufWrite)
        intro off bits hMem; have hFit := repWordsFit _ hMem
        exact (hLinkLoad off bits hFit.1 hFit.2).trans (hStagedLoad off bits hFit.1 hFit.2).symm
      have hLinkAcc : FileAccess (Overflow.modeLink c) stdout :=
        WriteRequest.fileAccessOfSpace (pP.stdoutAccess stdioP.staticOut) (hStagedFr.trans hLinkFr).space
      have hEn := Towrite.enabledRep hLinkAcc hLinkRep
      have hPend0 : Musl.Stdio.pending p.mem stdout = 0 := by
        have hF0 : field p.mem stdout 32 64 = 0 := by unfold Overflow.fresh at hFr; rwa [hFp, tail.memory] at hFr
        rcases stdioP.staticOut.writeBounds with ⟨hb, hp0, _⟩ | ⟨h1, h2, h3, _⟩
        · dsimp only at hb hp0; unfold Musl.Stdio.pending; rw [hb, hp0]; simp
        · dsimp only at h1 h2 h3; rw [hF0] at h3
          have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
          have hZ0 : (0 : BitVec 64).toNat = 0 := rfl
          rw [hBuf] at h1; omega
      have hTwFr : KeptBytes (Overflow.modeLink c) (Overflow.opened c) (Towrite.writes (Overflow.fp c)) := by
        unfold Overflow.opened Overflow.marked; exact Towrite.frame (Overflow.modeLink c) (Overflow.fp c)
      have hTwKeep (off bits : Nat) (hlo : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes)
          (hd1 : off + bits / 8 ≤ 136 ∨ 140 ≤ off) (hd2 : off + bits / 8 ≤ 8 ∨ 24 ≤ off)
          (hd3 : off + bits / 8 ≤ 56 ∨ 64 ≤ off) (hd4 : off + bits / 8 ≤ 32 ∨ 48 ≤ off) :
          field (Overflow.opened c) stdout off bits = field (Overflow.modeLink c) stdout off bits := by
        apply hTwFr.load (hLinkAcc.readAt off _ hhi hlo).1
        intro w hw; rw [hFp] at hw
        simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact hLinkAcc.apartAt off _ 136 4 hhi (by decide) hlo (by decide) hd1
        · exact hLinkAcc.apartAt off _ 8 16 hhi (by decide) hlo (by decide) hd2
        · exact hLinkAcc.apartAt off _ 56 8 hhi (by decide) hlo (by decide) hd3
        · exact hLinkAcc.apartAt off _ 32 16 hhi (by decide) hlo (by decide) hd4
      have hOpEq : Overflow.opened c = Towrite.win (Overflow.modeLink c) stdout := by
        unfold Overflow.opened Overflow.marked Towrite.win; rw [hFp]
      let mM := Towrite.markMode (Overflow.modeLink c) stdout
      have hMarkAcc : FileAccess mM stdout :=
        WriteRequest.fileAccessOfSpace hLinkAcc (Towrite.markFrame (Overflow.modeLink c) stdout).space
      have hMarkRep : FileRep mM stdout .stdout := Towrite.markedRep hLinkAcc hLinkRep
      have hClear := KeptBytes.store mM (stdout + 8) (0 : BitVec 128)
      have hTf : WriteRequest.Reset (Towrite.asWriter mM stdout) stdout
          (field mM stdout 88 64) (field mM stdout 96 64 + field mM stdout 88 64) :=
        WriteRequest.resetWindow (WriteRequest.fileAccessOfSpace hMarkAcc hClear.space) _ _
      refine ⟨hOpEq ▸ hEn.1, ?_,
        (hTwKeep 72 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hLinkLoad 72 64 (by decide) (by decide)),
        (hTwKeep 144 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hLinkLoad 144 32 (by decide) (by decide)),
        fun _ => ?_, fun h => (h hFr).elim⟩
      · rw [hPend0, hOpEq]; exact hEn.2
      · rw [hOpEq]; constructor
        · change field (Towrite.asWriter mM stdout) stdout 40 64 = 0x417c08
          rw [hTf.pos, hMarkRep.buf]; unfold FileKind.buffer; decide
        · change field (Towrite.asWriter mM stdout) stdout 32 64 = 0x417c08 + 1024
          rw [hTf.end_, hMarkRep.size, hMarkRep.buf]; unfold FileKind.buffer FileKind.capacity; decide
    · have hEqMS : mS = Overflow.staged c := by simp [mS, Overflow.setup, hFr]
      rw [hEqMS]
      exact ⟨hStagedRep, by unfold Musl.Stdio.pending; rw [hStagedLoad 40 64 (by decide) (by decide), hStagedLoad 56 64 (by decide) (by decide)],
        hStagedLoad 72 64 (by decide) (by decide), hStagedLoad 144 32 (by decide) (by decide),
        fun h => (hFr h).elim, fun _ => ⟨hStagedLoad 40 64 (by decide) (by decide), hStagedLoad 32 64 (by decide) (by decide)⟩⟩
  have hSpentS : Loop.pipeSpent l mS = Loop.pipeSpent l p.mem := by
    obtain ⟨_, eq⟩ := hSetupFr.eq
    have errEq (off : Nat) (ho : off = 40 ∨ off = 56) : field mS stderr off 64 = field p.mem stderr off 64 := by
      have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
      have hSub : Within (stderr + BitVec.ofNat 64 off, 8) (stderr, Musl.Stdio.fileBytes) := by
        rcases ho with rfl | rfl <;> (unfold Within; decide)
      apply hSetupFr.load (Nat.le_trans hLo (by decide))
      intro w hw
      rcases (hSetupFacts w hw).2.1 with hSt | hO | hB | hE
      · exact pP.window.injective.apart (Nat.le_trans hLo (by decide)) hSt.2 (.inl (by dsimp only; omega))
      · exact pP.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hO.2 (by decide))
          (NumDisjoint.within hSub hO (by unfold NumDisjoint; decide))
      · exact pP.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hB.2 (by decide))
          (NumDisjoint.within hSub hB (by unfold NumDisjoint; decide))
      · exact pP.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hE.2 (by decide))
          (NumDisjoint.within hSub hE (by unfold NumDisjoint; decide))
    have hErr : Musl.Stdio.pending mS stderr = Musl.Stdio.pending p.mem stderr := by
      unfold Musl.Stdio.pending; rw [errEq 40 (.inl rfl), errEq 56 (.inr rfl)]
    have hPipes : mS.pipes = p.mem.pipes := by rw [eq]
    change (Spec.Llama2c.pipeBytes { l.initial with external := mS } l.ports.sink).length +
      Musl.Stdio.pending mS stdout + Musl.Stdio.pending mS stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := p.mem } l.ports.sink).length +
      Musl.Stdio.pending p.mem stdout + Musl.Stdio.pending p.mem stderr
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, hSetupFields.2.1, hErr]
  have hStdioS : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mS } := by
    obtain ⟨_, eq⟩ := hSetupFr.eq
    exact stdioInv_of_stdout_update stdioP pP (by rw [eq]; rfl) (pipeFrame_of_kept hSetupFr stdioP.pipes)
      hSetupFields.1 (stdinWindow_of_stdoutWrites pP stdioP.staticIn stdioP.input hSetupFr (fun w hw => (hSetupFacts w hw).2.1))
      (by rw [hSpentS]; exact stdioP.budget) (fun w hw => (hSetupFacts w hw).2.1) hSetupFr.bytes
  exact ⟨pS, hStdioS, hInS, hTaskS, hSpentS, hSbk, hSetupFields.2.2.1, hSetupFields.2.2.2.1,
    hSetupFields.2.2.2.2.1, hSetupFields.2.2.2.2.2⟩

theorem slowBuffered {l entry H p phase} (h : FileEntry .newline l entry H p phase)
    (hLine : ¬ Putchar.line p) (hPosEq : Putchar.pos p = Putchar.last p)
    (hFresh : field p.mem stdout 32 64 = 0) :
    Putchar.SlowBuffer p ∧ ∀ o rs,
      (Output.Direction.pureFileWithTimers Putchar.slowBufferSpec Call.args (fun _ => 0)).post p o rs →
      FileReturn .newline l entry H p phase o rs := by
  have pP := h.alive
  have stdioP := h.stdio
  have hAccP := pP.stdoutAccess stdioP.staticOut
  have hFinalCap := h.credit
  have inputP := h.input
  have taskP := h.current
  have hPRsp : p.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 := h.rsp
  have hLow := pP.window.low
  have hHi := pP.window.high
  have hSb := pP.layout.stackBase
  have hSpEq := chatCaller_sp_eq entry
  have hBase : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hSpEq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, bv_sub_sub_ps]; exact pP.window.at_ (by decide : 3360 ≤ 32712)
  constructor
  · refine ⟨⟨hAccP, stdioP.staticOut, .inr hPosEq⟩, fun c tail => ?_⟩
    have hEnt := overflowEntry pP stdioP hPRsp h.ret tail
    obtain ⟨pS, stdioS, _, _, _, _, _, h144S, hFreshWin, _⟩ :=
      overflowSetup pP stdioP inputP taskP hPRsp tail
    have hFreshC : Overflow.fresh c := by
      unfold Overflow.fresh Overflow.fp; rw [tail.file, tail.memory]; exact hFresh
    obtain ⟨hWpos, hWend⟩ := hFreshWin hFreshC
    have hPosC : Overflow.pos c = 0x417c08 := by
      unfold Overflow.pos Overflow.fp; rw [tail.file]; exact hWpos
    have hNotFlush : ¬ Overflow.flush c := by
      rintro (hFull | hSpec)
      · unfold Overflow.full Overflow.pos Overflow.fp at hFull
        rw [tail.file, hWpos, hWend] at hFull
        exact absurd hFull (by decide)
      · unfold Overflow.special Overflow.byte Overflow.fp at hSpec
        rw [tail.file, h144S, tail.arg] at hSpec
        have hB : ((Putchar.value p).setWidth 8).setWidth 32 = (Putchar.byte p).setWidth 32 := by
          unfold Putchar.value Putchar.byte; bv_omega
        rw [hB] at hSpec; exact hLine hSpec
    refine {
      entry := hEnt
      allowed := by unfold Overflow.fp; rw [tail.file, tail.memory]; exact Fwritex.outputAllowed stdioP.staticOut (.inl rfl)
      buffer := hNotFlush
      write := by
        rw [hPosC]
        have hBw := stdioS.staticOut.bufWrite
        have hEqB : FileKind.stdout.buffer stdout = 0x417c08 := by unfold FileKind.buffer; decide
        rw [hEqB] at hBw
        exact hBw.sub (by decide) (by unfold FileKind.capacity; decide)
      file := by
        rw [hPosC]; unfold Overflow.fp; rw [tail.file]
        exact pS.window.injective.apart (by decide) (by decide) (.inr (by decide))
      stack := fun i hi => by
        rw [hPosC]
        have hSlotEq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
          unfold StackWords.slot; rw [tail.stack, hPRsp, bv_sub_sub_ps]
        have hSlotNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
          rw [hSlotEq]; exact pS.window.at_ (by omega)
        have hC08 : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
        exact pS.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
      byte := by
        rw [hPosC]
        have hByteEq : Overflow.byteSlot c = (mainBase entry + 968) - BitVec.ofNat 64 3369 := by
          unfold Overflow.byteSlot StackWords.slot; rw [tail.stack, hPRsp]
          change (_ - BitVec.ofNat 64 3360) - BitVec.ofNat 64 16 + BitVec.ofNat 64 7 = _
          rw [bv_sub_sub_ps, bv_sub_add_lp _ 3376 7 (by decide)]
        have hByteNat : (Overflow.byteSlot c).toNat = (mainBase entry + 968).toNat - 3369 := by
          rw [hByteEq]; exact pS.window.at_ (by decide : 3369 ≤ 32712)
        have hC08 : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
        exact pS.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
    }
  · rintro o rs ⟨rfl, hDfO, native, ⟨hAbiN, _, c, tail, hBP⟩, hEqO, hEl⟩
    have hAbi : p.Returns o := by rw [hEqO]; exact hAbiN
    obtain ⟨pS, stdioS, inputS, taskS, spentS, sbkS, _, _, hFreshWin, _⟩ :=
      overflowSetup pP stdioP inputP taskP hPRsp tail
    have hFreshC : Overflow.fresh c := by
      unfold Overflow.fresh Overflow.fp; rw [tail.file, tail.memory]; exact hFresh
    obtain ⟨hWpos, hWend⟩ := hFreshWin hFreshC
    have hPosC : Overflow.pos c = 0x417c08 := by
      unfold Overflow.pos Overflow.fp; rw [tail.file]; exact hWpos
    have hPutFr : KeptBytes (Overflow.setup c) native.store (Overflow.putWrites c) :=
      hBP.memory ▸ Overflow.putFrame c
    have hPutFacts : ∀ w ∈ Overflow.putWrites c,
        ChatLocalWrite entry w ∧ StdoutWriteRange w ∧
        NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
        NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
        (Within w (stdout, Musl.Stdio.fileBytes) ∨ Within w (0x417c00, 1032)) := by
      intro w hw
      unfold Overflow.putWrites Overflow.fp at hw
      rw [tail.file, hPosC] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have hSN : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
        change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
        rw [hSpEq, bv_sub_add_lp _ 3352 1167 (by decide)]; exact pS.window.at_ (by decide : 2185 ≤ 32712)
      rcases hw with rfl | rfl
      · have hW : Within (stdout + 40, 8) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
        have hHiW : (stdout + 40).toNat + 8 ≤ 0x419000 := by decide
        exact ⟨.inr (.inr (.inl hW)), .inr (.inl hW), by unfold NumDisjoint; decide,
          .inr (by dsimp only; omega), .inl hW⟩
      · have hW : Within (0x417c08, 1) (0x417c00, 1032) := by unfold Within; decide
        have hHiW : (0x417c08 : Ptr).toNat + 1 ≤ 0x419000 := by decide
        exact ⟨.inr (.inr (.inr (.inr (.inr (.inl hW))))), .inr (.inr (.inl hW)), by unfold NumDisjoint; decide,
          .inr (by dsimp only; omega), .inr hW⟩
    have pN := pS.afterLocalWrites hPutFr (fun w hw => (hPutFacts w hw).1)
      (fun w hw => (hPutFacts w hw).2.2.1) (fun w hw => (hPutFacts w hw).2.2.2.1)
    have hAccS := pS.stdoutAccess stdioS.staticOut
    have hRepN : FileRep native.store stdout .stdout ∧
        Musl.Stdio.pending native.store stdout = Musl.Stdio.pending (Overflow.setup c) stdout + 1 := by
      have hPosAfter : field native.store stdout 40 64 = field (Overflow.setup c) stdout 40 64 + 1 := by
        have hb := hBP.position; unfold Overflow.pos Overflow.fp at hb; rwa [tail.file] at hb
      apply stdioS.staticOut.advanceOutput (.inl rfl) hPutFr.space 1
        (by rw [hWend]; decide) (by rw [hWpos, hWend]; decide) hPosAfter
      intro off bits lo hi outside
      apply hPutFr.load (hAccS.readAt off _ hi lo).1
      intro w hw
      unfold Overflow.putWrites Overflow.fp at hw
      rw [tail.file, hPosC] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hAccS.apartAt off _ 40 8 hi (by decide) lo (by decide) outside
      · exact (hAccS.apartFrame (pS.window.injective.apart (by decide) (by decide)
          (.inr (by decide))) off _ hi lo).symm
    have hSpentN : Loop.pipeSpent l native.store = Loop.pipeSpent l p.mem + 1 := by
      rw [← spentS]
      exact stdout_pending_advance_spent pS.window.injective hPutFr (fun w hw => (hPutFacts w hw).2.1) hRepN.2
    have hStdioN : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := native.store } := by
      obtain ⟨_, eq⟩ := hPutFr.eq
      exact stdioInv_of_stdout_update stdioS pS (by rw [eq]; rfl) (pipeFrame_of_kept hPutFr stdioS.pipes)
        hRepN.1 (stdinWindow_of_stdoutWrites pS stdioS.staticIn stdioS.input hPutFr (fun w hw => (hPutFacts w hw).2.1))
        (by rw [hSpentN]; exact hFinalCap) (fun w hw => (hPutFacts w hw).2.1) hPutFr.bytes
    have hInN := chatInput_of_stdoutWrites pS stdioS.staticIn inputS hPutFr (fun w hw => (hPutFacts w hw).2.1)
    have hTaskN := taskEntry_of_kept_lp hPutFr taskS
    have hSbkPut : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) (Overflow.setup c) native.store :=
      StdoutBytesKept.of_bytes pS hPutFr.bytes
        (fun w hw => by
          rcases (hPutFacts w hw).2.2.2.2 with h1 | h2
          · exact .inr (.inl h1)
          · exact .inr (.inr (.inl h2))) (by omega)
    have hSpN : native.store.currentSpace? = p.mem.currentSpace? := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hPutFr.eq; rw [eq2, eq1]; rfl
    have hFsN : native.store.fileSystem = p.mem.fileSystem := by
      obtain ⟨_, eq1⟩ := (tail.memory ▸ Overflow.setupFrame c).eq
      obtain ⟨_, eq2⟩ := hPutFr.eq; rw [eq2, eq1]
    exact ⟨hAbi, hDfO, Public.history.empty, pN.afterTimers hEl, Loop.stdioAfterTimers hStdioN hEl,
      Guide.windowAfterTimers hEl hInN, taskEntry_afterTimers_lp hEl hTaskN,
      by rw [Guide.spentAfterTimers l hEl, hSpentN]; exact Nat.le_refl _,
      stdoutBytesKept_afterTimers (sbkS.trans hSbkPut) hEl, hEl.memory.1.trans hSpN,
      (fileSystem_afterTimers hEl).trans hFsN⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.NewlineCall
