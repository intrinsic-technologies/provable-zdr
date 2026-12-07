import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Output
import ProvableZdr.Llama2c.ChatLoop.Output.PureFileTimers

namespace ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.ChatLoop Llama2c.Calls
open Parts.Chat Parts.Chat.NativePrompt
set_option maxRecDepth 8192

private theorem bv_sub_sub_ps (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem bv_sub_add_ps (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    (x - BitVec.ofNat 64 a) + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [eq]; bv_omega

private theorem subWindow_ps {m : KernelData} {rsp : Ptr} {below above k b a : Nat}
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

private theorem pipeSpent_eq_of_highWrites_ps {l m k W}
    (inj : AllInjective m) (fr : KeptBytes m k W)
    (hHigh : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Loop.pipeSpent l k = Loop.pipeSpent l m := by
  obtain ⟨_, eq⟩ := fr.eq
  have hLoad {p : Ptr} {off : Nat} (hp : p.toNat + off + 8 ≤ 0x419000) (hA : (p + BitVec.ofNat 64 off).toNat = p.toNat + off) :
      field k p off 64 = field m p off 64 := by
    have hULim : 0x419000 ≤ Memory.userLimit := by decide
    apply fr.load (by change (p + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit; omega)
    intro w hw
    have hHw := hHigh w hw
    exact inj.apart (by change (p + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit; omega) hHw.2
      (.inl (by dsimp only; omega))
  have o40 : field k stdout 40 64 = field m stdout 40 64 := hLoad (by decide) (by decide)
  have o56 : field k stdout 56 64 = field m stdout 56 64 := hLoad (by decide) (by decide)
  have e40 : field k stderr 40 64 = field m stderr 40 64 := hLoad (by decide) (by decide)
  have e56 : field k stderr 56 64 = field m stderr 56 64 := hLoad (by decide) (by decide)
  change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
    Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr =
    (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
    Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  have hPipes : k.pipes = m.pipes := by rw [eq]
  simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, Musl.Stdio.pending, o40, o56, e40, e56]

private theorem pipeFrame_of_kept {l m m' W} (fr : KeptBytes m m' W)
    (h : PipeFrame l { l.initial with external := m }) :
    PipeFrame l { l.initial with external := m' } := by
  obtain ⟨_, rfl⟩ := fr.eq
  exact ⟨h.stdin, h.stdout, h.stderr, h.identities, h.source, h.closed, h.sink, h.reader⟩

private theorem taskEntry_of_kept_lp {m k : KernelData} {W : List Range} {tid : Tid}
    (fr : KeptBytes m k W) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  exact h.of_tasks (by rw [eq]) (by rw [eq])

private theorem taskEntry_afterTimers_lp {m k : KernelData} {tid : Tid}
    (el : TimersExpired m k) (h : CallsTaskEntry m tid) : CallsTaskEntry k tid :=
  h.of_tasks el.memory.2.2.1 el.memory.2.2.2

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

private theorem memByte_afterTimers {m k : KernelData} (el : TimersExpired m k)
    (x : Ptr) (hx : x.toNat < Memory.userLimit) :
    memByte k x = memByte m x := by
  rw [memByte_kernel _ _ hx, memByte_kernel _ _ hx]
  have hs : Memory.space k = Memory.space m := by simp [Memory.space, el.memory.1]
  rw [hs, el.memory.2.1]

private theorem fileSystem_afterTimers {m k : KernelData} (el : TimersExpired m k) :
    k.fileSystem = m.fileSystem := by
  induction el with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem stdoutBytesKept_afterTimers {entry sp m k1 k2}
    (h : StdoutBytesKept entry sp m k1) (el : TimersExpired k1 k2) :
    StdoutBytesKept entry sp m k2 :=
  fun x hx h1 h2 h3 h4 => (memByte_afterTimers el x hx).trans (h x hx h1 h2 h3 h4)

theorem afterClearedStdout_ps {l entry H m phase}
    (pM : ChatPersistent l entry m)
    (stdioM : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (inputM : ChatInputAt l { l.initial with external := m } phase)
    (taskM : CallsTaskEntry m l.tid) :
    let k := Fflush.cleared m stdout
    ChatPersistent l entry k ∧
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } ∧
    ChatInputAt l { l.initial with external := k } phase ∧
    CallsTaskEntry k l.tid ∧
    Loop.pipeSpent l k ≤ Loop.pipeSpent l m ∧
    StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) m k ∧
    k.currentSpace? = m.currentSpace? ∧
    k.fileSystem = m.fileSystem := by
  intro k
  have hLow := pM.window.low; have hHi := pM.window.high; have hSb := pM.layout.stackBase
  have hSpEq : Alloc.sp (chatCaller entry) = (mainBase entry + 968) - BitVec.ofNat 64 3352 := chatCaller_sp_eq entry
  have hSpNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [hSpEq]; exact pM.window.at_ (by decide : 3352 ≤ 32712)
  have hBase : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [chatCaller_sp_eq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, bv_sub_sub_ps]
    exact pM.window.at_ (by decide : 3360 ≤ 32712)
  have hSentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    change (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 1167).toNat = _
    rw [hSpEq, bv_sub_add_ps _ 3352 1167 (by decide)]; exact pM.window.at_ (by decide : 2185 ≤ 32712)
  have hFr : KeptBytes m k (Fflush.clearWrites stdout) := Fflush.clearFrame m stdout
  have hW : ∀ r ∈ Fflush.clearWrites stdout, Within r (stdout, Musl.Stdio.fileBytes) := by
    intro r hr; simp only [Fflush.clearWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> (unfold Within; decide)
  have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have pK := pM.afterLocalWrites hFr
    (fun r hr => .inr (.inr (.inl (hW r hr))))
    (fun r hr => NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (hW r hr) (by unfold NumDisjoint; decide))
    (fun r hr => .inr (by have := (hW r hr).2; dsimp only at this ⊢; omega))
  have hAcc := pM.stdoutAccess stdioM.staticOut
  have hRepK : FileRep k stdout .stdout := Fflush.resetRep hAcc stdioM.staticOut
  have hReset := Fflush.reset hAcc
  have hPend0 : Musl.Stdio.pending k stdout = 0 := by unfold Musl.Stdio.pending; rw [hReset.wpos, hReset.wbase, Nat.sub_self]
  obtain ⟨_, eq⟩ := hFr.eq
  have errEq (off : Nat) (ho : off = 40 ∨ off = 56) : field k stderr off 64 = field m stderr off 64 := by
    have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
    have hSub : Within (stderr + BitVec.ofNat 64 off, 8) (stderr, Musl.Stdio.fileBytes) := by
      rcases ho with rfl | rfl <;> (unfold Within; decide)
    apply hFr.load (Nat.le_trans hLo (by decide))
    intro r hr
    exact pM.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans (hW r hr).2 (by decide))
      (NumDisjoint.within hSub (hW r hr) (by unfold NumDisjoint; decide))
  have hErr : Musl.Stdio.pending k stderr = Musl.Stdio.pending m stderr := by
    unfold Musl.Stdio.pending; rw [errEq 40 (.inl rfl), errEq 56 (.inr rfl)]
  have hSpentLe : Loop.pipeSpent l k ≤ Loop.pipeSpent l m := by
    have hPipes : k.pipes = m.pipes := by rw [eq]
    change (Spec.Llama2c.pipeBytes { l.initial with external := k } l.ports.sink).length +
      Musl.Stdio.pending k stdout + Musl.Stdio.pending k stderr ≤
      (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
      Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, hPipes, hPend0, hErr]; omega
  have hStdioK : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } :=
    stdioInv_of_stdout_update stdioM pM (by rw [eq]; rfl) (pipeFrame_of_kept hFr stdioM.pipes)
      hRepK (stdinWindow_of_stdoutWrites pM stdioM.staticIn stdioM.input hFr (fun r hr => .inr (.inl (hW r hr))))
      (Nat.le_trans hSpentLe stdioM.budget) (fun r hr => .inr (.inl (hW r hr))) hFr.bytes
  have hInK := chatInput_of_stdoutWrites pM stdioM.staticIn inputM hFr (fun r hr => .inr (.inl (hW r hr)))
  have hSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) m k :=
    StdoutBytesKept.of_bytes pM hFr.bytes (fun r hr => .inr (.inl (hW r hr))) (by omega)
  exact ⟨pK, hStdioK, hInK, taskEntry_of_kept_lp hFr taskM, hSpentLe, hSbk, by rw [eq]; rfl, by rw [eq]⟩


theorem entry {l entry H call phase} (h : FileEntry .flush l entry H call phase) :
    Fflush.Entry call := by
  have pC := h.alive
  have stdioC := h.stdio
  have hFile : Fflush.fp call = stdout := h.arg
  have hLow := pC.window.low
  have hHi := pC.window.high
  have hSb := pC.layout.stackBase
  have hCRsp := h.rsp
  have hW := hCRsp ▸ subWindow_ps pC.window (k := 3360) (b := 32) (a := 8) (by decide) (by decide)
  refine ⟨hFile.symm ▸ pC.stdoutAccess stdioC.staticOut, by rw [hFile]; decide,
    by rw [hFile]; exact stdioC.staticOut.lock,
    ⟨fun i => hW.readAt (k := 8 * i.val) (by have := i.isLt; omega) (by have := i.isLt; omega),
     fun i hi0 => hW.writeAt (k := 8 * i.val) (by have := i.isLt; omega)
       (by have := i.isLt; have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)); omega),
     fun i j hij => hW.apartAt (k := 8 * i.val) (k' := 8 * j.val) (by have := i.isLt; omega) (by have := j.isLt; omega)
       (by have := i.isLt; omega) (by have := j.isLt; omega) (by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega)⟩,
    fun i => ?_⟩
  rw [hFile]
  have hSlotEq : StackWords.slot call i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
    unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val)
  have hSNat : (StackWords.slot call i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
    rw [hSlotEq]; exact pC.window.at_ (by have := i.isLt; omega)
  have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  exact pC.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))

theorem empty {l en H call phase} (h : FileEntry .flush l en H call phase)
    (hDrained : Fflush.drained call.mem (Fflush.fp call)) :
    Fflush.EmptyRoom call ∧ ∀ o rs,
      (Output.Direction.pureFileWithTimers Fflush.emptySpec Call.args (fun _ => 0)).post call o rs →
      FileReturn .flush l en H call phase o rs := by
  have pC := h.alive
  have stdioC := h.stdio
  have hFile : Fflush.fp call = stdout := h.arg
  have hLow := pC.window.low
  have hHi := pC.window.high
  have hSb := pC.layout.stackBase
  have hCRsp := h.rsp
  have hBase : (Alloc.sp (chatCaller en) - 8).toNat = (mainBase en + 968).toNat - 3360 := by
    rw [chatCaller_sp_eq, show (8 : Ptr) = BitVec.ofNat 64 8 from rfl, bv_sub_sub_ps]
    exact pC.window.at_ (by decide : 3360 ≤ 32712)
  have inputC := h.input
  have taskC := h.current
  refine ⟨⟨entry h, h.ret, hDrained, ?_⟩, ?_⟩
  · unfold Fflush.consumed; rw [hFile]; exact stdioC.staticOut.noPendingRead (.inl rfl)
  rintro o rs ⟨rfl, hDfO, native, ⟨hAbiN, _, hStoreN, _⟩, hEqO, hEl⟩
  have hAbi : call.Returns o := by rw [hEqO]; exact hAbiN
  have hPushFr : KeptBytes call.mem (Fflush.pushed call) (StackWords.ranges call (Fflush.spills call)) :=
    Fflush.pushFrame call
  have hPW : ∀ r ∈ StackWords.ranges call (Fflush.spills call),
      ChatLocalWrite en r ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) r ∧
      NumDisjoint (Alloc.sp (chatCaller en) + 1167, 1) r ∧
      0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit ∧
      ((mainBase en + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ (Alloc.sp (chatCaller en) - 8).toNat) := by
    intro r hr; unfold Fflush.spills StackWords.ranges at hr
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨⟨i, _⟩, hi, rfl⟩ := hr
    have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by rcases hi with h | h | h <;> cases h <;> decide
    have hEqI : StackWords.slot call i = (mainBase en + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
      unfold StackWords.slot; rw [hCRsp]; exact bv_sub_sub_ps _ 3360 (8 * i.val)
    have bf := pC.belowChatSp_facts (w := (StackWords.slot call i, 8)) (k := 3360 + 8 * i.val)
      (by omega) (by omega) (by dsimp only; omega) hEqI
    have hN : (StackWords.slot call i).toNat = (mainBase en + 968).toNat - (3360 + 8 * i.val) := by
      rw [hEqI]; exact pC.window.at_ (by omega)
    exact ⟨bf.1, bf.2.1, bf.2.2.1, bf.2.2.2.1, bf.2.2.2.2, by dsimp only; omega, by dsimp only; omega⟩
  have hPHigh : ∀ r ∈ StackWords.ranges call (Fflush.spills call), 0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ Memory.userLimit :=
    fun r hr => ⟨(hPW r hr).2.2.2.1, (hPW r hr).2.2.2.2.1⟩
  have pPsh := pC.afterLocalWrites hPushFr (fun r hr => (hPW r hr).1) (fun r hr => (hPW r hr).2.1) (fun r hr => (hPW r hr).2.2.1)
  have hKsP : { ({ l.initial with external := call.mem }) with external := Fflush.pushed call } = { l.initial with external := Fflush.pushed call } := rfl
  have stdioPsh := hKsP ▸ Prompt.stackWindow (s := { l.initial with external := call.mem }) stdioC hPushFr
    (pC.stackApart hPHigh)
    (fun i hi r hr => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (hPHigh r hr))
  have inputPsh := hKsP ▸ Prompt.inputAfterStack (s := { l.initial with external := call.mem }) inputC stdioC.staticIn hPushFr
    (pC.stackApart hPHigh)
    (fun i hi r hr => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (hPHigh r hr))
  have hSpentPsh := pipeSpent_eq_of_highWrites_ps (l := l) pC.window.injective hPushFr hPHigh
  have hSbkPsh : StdoutBytesKept en (Alloc.sp (chatCaller en) - 8) call.mem (Fflush.pushed call) :=
    StdoutBytesKept.of_bytes pC hPushFr.bytes (fun r hr => .inl (hPW r hr).2.2.2.2.2) (by omega)
  obtain ⟨_, eqPsh⟩ := hPushFr.eq
  obtain ⟨pClr, stdioClr, inputClr, taskClr, spentClr, sbkClr, spClr, fsClr⟩ :=
    afterClearedStdout_ps pPsh stdioPsh inputPsh (taskEntry_of_kept_lp hPushFr taskC)
  have hNatEq : native.store = Fflush.cleared (Fflush.pushed call) stdout := by rw [hStoreN, Fflush.emptyStore, hFile]
  rw [← hNatEq] at pClr stdioClr inputClr taskClr spentClr sbkClr spClr fsClr

  refine ⟨hAbi, hDfO, Public.history.empty, pClr.afterTimers hEl,
    Loop.stdioAfterTimers stdioClr hEl, Guide.windowAfterTimers hEl inputClr,
    taskEntry_afterTimers_lp hEl taskClr, ?_, stdoutBytesKept_afterTimers (hSbkPsh.trans sbkClr) hEl,
    hEl.memory.1.trans (spClr.trans (by rw [eqPsh]; rfl)),
    (fileSystem_afterTimers hEl).trans (fsClr.trans (by rw [eqPsh]))⟩
  rw [Guide.spentAfterTimers l hEl]
  exact Nat.le_trans spentClr (Nat.le_of_eq hSpentPsh)

end ProvableZdr.Llama2c.Parts.ChatLoop.FlushCall
