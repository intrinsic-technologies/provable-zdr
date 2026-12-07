import ProvableZdr.Llama2c.ChatLoop.ChatPersistent
import ProvableZdr.Llama2c.ChatLoop.FwritexDirect
import ProvableZdr.Llama2c.ChatLoop.Output.FormatterSink
import ProvableZdr.Llama2c.ChatLoop.Output.FirstAccounting
import ProvableZdr.Llama2c.ChatLoop.Output.PipeWriterCost
import ProvableZdr.Llama2c.ChatLoop.Output.PipeMemoryTimers
import ProvableZdr.Llama2c.Calls.ErrorRoom
import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields
import ProvableZdr.Llama2c.Musl.Stdio.WriteInvFields
import ProvableZdr.Llama2c.Musl.Stdio.WriteInvKernel
import ProvableZdr.Llama2c.Musl.Stdio.OutputWindow
import ProvableZdr.Llama2c.Musl.Stdio.FwritexCopyInv
import ProvableZdr.Llama2c.Musl.Fmt.Print.WriterUse

/-! Reusable stdout writer admission and invariant transport:
    - `stdioInv_of_stdout_update` transports `PipeStdioInv` across any same-space
      update whose writes are confined to stack (`≥ 0x419000`), `stdout` FILE,
      `stdout` buffer (`0x417c00..0x418008`), or `errno` (`0x4180ac`);
    - `stdoutFileRep_of_flags`, `stdoutFitting_state`, `stdoutPipeWrite_state`,
      and `stdoutFirstProbe_state` maintain `ChatPersistent`, `PipeStdioInv`,
      `PipeInputWindow`, `Output.pipeContents`, `Loop.pipeSpent`, and
      caller-frame preservation above `rsp`;
    - `ChatPersistent.writerScratch`, `ChatPersistent.writerEntry`, and
      `ChatPersistent.firstProbeRoom` admit `__stdio_write` and `__stdout_write`
      from `ChatPersistent` + `PipeStdioInv`;
    - `stdoutWriterChoice` and `stdoutFwritexUse` package `Fmt.Print.WriterUse`
      for `Fwritex.stdoutWriterSpec` on newline-free chunks. -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls Output
open Musl.Fmt (FileSink)
open Musl.Fmt.Print (WriterChoice WriterUse SuccessfulBytes clearFile)

/-- A write range confined to chat's active stack (`≥ 0x419000`), `stdout`'s
    FILE struct, `stdout`'s 1032-byte buffer slot, or musl's `errno` word. -/
def StdoutWriteRange (w : Range) : Prop :=
  (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) ∨
  Within w (stdout, Musl.Stdio.fileBytes) ∨
  Within w (0x417c00, 1032) ∨
  Within w (0x4180ac, 4)

/-- Every byte outside `stdout`'s FILE/buffer, `errno`, and chat's active stack
    below `sp` is preserved from `m` to `m'`. -/
def StdoutBytesKept (entry : KernelState) (sp : Ptr) (m m' : KernelData) : Prop :=
  ∀ x : Ptr, x.toNat < Memory.userLimit →
    (x.toNat < (mainBase entry + 968).toNat - 32712 ∨ sp.toNat ≤ x.toNat) →
    NumDisjoint (x, 1) (stdout, Musl.Stdio.fileBytes) →
    NumDisjoint (x, 1) (0x417c00, 1032) →
    NumDisjoint (x, 1) (0x4180ac, 4) →
    memByte m' x = memByte m x

theorem StdoutBytesKept.refl (entry : KernelState) (sp : Ptr) (m : KernelData) :
    StdoutBytesKept entry sp m m :=
  fun _ _ _ _ _ _ => rfl

theorem StdoutBytesKept.trans {entry sp m1 m2 m3}
    (h1 : StdoutBytesKept entry sp m1 m2) (h2 : StdoutBytesKept entry sp m2 m3) :
    StdoutBytesKept entry sp m1 m3 :=
  fun x h1' h2' h3 h4 h5 => (h2 x h1' h2' h3 h4 h5).trans (h1 x h1' h2' h3 h4 h5)

theorem StdoutBytesKept.mono {entry sp1 sp2 m m'} (hle : sp1.toNat ≤ sp2.toNat)
    (h : StdoutBytesKept entry sp1 m m') : StdoutBytesKept entry sp2 m m' :=
  fun x h1 h2 h3 h4 h5 => h x h1 (h2.imp id (fun hge => Nat.le_trans hle hge)) h3 h4 h5

theorem StdoutBytesKept.above {l entry sp m m'} (p : ChatPersistent l entry m)
    (hLo : (mainBase entry + 968).toNat - 32712 ≤ sp.toNat)
    (h : StdoutBytesKept entry sp m m') :
    ∀ x : Ptr, sp.toNat ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x := by
  have hSb := p.layout.stackBase
  have hOut : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have hBuf : (0x417c00 : BitVec 64).toNat + 1032 ≤ 0x419000 := by decide
  have hErr : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
  intro x hge hlt
  exact h x hlt (.inr hge)
    (.inr (Nat.le_trans hOut (by dsimp only; omega)))
    (.inr (Nat.le_trans hBuf (by dsimp only; omega)))
    (.inr (Nat.le_trans hErr (by dsimp only; omega)))

theorem StdoutBytesKept.of_bytes {l entry sp m m'} {W : List Range}
    (p : ChatPersistent l entry m)
    (hBytes : ∀ x : Ptr, x.toNat < Memory.userLimit → (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x)
    (hW : ∀ w ∈ W,
      ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ sp.toNat) ∨
      Within w (stdout, Musl.Stdio.fileBytes) ∨
      Within w (0x417c00, 1032) ∨
      Within w (0x4180ac, 4))
    (hSpLim : sp.toNat ≤ Memory.userLimit) :
    StdoutBytesKept entry sp m m' := by
  have limOut : stdout.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
  have limBuf : (0x417c00 : BitVec 64).toNat + 1032 ≤ Memory.userLimit := by decide
  have limErr : (0x4180ac : BitVec 64).toNat + 4 ≤ Memory.userLimit := by decide
  intro x hlt hSt hOut hBuf hErr
  apply hBytes x hlt
  intro w hw
  rcases hW w hw with hS | hO | hB | hE
  · apply p.window.injective.apart (by omega) (by omega)
    rcases hSt with hL | hR
    · exact .inl (by dsimp only; omega)
    · exact .inr (by dsimp only; omega)
  · exact p.window.injective.apart (by omega) (Nat.le_trans hO.2 limOut)
      (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hO hOut)
  · exact p.window.injective.apart (by omega) (Nat.le_trans hB.2 limBuf)
      (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hB hBuf)
  · exact p.window.injective.apart (by omega) (Nat.le_trans hE.2 limErr)
      (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hE hErr)

theorem StdoutBytesKept.of_local_stdout {entry} {sp : Ptr} {w : Range}
    (hLoc : ChatLocalWrite entry w) (hOut : StdoutWriteRange w) (hLe : w.1.toNat + w.2 ≤ sp.toNat) :
    ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ sp.toNat) ∨
    Within w (stdout, Musl.Stdio.fileBytes) ∨
    Within w (0x417c00, 1032) ∨
    Within w (0x4180ac, 4) := by
  rcases hOut with hSt | hO | hB | hE
  · rcases hLoc with ⟨lo, _, hlo, _, hwLo, _, _⟩ | hStat
    · exact .inl ⟨by omega, hLe⟩
    · exfalso
      rcases hStat with h1 | h2 | h3 | h4 | h5 | h6
      · have := h1.2; dsimp only at this
        have : stdin.toNat + Musl.Stdio.fileBytes < 0x419000 := by decide
        omega
      · have := h2.2; dsimp only at this
        have : stdout.toNat + Musl.Stdio.fileBytes < 0x419000 := by decide
        omega
      · have := h3.2; dsimp only at this
        have : stderr.toNat + Musl.Stdio.fileBytes < 0x419000 := by decide
        omega
      · have := h4.2; dsimp only at this
        have : (0x4177e0 : BitVec 64).toNat + 1032 < 0x419000 := by decide
        omega
      · have := h5.2; dsimp only at this
        have : (0x417c00 : BitVec 64).toNat + 1032 < 0x419000 := by decide
        omega
      · have := h6.2; dsimp only at this
        have : (0x4180ac : BitVec 64).toNat + 4 < 0x419000 := by decide
        omega
  · exact .inr (.inl hO)
  · exact .inr (.inr (.inl hB))
  · exact .inr (.inr (.inr hE))

/-- Transport `HeapInv (heapEnv l) m H` and all live allocation bytes across
    any same-space, same-filesystem transition preserving `StdoutBytesKept`. -/
theorem StdoutBytesKept.heapInv {l entry sp m m' H}
    (p : ChatPersistent l entry m)
    (inv : HeapInv (heapEnv l) m H)
    (hSp : m'.currentSpace? = m.currentSpace?)
    (hFs : m'.fileSystem = m.fileSystem)
    (hKept : StdoutBytesKept entry sp m m')
    (hSpHi : sp.toNat ≤ (mainBase entry + 968).toNat + 56) :
    HeapInv (heapEnv l) m' H ∧ BytesKept m m' H.allocs := by
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, hSp]
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have baseWin := p.window.base
  obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
  rw [baseWin] at fxLo fxHi
  have self (x : Range) : Within x x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have offStatic {w : Range} (hwData : Within w (0x416fa0, 0x1220))
      (hwCtx : NumDisjoint (ctxAddr, ctxSize) w)
      (hwStat : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range w) :
      OffHeapRange H w :=
    ⟨Nat.le_trans hwData.2 (by decide),
     fun r hr => NumDisjoint.within (self r.range) hwData (inv.1.regionsForeign r hr _ p.layout.dataSeg),
     hwCtx, hwStat⟩
  have offStack : OffHeapRange H ((mainBase entry + 968) - BitVec.ofNat 64 32712, 32768) := by
    refine ⟨by rw [baseWin]; omega, fun r hr => ?_, ?_, ?_⟩
    · exact NumDisjoint.within (self r.range) (by unfold Within; rw [baseWin]; omega)
        (inv.1.regionsForeign r hr fx hfx)
    · left; change 0x417400 + 0x3a0 ≤ _; rw [baseWin]; omega
    · intro f hf
      have all : ∀ f ∈ rodataFields ++ globalFields, f.addr.toNat + f.width ≤ 0x419000 := by decide +kernel
      have := all f hf; left; change f.addr.toNat + f.width ≤ _; rw [baseWin]; omega
  have offOut : OffHeapRange H (stdout, Musl.Stdio.fileBytes) :=
    offStatic (by unfold Within; decide) (by unfold NumDisjoint; decide)
      (by intro f hf
          have all : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (stdout, Musl.Stdio.fileBytes) := by
            unfold NumDisjoint; decide +kernel
          exact all f hf)
  have offBuf : OffHeapRange H (0x417c00, 1032) :=
    offStatic (by unfold Within; decide) (by unfold NumDisjoint; decide)
      (by intro f hf
          have all : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (0x417c00, 1032) := by
            unfold NumDisjoint; decide +kernel
          exact all f hf)
  have offErr : OffHeapRange H (0x4180ac, 4) :=
    offStatic (by unfold Within; decide) (by unfold NumDisjoint; decide)
      (by intro f hf
          have all : ∀ f ∈ rodataFields ++ globalFields, NumDisjoint f.range (0x4180ac, 4) := by
            unfold NumDisjoint; decide +kernel
          exact all f hf)
  have byteEq {a : Ptr} {n : Nat} (hLowA : a.toNat + n ≤ Memory.userLimit)
      (hSt : NumDisjoint (a, n) ((mainBase entry + 968) - BitVec.ofNat 64 32712, 32768))
      (hOut : NumDisjoint (a, n) (stdout, Musl.Stdio.fileBytes))
      (hBuf : NumDisjoint (a, n) (0x417c00, 1032))
      (hErr : NumDisjoint (a, n) (0x4180ac, 4)) :
      ∀ i < n, memByte m' (a + BitVec.ofNat 64 i) = memByte m (a + BitVec.ofNat 64 i) := by
    intro i hi
    have addr := toNat_add_ofNat hLowA hi
    have subW : Within (a + BitVec.ofNat 64 i, 1) (a, n) := by unfold Within; dsimp only; rw [addr]; omega
    apply hKept (a + BitVec.ofNat 64 i) (by omega)
    · rcases hSt with hL | hR
      · left; dsimp only at hL; rw [baseWin] at hL; omega
      · right; dsimp only at hR; rw [baseWin] at hR; omega
    · exact NumDisjoint.within subW (self _) hOut
    · exact NumDisjoint.within subW (self _) hBuf
    · exact NumDisjoint.within subW (self _) hErr
  have rdOf {a n} (h : Readable m a n) : Readable m' a n := ⟨h.1, Accessible.of_space' view h.2⟩
  have wrOf {a n} (h : Writable (heapEnv l).code m a n) : Writable (heapEnv l).code m' a n :=
    ⟨h.1, Accessible.of_space' view h.2.1, fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  have inv' : HeapInv (heapEnv l) m' H := by
    refine ⟨inv.1, ⟨?_, fun r hr hk => ⟨rdOf (inv.2.1.rw r hr hk).1, wrOf (inv.2.1.rw r hr hk).2⟩,
      ⟨rdOf inv.2.1.ctxRW.1, wrOf inv.2.1.ctxRW.2⟩⟩,
      ⟨by rw [view]; exact inv.2.2.budget,
       fun r hr x hx1 hx2 bp off hloc => by rw [hFs]; rw [view] at hloc; exact inv.2.2.noFile r hr x hx1 hx2 bp off hloc,
       fun r hr x hx1 hx2 => by rw [view]; exact inv.2.2.regionsAnon r hr x hx1 hx2,
       fun x hx => by obtain ⟨hp, hm⟩ := inv.2.2.foreignMapped x hx; exact ⟨hp, fun i hi => by rw [view]; exact hm i hi⟩,
       fun s hs => inv.2.2.brk s (hSp ▸ hs)⟩⟩
    intro f hf
    obtain ⟨hrd, hval⟩ := inv.2.1.fields f hf
    refine ⟨rdOf hrd, ?_⟩
    have heq : memLoad m' f.addr (8 * f.width) = memLoad m f.addr (8 * f.width) :=
      memLoad_congr fun i hi => byteEq hrd.1
        (Llama2c.Calls.fieldApart inv.1.layout offStack hf)
        (Llama2c.Calls.fieldApart inv.1.layout offOut hf)
        (Llama2c.Calls.fieldApart inv.1.layout offBuf hf)
        (Llama2c.Calls.fieldApart inv.1.layout offErr hf) i (by omega)
    rw [heq]; exact hval
  have keptAllocs : BytesKept m m' H.allocs := by
    intro a ha i hi
    obtain ⟨r, hr, _, hlo, hhi⟩ := inv.1.allocsGroup a ha
    have aLim : a.1.toNat + a.2 ≤ Memory.userLimit :=
      Nat.le_trans hhi (inv.1.regionsLow r hr)
    have aSub : Within a r.range := ⟨hlo, hhi⟩
    have dSt := NumDisjoint.within aSub
      (show Within ((mainBase entry + 968) - BitVec.ofNat 64 32712, 32768) fx by
        unfold Within; dsimp only; rw [baseWin]; omega)
      (inv.1.regionsForeign r hr fx hfx)
    have dData := NumDisjoint.within aSub (self _) (inv.1.regionsForeign r hr _ p.layout.dataSeg)
    exact byteEq aLim dSt
      (NumDisjoint.within (self a) (show Within (stdout, Musl.Stdio.fileBytes) (0x416fa0, 0x1220) by unfold Within; decide) dData)
      (NumDisjoint.within (self a) (show Within (0x417c00, 1032) (0x416fa0, 0x1220) by unfold Within; decide) dData)
      (NumDisjoint.within (self a) (show Within (0x4180ac, 4) (0x416fa0, 0x1220) by unfold Within; decide) dData) i hi
  exact ⟨inv', keptAllocs⟩

private theorem stdoutWriteRange_disj {w : Range} (hw : StdoutWriteRange w)
    {a : Ptr} {n : Nat}
    (hHi : a.toNat + n ≤ 0x419000)
    (hOut : NumDisjoint (a, n) (stdout, Musl.Stdio.fileBytes))
    (hBuf : NumDisjoint (a, n) (0x417c00, 1032))
    (hErr : NumDisjoint (a, n) (0x4180ac, 4)) :
    w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (a, n) w := by
  have limOut : stdout.toNat + Musl.Stdio.fileBytes ≤ Memory.userLimit := by decide
  have limBuf : (0x417c00 : BitVec 64).toNat + 1032 ≤ Memory.userLimit := by decide
  have limErr : (0x4180ac : BitVec 64).toNat + 4 ≤ Memory.userLimit := by decide
  rcases hw with hSt | hO | hB | hE
  · exact ⟨hSt.2, .inl (by change a.toNat + n ≤ w.1.toNat; omega)⟩
  · exact ⟨Nat.le_trans hO.2 limOut, NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hO hOut⟩
  · exact ⟨Nat.le_trans hB.2 limBuf, NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hB hBuf⟩
  · exact ⟨Nat.le_trans hE.2 limErr, NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hE hErr⟩

private theorem stdoutWriteRange_staticFacts :
    ∀ u ∈ ([(stdin, Musl.Stdio.fileBytes), (0x4177e8, 1024), (stderr, Musl.Stdio.fileBytes),
      (0x416fc8, 8), (0x417108, 8), (0x416fd0, 8), (0x417208, 8), (0x416fc0, 8), (0x417008, 8),
      (0x417361, 1), (0x417363, 1), (0x4177b8, 4), (0x4177c0, 8)] : List Range),
      u.1.toNat + u.2 ≤ 0x419000 ∧
        NumDisjoint u (stdout, Musl.Stdio.fileBytes) ∧
        NumDisjoint u (0x417c00, 1032) ∧
        NumDisjoint u (0x4180ac, 4) := by
  unfold NumDisjoint; decide +kernel

private theorem sub_sub_ofNat_eq' (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem memLoad_eq_of_bytes {m m' : KernelData} {a : Ptr} {bits : Nat}
    (h : ∀ i < bits / 8, memByte m' (a + BitVec.ofNat 64 i) = memByte m (a + BitVec.ofNat 64 i)) :
    memLoad m' a bits = memLoad m a bits :=
  memLoad_congr h

private theorem mainBase_usrSent_eq' (entry : KernelState) :
    Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
  rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega

private theorem pipes_afterTimers {k m : KernelData} (t : TimersExpired k m) :
    m.pipes = k.pipes := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem memByte_eq_of_memLoad8 {m m' : KernelData} {x : Ptr}
    (h : memLoad m' x 8 = memLoad m x 8) : memByte m' x = memByte m x := by
  have e1 : memLoad m' x 8 = (memByte m' x).toBitVec := by simp [memLoad, List.range, List.range.loop]
  have e2 : memLoad m x 8 = (memByte m x).toBitVec := by simp [memLoad, List.range, List.range.loop]
  rw [e1, e2] at h
  exact UInt8.eq_of_toBitVec_eq h

private theorem memByte_afterTimers {k m : KernelData} (t : TimersExpired k m) (x : Ptr) :
    memByte m x = memByte k x := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem memLoad_afterTimers {k m : KernelData} (t : TimersExpired k m) (a : Ptr) (n : Nat) :
    memLoad m a n = memLoad k a n := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem fileRep_afterTimers {k m p kind} (t : TimersExpired k m) (h : FileRep k p kind) :
    FileRep m p kind := by
  induction t with
  | refl => exact h
  | expire _ _ _ _ _ ih =>
    exact ih {
      nonnull := h.nonnull
      readable := h.readable
      writable := h.writable
      descriptor := h.descriptor
      getlnUnused := h.getlnUnused
      lock := h.lock
      stderrLbf := h.stderrLbf
      flags := h.flags
      callbacks := h.callbacks
      buf := h.buf
      size := h.size
      bufLow := h.bufLow
      bufRead := h.bufRead
      bufWrite := h.bufWrite
      readBounds := h.readBounds
      writeBounds := h.writeBounds
      noPendingWrite := h.noPendingWrite
      noPendingRead := h.noPendingRead
    }

private theorem pipeFrame_afterTimers {l k m} (t : TimersExpired k m)
    (pf : PipeFrame l { l.initial with external := k }) :
    PipeFrame l { l.initial with external := m } := by
  induction t with
  | refl => exact pf
  | expire tm found kind _ _ ih => exact ih (Main.BuildTokenizerSampler.pipeFrameAfterExpiry _ tm pf found kind)

private theorem pipeFrame_afterPhase {l k m} (ph : PhaseChanged k m l.tid)
    (pf : PipeFrame l { l.initial with external := k }) :
    PipeFrame l { l.initial with external := m } := by
  obtain ⟨task, p, found, _, _, rfl⟩ := ph
  have descEq (fd : DescriptorNumber) :
      LinuxUserPrelude.descriptorFile? { l.initial with external := k.setTask l.tid { task with phase := p } } l.tid fd =
      LinuxUserPrelude.descriptorFile? { l.initial with external := k } l.tid fd := by
    unfold LinuxUserPrelude.descriptorFile?
    simp only [task?_setTask, found, ↓reduceIte]; rfl
  have idEq (fd : DescriptorNumber) :
      descriptionId? { l.initial with external := k.setTask l.tid { task with phase := p } } l.tid fd =
      descriptionId? { l.initial with external := k } l.tid fd := by
    unfold descriptionId?
    simp only [task?_setTask, found, ↓reduceIte]; rfl
  exact ⟨(descEq 0).trans pf.stdin, (descEq 1).trans pf.stdout, (descEq 2).trans pf.stderr,
    fun fd h => (idEq fd).trans (pf.identities fd h), pf.source, pf.closed, pf.sink, pf.reader⟩

private theorem pipeFrame_of_kept {l m m' W}
    (pf : PipeFrame l { l.initial with external := m })
    (fr : KeptBytes m m' W) :
    PipeFrame l { l.initial with external := m' } := by
  obtain ⟨_, eq⟩ := fr.eq
  rw [eq]
  exact ⟨pf.stdin, pf.stdout, pf.stderr, pf.identities, pf.source, pf.closed, pf.sink, pf.reader⟩

/-- Transport `PipeStdioInv` across any same-space update whose writes satisfy
    `StdoutWriteRange`, given the new `stdout` `FileRep`, `PipeFrame`,
    `StdinWindow`, and `pipeSpent` budget. -/
theorem stdioInv_of_stdout_update {l entry H m m'} {W : List Range}
    (old : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (p : ChatPersistent l entry m)
    (sp : m'.currentSpace? = m.currentSpace?)
    (pipes' : PipeFrame l { l.initial with external := m' })
    (outRep' : FileRep m' stdout .stdout)
    (input' : StdinWindow l { l.initial with external := m' })
    (budget' : Loop.pipeSpent l m' ≤ Spec.Llama2c.outMax)
    (hW : ∀ w ∈ W, StdoutWriteRange w)
    (bytesOut : ∀ x, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x) :
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } := by
  have oldIn : FileRep m stdin .stdin := old.staticIn
  have oldErr : FileRep m stderr .stderr := old.staticErr
  have oldRefs : ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
      (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (Ptr × Ptr)),
      Readable m pair.1 8 ∧ memLoad m pair.1 64 = pair.2 := old.references
  have oldLbf : field m stderr 144 32 = -1 := old.stderrLbf
  have oldNt : Readable m 0x417361 1 ∧ memLoad m 0x417361 8 = 0 := old.noThreads
  have oldNl : Readable m 0x417363 1 ∧ memLoad m 0x417363 8 = 0 := old.needLocks
  have oldLl : Readable m 0x4177b8 4 ∧ memLoad m 0x4177b8 32 = 0 := old.listLock
  have oldLh : Readable m 0x4177c0 8 ∧ Writable Img.code m 0x4177c0 8 := old.listHead
  have oldLk : memLoad m 0x4177c0 64 = 0 := old.links
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, sp]
  have rdOf {a : Ptr} {n : Nat} (h : Readable m a n) : Readable m' a n :=
    ⟨h.1, Accessible.of_space' view h.2⟩
  have wrOf {a : Ptr} {n : Nat} (h : Writable Img.code m a n) : Writable Img.code m' a n :=
    ⟨h.1, Accessible.of_space' view h.2.1, fun x hx => Apart.of_space' view (h.2.2 x hx)⟩
  have loadDisj {a : Ptr} {bits : Nat} (hHi : a.toNat + bits / 8 ≤ 0x419000)
      (hOut : NumDisjoint (a, bits / 8) (stdout, Musl.Stdio.fileBytes))
      (hBuf : NumDisjoint (a, bits / 8) (0x417c00, 1032))
      (hErr : NumDisjoint (a, bits / 8) (0x4180ac, 4)) :
      memLoad m' a bits = memLoad m a bits := by
    have low : a.toNat + bits / 8 ≤ Memory.userLimit := Nat.le_trans hHi (by decide)
    apply memLoad_eq_of_bytes
    intro i hi
    have addr := toNat_add_ofNat low hi
    apply bytesOut (a + BitVec.ofNat 64 i) (by omega)
    intro w hw
    have d := stdoutWriteRange_disj (hW w hw) hHi hOut hBuf hErr
    apply p.window.injective.apart (by rw [addr]; omega) d.1
    rcases d.2 with d1 | d2
    · exact .inl (by change (a + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; rw [addr]; change a.toNat + bits / 8 ≤ w.1.toNat at d1; omega)
    · exact .inr (by change w.1.toNat + w.2 ≤ (a + BitVec.ofNat 64 i).toNat; rw [addr]; change w.1.toNat + w.2 ≤ a.toNat at d2; omega)
  have loadSub {u : Range} (hu : u ∈ ([(stdin, Musl.Stdio.fileBytes), (0x4177e8, 1024), (stderr, Musl.Stdio.fileBytes),
      (0x416fc8, 8), (0x417108, 8), (0x416fd0, 8), (0x417208, 8), (0x416fc0, 8), (0x417008, 8),
      (0x417361, 1), (0x417363, 1), (0x4177b8, 4), (0x4177c0, 8)] : List Range))
      {off bits : Nat} (hpos : 0 < bits / 8) (fit : off + bits / 8 ≤ u.2) :
      field m' u.1 off bits = field m u.1 off bits := by
    have sf := stdoutWriteRange_staticFacts u hu
    have aEq := toNat_add_ofNat (a := u.1) (n := u.2) (Nat.le_trans sf.1 (by decide)) (show off < u.2 by omega)
    have subW : Within (u.1 + BitVec.ofNat 64 off, bits / 8) u := by unfold Within; dsimp only; rw [aEq]; omega
    exact loadDisj (by rw [aEq]; omega)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.1)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.1)
      (NumDisjoint.within subW ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.2)
  have loadExact {a : Ptr} {bits : Nat}
      (hu : (a, bits / 8) ∈ ([(stdin, Musl.Stdio.fileBytes), (0x4177e8, 1024), (stderr, Musl.Stdio.fileBytes),
        (0x416fc8, 8), (0x417108, 8), (0x416fd0, 8), (0x417208, 8), (0x416fc0, 8), (0x417008, 8),
        (0x417361, 1), (0x417363, 1), (0x4177b8, 4), (0x4177c0, 8)] : List Range)) :
      memLoad m' a bits = memLoad m a bits := by
    have sf := stdoutWriteRange_staticFacts (a, bits / 8) hu
    exact loadDisj sf.1 sf.2.1 sf.2.2.1 sf.2.2.2
  have inRep' : FileRep m' stdin .stdin :=
    oldIn.words (rdOf oldIn.readable) (wrOf oldIn.writable)
      (rdOf oldIn.bufRead) (wrOf oldIn.bufWrite)
      (fun off bits member => loadSub (u := (stdin, Musl.Stdio.fileBytes)) (.head _)
        (repWordsFit _ member).1 (repWordsFit _ member).2)
  have errRep' : FileRep m' stderr .stderr :=
    oldErr.words (rdOf oldErr.readable) (wrOf oldErr.writable)
      (rdOf oldErr.bufRead) (wrOf oldErr.bufWrite)
      (fun off bits member => loadSub (u := (stderr, Musl.Stdio.fileBytes)) (.tail _ (.tail _ (.head _)))
        (repWordsFit _ member).1 (repWordsFit _ member).2)
  have refs' : ∀ pair ∈ ([(0x416fc8, stdin), (0x417108, stdin), (0x416fd0, stdout),
      (0x417208, stdout), (0x416fc0, stderr), (0x417008, stderr)] : List (Ptr × Ptr)),
      Readable m' pair.1 8 ∧ memLoad m' pair.1 64 = pair.2 := by
    intro pair hpair
    have oldR := oldRefs pair hpair
    refine ⟨rdOf oldR.1, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (loadExact (a := 0x416fc8) (bits := 64) (.tail _ (.tail _ (.tail _ (.head _))))).trans oldR.2
    · exact (loadExact (a := 0x417108) (bits := 64) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans oldR.2
    · exact (loadExact (a := 0x416fd0) (bits := 64) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans oldR.2
    · exact (loadExact (a := 0x417208) (bits := 64) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).trans oldR.2
    · exact (loadExact (a := 0x416fc0) (bits := 64) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))).trans oldR.2
    · exact (loadExact (a := 0x417008) (bits := 64) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))).trans oldR.2
  have lbf' : field m' stderr 144 32 = -1 :=
    (loadSub (u := (stderr, Musl.Stdio.fileBytes)) (.tail _ (.tail _ (.head _)))
      (by decide) (by decide)).trans oldLbf
  have nt' : Readable m' 0x417361 1 ∧ memLoad m' 0x417361 8 = 0 :=
    ⟨rdOf oldNt.1, (loadExact (a := 0x417361) (bits := 8)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))).trans oldNt.2⟩
  have nl' : Readable m' 0x417363 1 ∧ memLoad m' 0x417363 8 = 0 :=
    ⟨rdOf oldNl.1, (loadExact (a := 0x417363) (bits := 8)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))).trans oldNl.2⟩
  have ll' : Readable m' 0x4177b8 4 ∧ memLoad m' 0x4177b8 32 = 0 :=
    ⟨rdOf oldLl.1, (loadExact (a := 0x4177b8) (bits := 32)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))).trans oldLl.2⟩
  have lh' : Readable m' 0x4177c0 8 ∧ Writable Img.code m' 0x4177c0 8 :=
    ⟨rdOf oldLh.1, wrOf oldLh.2⟩
  have lk' : Linked m' 0 (memLoad m' 0x4177c0 64) [] := by
    change memLoad m' 0x4177c0 64 = 0
    exact (loadExact (a := 0x4177c0) (bits := 64)
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))).trans oldLk
  exact {
    staticIn := inRep'
    staticOut := outRep'
    staticErr := errRep'
    references := refs'
    pipes := pipes'
    stderrLbf := lbf'
    noThreads := nt'
    needLocks := nl'
    listLock := ll'
    listHead := lh'
    links := lk'
    distinct := .nil
    kinds := .nil
    two := by decide
    heapFiles := by simp
    slotsApart := by simp
    staticApart := by simp
    input := input'
    budget := budget'
  }

/-- Transport `FileRep m stdout .stdout` across a flags-word store preserving
    `flags &&& ~~~48`. -/
theorem stdoutFileRep_of_flags {m : KernelData} (rep : FileRep m stdout .stdout)
    (acc : FileAccess m stdout) (val : BitVec 32)
    (mask : val &&& ~~~48 = memLoad m stdout 32 &&& ~~~48) :
    FileRep (memStore m stdout val) stdout .stdout ∧
      Musl.Stdio.pending (memStore m stdout val) stdout = Musl.Stdio.pending m stdout := by
  have fr := KeptBytes.store m stdout val
  have keep (off bits : Nat) (lo : 8 ≤ off) (nz : 0 < bits / 8) (hi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field (memStore m stdout val) stdout off bits = field m stdout off bits := by
    apply fr.load (acc.readAt off _ hi nz).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    simpa using acc.apartAt off _ 0 4 hi (by decide) nz (by decide) (.inr (by omega))
  have wr0 : Writable Img.code m stdout 4 := by simpa using acc.writeAt 0 4 (by decide) (by decide)
  have eq0 := memLoad_memStore_kernel Img.code m stdout (by decide) (by decide) val wr0
  refine ⟨rep.ofFieldsWithFlags fr.space
    (by have target : memLoad m stdout 32 &&& ~~~48 = FileKind.stdout.baseFlags := by simpa [field] using rep.flags
        simpa [field, eq0] using mask.trans target)
    (fun off bits h => keep off bits h.1 h.2.1 h.2.2), ?_⟩
  simp only [Musl.Stdio.pending, keep 40 64 (by decide) (by decide) (by decide),
    keep 56 64 (by decide) (by decide) (by decide)]

/-- `FileAccess` for `stdout` from `FileRep` and `ChatPersistent`. -/
theorem ChatPersistent.stdoutAccess {l entry m} (p : ChatPersistent l entry m)
    (rep : FileRep m stdout .stdout) : FileAccess m stdout :=
  ⟨rep.readable, rep.writable, fun x y _ _ => p.window.injective x y trivial trivial⟩

/-! ### Fitting buffered `__fwritex` state transport -/

private theorem pipeInputWindow_of_stdout_writes {l entry m m' remaining} {W : List Range}
    (p : ChatPersistent l entry m)
    (inRep : FileRep m stdin .stdin)
    (input : PipeInputWindow l { l.initial with external := m } remaining)
    (sp : m'.currentSpace? = m.currentSpace?)
    (pipesEq : m'.pipe? l.ports.source = m.pipe? l.ports.source)
    (hW : ∀ w ∈ W, StdoutWriteRange w)
    (bytesOut : ∀ x, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x) :
    PipeInputWindow l { l.initial with external := m' } remaining := by
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, sp]
  have loadSt {a : Ptr} {bits : Nat} (hHi : a.toNat + bits / 8 ≤ 0x419000)
      (hOut : NumDisjoint (a, bits / 8) (stdout, Musl.Stdio.fileBytes))
      (hBuf : NumDisjoint (a, bits / 8) (0x417c00, 1032))
      (hErr : NumDisjoint (a, bits / 8) (0x4180ac, 4)) :
      memLoad m' a bits = memLoad m a bits := by
    have low : a.toNat + bits / 8 ≤ Memory.userLimit := Nat.le_trans hHi (by decide)
    apply memLoad_eq_of_bytes
    intro i hi
    have addr := toNat_add_ofNat low hi
    apply bytesOut (a + BitVec.ofNat 64 i) (by omega)
    intro w hw
    have d := stdoutWriteRange_disj (hW w hw) hHi hOut hBuf hErr
    apply p.window.injective.apart (by rw [addr]; omega) d.1
    rcases d.2 with d1 | d2
    · exact .inl (by change (a + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; rw [addr]; change a.toNat + bits / 8 ≤ w.1.toNat at d1; omega)
    · exact .inr (by change w.1.toNat + w.2 ≤ (a + BitVec.ofNat 64 i).toNat; rw [addr]; change w.1.toNat + w.2 ≤ a.toNat at d2; omega)
  have h8 : field m' stdin 8 64 = field m stdin 8 64 :=
    loadSt (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)
  have h16 : field m' stdin 16 64 = field m stdin 16 64 :=
    loadSt (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)
  obtain ⟨xs, bytes, queue⟩ := input
  refine ⟨xs, ⟨?_, ?_, ?_⟩, ?_⟩
  · change (field m' stdin 16 64).toNat = (field m' stdin 8 64).toNat + xs.length
    rw [h8, h16]; exact bytes.extent
  · intro ne
    change Readable m' (field m' stdin 8 64) xs.length
    rw [h8]
    have rd := bytes.readable ne
    exact ⟨rd.1, Accessible.of_space' view rd.2⟩
  · intro i hi
    change memLoad m' (field m' stdin 8 64 + BitVec.ofNat 64 i) 8 = _
    rw [h8]
    have hlt : (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat := by
      have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := bytes.extent
      omega
    have hBound : (field m stdin 8 64 + BitVec.ofNat 64 i).toNat + 1 ≤ 0x419000 :=
      ChatPersistent.stdinLiveByteBound inRep hlt
    have hSub : Within (field m stdin 8 64 + BitVec.ofNat 64 i, 1) (0x4177e8, 1024) := by
      rcases inRep.readBounds with ⟨z0, z1⟩ | ⟨r1, r2, r3⟩
      · rw [z0, z1] at hlt; simp at hlt
      · have aEq : (field m stdin 8 64 + BitVec.ofNat 64 i).toNat = (field m stdin 8 64).toNat + i := by
          have rd := bytes.readable (by intro e; simp [e] at hi)
          exact toNat_add_ofNat rd.1 hi
        have hBufEq : (FileKind.buffer stdin .stdin).toNat = (0x4177e8 : BitVec 64).toNat := by
          unfold FileKind.buffer; decide
        have hCapEq : FileKind.stdin.capacity = 1024 := rfl
        unfold Within; dsimp only; rw [aEq]; omega
    have sf := stdoutWriteRange_staticFacts (0x4177e8, 1024) (by simp)
    have eqB := loadSt (bits := 8) hBound
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.1)
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.1)
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.2)
    exact eqB.trans (bytes.bytes i hi)
  · simpa only [Spec.Llama2c.pipeBytes, pipesEq] using queue

private theorem setup_stdout_state {c} (rep : FileRep c.mem stdout .stdout)
    (hFile : Fwritex.fp c = stdout) (hEntry : Fwritex.Entry c) :
    FileRep (Fwritex.setup c) stdout .stdout ∧
      Musl.Stdio.pending (Fwritex.setup c) stdout = Musl.Stdio.pending c.mem stdout ∧
      memLoad (Fwritex.setup c) stdout 32 = memLoad c.mem stdout 32 ∧
      (Fwritex.limit c = 0 → Musl.Stdio.pending c.mem stdout = 0 ∧
        field (Fwritex.setup c) stdout 56 64 = 0x417c08 ∧
        field (Fwritex.setup c) stdout 40 64 = 0x417c08 ∧
        field (Fwritex.setup c) stdout 32 64 = 0x418008) := by
  have acc0 : FileAccess c.mem stdout := hFile ▸ hEntry.file
  have pFr := Fwritex.pushFrame c
  have pField (off bits : Nat) (hpos : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field (Fwritex.pushed c) stdout off bits = field c.mem stdout off bits := by
    simpa [hFile] using Fwritex.pushedField hEntry off bits hpos hhi
  have pushRep : FileRep (Fwritex.pushed c) stdout .stdout :=
    rep.words (pFr.readable rep.readable) (pFr.writable rep.writable)
      (pFr.readable rep.bufRead) (pFr.writable rep.bufWrite)
      (fun off bits hm => pField off bits (repWordsFit _ hm).1 (repWordsFit _ hm).2)
  have pushPend : Musl.Stdio.pending (Fwritex.pushed c) stdout = Musl.Stdio.pending c.mem stdout := by
    simp only [Musl.Stdio.pending, pField 40 64 (by decide) (by decide), pField 56 64 (by decide) (by decide)]
  have pushFlag : memLoad (Fwritex.pushed c) stdout 32 = memLoad c.mem stdout 32 := by
    simpa [field] using pField 0 32 (by decide) (by decide)
  by_cases hZero : Fwritex.limit c = 0
  · have hPend0 : Musl.Stdio.pending c.mem stdout = 0 := by
      rcases rep.writeBounds with ⟨hb, hp, _⟩ | ⟨h1, h2, h3, _⟩
      · unfold Musl.Stdio.pending; rw [hb, hp]; simp
      · have hz : field c.mem stdout 32 64 = 0 := hFile ▸ hZero
        rw [hz] at h3
        have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by
          unfold FileKind.buffer; decide
        rw [hBuf] at h1
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        rw [h0] at h3; omega
    have plFr := KeptBytes.store (Fwritex.pushed c) (Fwritex.childSlot c) Fwritex.modePC
    have plField (off bits : Nat) (hpos : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
        field (Fwritex.modeLink c (Fwritex.pushed c)) stdout off bits = field (Fwritex.pushed c) stdout off bits := by
      apply plFr.load ((WriteRequest.fileAccessOfSpace acc0 pFr.space).readAt off _ hhi hpos).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      have ap := Apart.of_space' pFr.space (hFile ▸ hEntry.apart 6)
      exact ((WriteRequest.fileAccessOfSpace acc0 pFr.space).apartFrame ap off _ hhi hpos).symm
    have plRep : FileRep (Fwritex.modeLink c (Fwritex.pushed c)) stdout .stdout :=
      pushRep.words (plFr.readable pushRep.readable) (plFr.writable pushRep.writable)
        (plFr.readable pushRep.bufRead) (plFr.writable pushRep.bufWrite)
        (fun off bits hm => plField off bits (repWordsFit _ hm).1 (repWordsFit _ hm).2)
    have accPl : FileAccess (Fwritex.modeLink c (Fwritex.pushed c)) stdout :=
      WriteRequest.fileAccessOfSpace acc0 (pFr.trans plFr).space
    have allowed : Towrite.denied (memLoad (Fwritex.pushed c) (Fwritex.fp c) 32) = false := by
      rw [hFile]; exact Fwritex.outputAllowed pushRep (.inl rfl)
    have eqSetup : Fwritex.setup c = Towrite.win (Fwritex.modeLink c (Fwritex.pushed c)) stdout := by
      unfold Fwritex.setup; rw [ite_eq_left hZero]
      unfold Fwritex.modeMem; rw [ite_eq_right (by rw [allowed]; decide)]
      unfold Fwritex.opened Fwritex.marked Towrite.win; rw [hFile]
    have tw := Towrite.enabledRep accPl plRep
    let mm := Towrite.markMode (Fwritex.modeLink c (Fwritex.pushed c)) stdout
    have accMark : FileAccess mm stdout := WriteRequest.fileAccessOfSpace accPl (Towrite.markFrame _ stdout).space
    have repMark : FileRep mm stdout .stdout := Towrite.markedRep accPl plRep
    have clearFr := KeptBytes.store mm (stdout + 8) (0 : BitVec 128)
    have tf : WriteRequest.Reset (Towrite.asWriter mm stdout) stdout (field mm stdout 88 64)
        (field mm stdout 96 64 + field mm stdout 88 64) :=
      WriteRequest.resetWindow (WriteRequest.fileAccessOfSpace accMark clearFr.space) _ _
    have flPl : memLoad (Fwritex.modeLink c (Fwritex.pushed c)) stdout 32 = memLoad c.mem stdout 32 := by
      have := plField 0 32 (by decide) (by decide)
      simpa [field] using this.trans pushFlag
    have flTw : memLoad (Towrite.win (Fwritex.modeLink c (Fwritex.pushed c)) stdout) stdout 32 =
        memLoad (Fwritex.modeLink c (Fwritex.pushed c)) stdout 32 := by
      have fr := Towrite.frame (Fwritex.modeLink c (Fwritex.pushed c)) stdout
      apply fr.load (by simpa only [BitVec.add_zero] using (accPl.readAt 0 4 (by decide) (by decide)).1)
      intro w hw
      simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have h := accPl.apartAt 0 4 136 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
      · have h := accPl.apartAt 0 4 8 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
      · have h := accPl.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
      · have h := accPl.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
    rw [eqSetup]
    refine ⟨tw.1, tw.2.trans hPend0.symm, flTw.trans flPl, fun _ => ⟨hPend0, ?_, ?_, ?_⟩⟩
    · change field (Towrite.asWriter mm stdout) stdout 56 64 = _
      rw [tf.base, repMark.buf]; rfl
    · change field (Towrite.asWriter mm stdout) stdout 40 64 = _
      rw [tf.pos, repMark.buf]; rfl
    · change field (Towrite.asWriter mm stdout) stdout 32 64 = _
      rw [tf.end_, repMark.size, repMark.buf]; unfold FileKind.buffer FileKind.capacity; decide
  · unfold Fwritex.setup; rw [ite_eq_right hZero]
    exact ⟨pushRep, pushPend, pushFlag, fun hz => (hZero hz).elim⟩

/-- Complete state transport across a pure fitting `__fwritex` call (`Fwritex.FittingPost`)
    on `stdout` below `Alloc.sp`. -/
theorem stdoutFitting_state {l entry H c o remaining}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := c.mem })
    (input : PipeInputWindow l { l.initial with external := c.mem } remaining)
    (hFile : Fwritex.fp c = stdout)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 48 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hRoom : Fwritex.FittingRoom c)
    (hPost : Fwritex.FittingPost c o)
    (hBudget : Loop.pipeSpent l c.mem + (Fwritex.count c).toNat ≤ Spec.Llama2c.outMax) :
    ChatPersistent l entry o.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } ∧
      PipeInputWindow l { l.initial with external := o.store } remaining ∧
      Loop.pipeSpent l o.store = Loop.pipeSpent l c.mem + (Fwritex.count c).toNat ∧
      memLoad o.store stdout 32 = memLoad c.mem stdout 32 ∧
      pipeContents l stdout o.store =
        pipeContents l stdout c.mem ++ WriteRequest.chunk c.mem ⟨(Fwritex.src c).toNat, (Fwritex.count c).toNat⟩ ∧
      (∀ x : Ptr, c.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte o.store x = memByte c.mem x) ∧
      StdoutBytesKept entry c.rsp c.mem o.store := by
  have rep : FileRep c.mem stdout .stdout := stdio.staticOut
  have acc0 := hFile ▸ hRoom.entry.file
  obtain ⟨setupRep, setupPend, setupFlag, setupZero⟩ := setup_stdout_state rep hFile hRoom.entry
  have cs : FileRep o.store stdout .stdout ∧
      Musl.Stdio.pending o.store stdout = Musl.Stdio.pending c.mem stdout + (Fwritex.count c).toNat := by
    have h := Fwritex.CopyPost.stream hPost.copy
      (WriteRequest.fileAccessOfSpace hRoom.entry.file (Fwritex.setupFrame c).space)
      (Apart.of_space' (Fwritex.setupFrame c).space (hRoom.entry.apart 6))
      (Apart.of_space' (Fwritex.setupFrame c).space hRoom.buffer)
      (hFile.symm ▸ setupRep) (.inl rfl) hRoom.fits
    rw [hFile, setupPend] at h
    exact h
  have hBufWithin : Within (Fwritex.currentPos c, (Fwritex.count c).toNat) (0x417c00, 1032) ∨
      (Fwritex.count c).toNat = 0 := by
    rcases setupRep.writeBounds with ⟨hb, hp, he⟩ | ⟨h1, h2, h3, h4⟩
    · have f1 := hRoom.fits
      unfold Fwritex.writePos at f1
      rw [hFile, he, hp] at f1
      simp only [BitVec.sub_self, BitVec.toNat_ofNat, Nat.zero_mod, Nat.le_zero] at f1
      exact .inr f1
    · have f1 := hRoom.fits
      unfold Fwritex.writePos at f1
      rw [hFile] at f1
      have hDiff : (field (Fwritex.setup c) stdout 32 64 - field (Fwritex.setup c) stdout 40 64).toNat =
          (field (Fwritex.setup c) stdout 32 64).toNat - (field (Fwritex.setup c) stdout 40 64).toNat :=
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr h3)
      rw [hDiff] at f1
      have hBuf : (FileKind.buffer stdout .stdout).toNat = (0x417c08 : BitVec 64).toNat := by
        unfold FileKind.buffer; decide
      have hCap : FileKind.stdout.capacity = 1024 := rfl
      left
      unfold Within Fwritex.currentPos Fwritex.writePos; rw [hFile]; dsimp only
      have hC0 : (0x417c00 : BitVec 64).toNat + 8 = (0x417c08 : BitVec 64).toNat := by decide
      omega
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega : d ≤ 32712)
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [mainBase_usrSent_eq' entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have slotFacts (i : Fwritex.Slot) (hi : 1 ≤ i.val) :
      StdoutWriteRange (StackWords.slot c i, 8) ∧
        ChatLocalWrite entry (StackWords.slot c i, 8) ∧
        NumDisjoint (stdin, Musl.Stdio.fileBytes) (StackWords.slot c i, 8) ∧
        NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) (StackWords.slot c i, 8) ∧
        (StackWords.slot c i).toNat + 8 ≤ c.rsp.toNat := by
    have eq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * i.val) := by
      unfold StackWords.slot; rw [hRsp, sub_sub_ofNat_eq']
    have ilt := i.isLt
    have bf := p.belowChatSp_facts (w := (StackWords.slot c i, 8)) (k := d + 8 * i.val)
      (by omega) (by omega) (by dsimp only; omega) eq
    have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (d + 8 * i.val) := by
      rw [eq]; exact p.window.at_ (by omega)
    exact ⟨.inl bf.2.2.2, bf.1, bf.2.1, bf.2.2.1, by omega⟩
  let W : List Range := Fwritex.setupWrites c ++ [(Fwritex.childSlot c, 8), (Fwritex.fp c + 40, 8)] ++
    (if (Fwritex.count c).toNat = 0 then [] else [(Fwritex.currentPos c, (Fwritex.count c).toNat)])
  have hBytesOut : ∀ x : Ptr, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart c.mem x 1 w.1 w.2) → memByte o.store x = memByte c.mem x := by
    intro x hx hap
    apply hPost.frame.bytes x hx
    intro w hw
    rcases List.mem_append.mp hw with hS | hT
    · exact hap w (List.mem_append_left _ (List.mem_append_left _ hS))
    · simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl
      · exact hap _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
      · by_cases hz : (Fwritex.count c).toNat = 0
        · rw [hz]; intro _ _ _ hlt; omega
        · exact hap _ (List.mem_append_right _ (by simp [hz]))
      · exact hap _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
  have frameW : KeptBytes c.mem o.store W :=
    ⟨hPost.frame.eq, hBytesOut, hPost.frame.nextPage, fun pg off hoff hloc =>
      hPost.frame.cells pg off hoff (fun w hw j hj => by
        rcases List.mem_append.mp hw with hS | hT
        · exact hloc w (List.mem_append_left _ (List.mem_append_left _ hS)) j hj
        · simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hT
          rcases hT with rfl | rfl | rfl
          · exact hloc _ (List.mem_append_left _ (List.mem_append_right _ (by simp))) j hj
          · by_cases hz : (Fwritex.count c).toNat = 0
            · dsimp only at hj; omega
            · exact hloc _ (List.mem_append_right _ (by simp [hz])) j hj
          · exact hloc _ (List.mem_append_left _ (List.mem_append_right _ (by simp))) j hj)⟩
  have hWFacts : ∀ w ∈ W,
      StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
        NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
        NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
        w.1.toNat + w.2 ≤ c.rsp.toNat := by
    have hOutLim : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have hBufLim : (0x417c00 : BitVec 64).toNat + 1032 ≤ 0x419000 := by decide
    have outSub {w : Range} (hw : Within w (stdout, Musl.Stdio.fileBytes)) :
        StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
          NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
          NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
          w.1.toNat + w.2 ≤ c.rsp.toNat :=
      ⟨.inr (.inl hw), .inr (.inr (.inl hw)),
        NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw (by unfold NumDisjoint; decide),
        .inr (by dsimp only; have h2 := hw.2; dsimp only at h2; omega),
        by have h2 := hw.2; dsimp only at h2; omega⟩
    intro w hw
    rcases List.mem_append.mp hw with h1 | hCopy
    · rcases List.mem_append.mp h1 with hSetup | hTail2
      · rcases List.mem_append.mp hSetup with hSpills | hMode
        · unfold Fwritex.spills StackWords.ranges at hSpills
          simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSpills
          obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSpills
          have hb : 1 ≤ i.val := by rcases hi with h | h | h | h | h <;> cases h <;> decide
          exact slotFacts i hb
        · split at hMode
          · simp only [Fwritex.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hMode
            rcases hMode with rfl | rfl | rfl | rfl | rfl | rfl
            · exact slotFacts 6 (by decide)
            · rw [hFile]; exact outSub (by unfold Within; decide)
            · rw [hFile]; exact outSub (by unfold Within; decide)
            · rw [hFile]; exact outSub (by unfold Within; decide)
            · rw [hFile]; exact outSub (by unfold Within; decide)
            · rw [hFile]; exact outSub (by unfold Within; decide)
          · cases hMode
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hTail2
        rcases hTail2 with rfl | rfl
        · exact slotFacts 6 (by decide)
        · rw [hFile]; exact outSub (by unfold Within; decide)
    · split at hCopy
      · cases hCopy
      · rename_i hnz
        obtain rfl := List.mem_singleton.mp hCopy
        have hWBuf : Within (Fwritex.currentPos c, (Fwritex.count c).toNat) (0x417c00, 1032) :=
          hBufWithin.resolve_right hnz
        exact ⟨.inr (.inr (.inl hWBuf)), .inr (.inr (.inr (.inr (.inr (.inl hWBuf))))),
          NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hWBuf (by unfold NumDisjoint; decide),
          .inr (by dsimp only; have h2 := hWBuf.2; dsimp only at h2; omega),
          by dsimp only; have h2 := hWBuf.2; dsimp only at h2; omega⟩
  have spEq : o.store.currentSpace? = c.mem.currentSpace? := by
    obtain ⟨_, eq⟩ := hPost.frame.eq; rw [eq]; rfl
  have pipesEq : o.store.pipes = c.mem.pipes := by
    obtain ⟨_, eq⟩ := hPost.frame.eq; rw [eq]
  have loadDisjW {a : Ptr} {bits : Nat} (hHi : a.toNat + bits / 8 ≤ 0x419000)
      (hOut : NumDisjoint (a, bits / 8) (stdout, Musl.Stdio.fileBytes))
      (hBuf : NumDisjoint (a, bits / 8) (0x417c00, 1032))
      (hErr : NumDisjoint (a, bits / 8) (0x4180ac, 4)) :
      memLoad o.store a bits = memLoad c.mem a bits := by
    have low : a.toNat + bits / 8 ≤ Memory.userLimit := Nat.le_trans hHi (by decide)
    apply memLoad_eq_of_bytes
    intro i hi
    have addr := toNat_add_ofNat low hi
    apply hBytesOut (a + BitVec.ofNat 64 i) (by omega)
    intro w hw
    have d := stdoutWriteRange_disj (hWFacts w hw).1 hHi hOut hBuf hErr
    apply p.window.injective.apart (by rw [addr]; omega) d.1
    rcases d.2 with d1 | d2
    · exact .inl (by change (a + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; rw [addr]; change a.toNat + bits / 8 ≤ w.1.toNat at d1; omega)
    · exact .inr (by change w.1.toNat + w.2 ≤ (a + BitVec.ofNat 64 i).toNat; rw [addr]; change w.1.toNat + w.2 ≤ a.toNat at d2; omega)
  have errEq : Musl.Stdio.pending o.store stderr = Musl.Stdio.pending c.mem stderr := by
    have e40 : field o.store stderr 40 64 = field c.mem stderr 40 64 :=
      loadDisjW (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)
    have e56 : field o.store stderr 56 64 = field c.mem stderr 56 64 :=
      loadDisjW (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)
    unfold Musl.Stdio.pending; rw [e40, e56]
  have spentEq : Loop.pipeSpent l o.store = Loop.pipeSpent l c.mem + (Fwritex.count c).toNat := by
    change (Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.sink).length +
      Musl.Stdio.pending o.store stdout + Musl.Stdio.pending o.store stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink).length +
      Musl.Stdio.pending c.mem stdout + Musl.Stdio.pending c.mem stderr + (Fwritex.count c).toNat
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
    rw [pbEq, cs.2, errEq]; omega
  have flagEq : memLoad o.store stdout 32 = memLoad c.mem stdout 32 := by
    have fCopy : memLoad o.store stdout 32 = memLoad (Fwritex.setup c) stdout 32 := by
      have accS := WriteRequest.fileAccessOfSpace acc0 (Fwritex.setupFrame c).space
      apply hPost.copy.frame.load (by simpa using (accS.readAt 0 4 (by decide) (by decide)).1)
      intro w hw
      simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · simpa using (accS.apartFrame (Apart.of_space' (Fwritex.setupFrame c).space (hFile ▸ hRoom.entry.apart 6)) 0 4 (by decide) (by decide)).symm
      · simpa using (accS.apartFrame (Apart.of_space' (Fwritex.setupFrame c).space (hFile ▸ hRoom.buffer)) 0 4 (by decide) (by decide)).symm
      · rw [hFile]; simpa using accS.apartAt 0 4 40 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    exact fCopy.trans setupFlag
  have contentsEq : pipeContents l stdout o.store =
      pipeContents l stdout c.mem ++ WriteRequest.chunk c.mem ⟨(Fwritex.src c).toNat, (Fwritex.count c).toNat⟩ := by
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
    unfold pipeContents
    rw [pbEq, List.append_assoc]
    apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink ++ ·)
    have baseO : field o.store stdout 56 64 = field (Fwritex.setup c) stdout 56 64 := by
      have accS := WriteRequest.fileAccessOfSpace acc0 (Fwritex.setupFrame c).space
      apply hPost.copy.frame.load (accS.readAt 56 8 (by decide) (by decide)).1
      intro w hw
      simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (accS.apartFrame (Apart.of_space' (Fwritex.setupFrame c).space (hFile ▸ hRoom.entry.apart 6)) 56 8 (by decide) (by decide)).symm
      · exact (accS.apartFrame (Apart.of_space' (Fwritex.setupFrame c).space (hFile ▸ hRoom.buffer)) 56 8 (by decide) (by decide)).symm
      · rw [hFile]; exact accS.apartAt 56 8 40 8 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
    apply List.ext_getElem
    · simp [WriteRequest.chunk, cs.2]
    · intro i hi1 hi2
      simp only [WriteRequest.chunk, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
        BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
      have b8 (m : KernelData) (a : Ptr) : (⟨memLoad m a 8⟩ : UInt8) = memByte m a := by
        apply UInt8.toBitVec_inj.mp; simp [memLoad, List.range, List.range.loop]
      rw [b8]
      split
      · rename_i hlt
        have hnz : Fwritex.limit c ≠ 0 := by
          intro hz; have hp0 := (setupZero hz).1; omega
        have hSetupEq : Fwritex.setup c = Fwritex.pushed c := by
          unfold Fwritex.setup; rw [ite_eq_right hnz]
        have baseC : field o.store stdout 56 64 = field c.mem stdout 56 64 := by
          rw [baseO, hSetupEq]
          simpa [hFile] using Fwritex.pushedField hRoom.entry 56 64 (by decide) (by decide)
        have posS : Fwritex.currentPos c = field c.mem stdout 40 64 := by
          unfold Fwritex.currentPos Fwritex.writePos; rw [hFile, hSetupEq]
          simpa [hFile] using Fwritex.pushedField hRoom.entry 40 64 (by decide) (by decide)
        rcases rep.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
        · unfold Musl.Stdio.pending at hlt; rw [hb0, hp0] at hlt; simp at hlt
        · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by
            unfold FileKind.buffer; decide
          have hCap : FileKind.stdout.capacity = 1024 := rfl
          rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
          have hBufLim : 0x417c08 + 1024 ≤ 0x419000 := by decide
          have hBufUser : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
          have baseLow : (field c.mem stdout 56 64).toNat + Musl.Stdio.pending c.mem stdout ≤ Memory.userLimit := by
            unfold Musl.Stdio.pending; omega
          have addrEq : (field c.mem stdout 56 64 + BitVec.ofNat 64 i).toNat =
              (field c.mem stdout 56 64).toNat + i := toNat_add_ofNat baseLow hlt
          rw [baseC, b8]
          apply hBytesOut _ (by omega)
          intro w hw
          have wf := hWFacts w hw
          have wLim : w.1.toNat + w.2 ≤ Memory.userLimit := by
            have := wf.2.2.2.2; omega
          apply p.window.injective.apart (by rw [addrEq]; omega) wLim
          have hSlotLo (k : Fwritex.Slot) (hk : 1 ≤ k.val) : 0x419000 ≤ (StackWords.slot c k).toNat := by
            have eq : StackWords.slot c k = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * k.val) := by
              unfold StackWords.slot; rw [hRsp, sub_sub_ofNat_eq']
            have ilt := k.isLt
            have sNat : (StackWords.slot c k).toNat = (mainBase entry + 968).toNat - (d + 8 * k.val) := by
              rw [eq]; exact p.window.at_ (by omega)
            omega
          rcases List.mem_append.mp hw with h1 | hCopy
          · rcases List.mem_append.mp h1 with hSetup | hTail2
            · rcases List.mem_append.mp hSetup with hSpills | hMode
              · unfold Fwritex.spills StackWords.ranges at hSpills
                simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSpills
                obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSpills
                have hb : 1 ≤ k.val := by rcases hk with h | h | h | h | h <;> cases h <;> decide
                have hLoK := hSlotLo k hb
                exact .inl (by dsimp only; change (field c.mem stdout 56 64 + BitVec.ofNat 64 i).toNat + 1 ≤ (StackWords.slot c k).toNat; rw [addrEq]; unfold Musl.Stdio.pending at hlt; omega)
              · rw [ite_eq_right hnz] at hMode; cases hMode
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hTail2
              rcases hTail2 with rfl | rfl
              · have hLo6 : 0x419000 ≤ (Fwritex.childSlot c).toNat := hSlotLo 6 (by decide)
                exact .inl (by dsimp only; change (field c.mem stdout 56 64 + BitVec.ofNat 64 i).toNat + 1 ≤ (Fwritex.childSlot c).toNat; rw [addrEq]; unfold Musl.Stdio.pending at hlt; omega)
              · rw [hFile]
                have hOutEnd : (stdout + 40).toNat + 8 ≤ 0x417c08 := by decide
                exact .inr (by dsimp only; change (stdout + 40).toNat + 8 ≤ (field c.mem stdout 56 64 + BitVec.ofNat 64 i).toNat; rw [addrEq]; omega)
          · split at hCopy
            · cases hCopy
            · obtain rfl := List.mem_singleton.mp hCopy
              exact .inl (by dsimp only; change (field c.mem stdout 56 64 + BitVec.ofNat 64 i).toNat + 1 ≤ (Fwritex.currentPos c).toNat; rw [addrEq, posS]; unfold Musl.Stdio.pending at hlt; omega)
      · rename_i hge
        have hj : i - Musl.Stdio.pending c.mem stdout < (Fwritex.count c).toNat := by rw [cs.2] at hi1; omega
        rw [b8]
        have hPtr : field o.store stdout 56 64 + BitVec.ofNat 64 i =
            Fwritex.currentPos c + BitVec.ofNat 64 (i - Musl.Stdio.pending c.mem stdout) := by
          rw [baseO]
          by_cases hz : Fwritex.limit c = 0
          · obtain ⟨hp0, hb, hp, _⟩ := setupZero hz
            have hSub : i - Musl.Stdio.pending c.mem stdout = i := by omega
            unfold Fwritex.currentPos Fwritex.writePos; rw [hFile, hb, hp, hSub]
          · have hSetupEq : Fwritex.setup c = Fwritex.pushed c := by
              unfold Fwritex.setup; rw [ite_eq_right hz]
            have hBase : field (Fwritex.setup c) stdout 56 64 = field c.mem stdout 56 64 := by
              rw [hSetupEq]; simpa [hFile] using Fwritex.pushedField hRoom.entry 56 64 (by decide) (by decide)
            have hPos : Fwritex.currentPos c = field c.mem stdout 40 64 := by
              unfold Fwritex.currentPos Fwritex.writePos; rw [hFile, hSetupEq]
              simpa [hFile] using Fwritex.pushedField hRoom.entry 40 64 (by decide) (by decide)
            rw [hBase, hPos]
            rcases rep.writeBounds with ⟨hb0, hp0, _⟩ | ⟨_, wb2, _, _⟩
            · unfold Musl.Stdio.pending at hge ⊢; rw [hb0, hp0] at hge ⊢; simp
            · have hDiff : field c.mem stdout 40 64 =
                  field c.mem stdout 56 64 + BitVec.ofNat 64 (Musl.Stdio.pending c.mem stdout) := by
                apply BitVec.eq_of_toNat_eq
                unfold Musl.Stdio.pending
                have hLt := (field c.mem stdout 40 64).isLt
                rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                omega
              rw [hDiff, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt hge)]
        rw [hPtr]
        exact hPost.bytes (i - Musl.Stdio.pending c.mem stdout) hj
  have p' : ChatPersistent l entry o.store :=
    p.afterLocalWrites frameW (fun w hw => (hWFacts w hw).2.1)
      (fun w hw => (hWFacts w hw).2.2.1) (fun w hw => (hWFacts w hw).2.2.2.1)
  have input' : PipeInputWindow l { l.initial with external := o.store } remaining :=
    pipeInputWindow_of_stdout_writes p stdio.staticIn input spEq
      (by simp only [KernelData.pipe?, pipesEq]) (fun w hw => (hWFacts w hw).1) hBytesOut
  have stdin' : StdinWindow l { l.initial with external := o.store } := by
    obtain ⟨n, hn⟩ := stdio.input
    exact ⟨n, pipeInputWindow_of_stdout_writes p stdio.staticIn hn spEq
      (by simp only [KernelData.pipe?, pipesEq]) (fun w hw => (hWFacts w hw).1) hBytesOut⟩
  have stdio' : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } :=
    stdioInv_of_stdout_update stdio p spEq (pipeFrame_of_kept stdio.pipes hPost.frame)
      cs.1 stdin' (by omega) (fun w hw => (hWFacts w hw).1) hBytesOut
  have sbk : StdoutBytesKept entry c.rsp c.mem o.store :=
    StdoutBytesKept.of_bytes p hBytesOut
      (fun w hw => StdoutBytesKept.of_local_stdout (hWFacts w hw).2.1 (hWFacts w hw).1 (hWFacts w hw).2.2.2.2)
      (by omega)
  have aboveKept : ∀ x : Ptr, c.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o.store x = memByte c.mem x :=
    sbk.above p (by omega)
  exact ⟨p', stdio', input', spentEq, flagEq, contentsEq, aboveKept, sbk⟩

/-! ### `__stdio_write` (`PipeWrite`) state transport -/

/-- Transport `PipeFrame` across `PipeWrite.Effect` on `l.ports.sink`. -/
theorem pipeFrame_of_pipeWriteEffect {l k kernel raw bytes}
    (pf : PipeFrame l { l.initial with external := k })
    (eff : PipeWrite.Effect k l.ports.sink bytes raw kernel)
    (hPos : 0 < bytes.length) (hSmall : bytes.length ≤ 4096) :
    PipeFrame l { l.initial with external := kernel } := by
  have afterPf (q next : LinuxUser.Pipe) (found : k.pipe? l.ports.sink = some q)
      (same : next.externalReaders = q.externalReaders) (pk : Pipe.Packed next) :
      PipeFrame l { l.initial with external := Pipe.afterWrite k l.ports.sink next } := by
    let u : KernelData := { k with pipes := k.pipes.insert l.ports.sink next }
    have phys : Pipe.PipeEffects k (Pipe.afterWrite k l.ports.sink next) :=
      (Pipe.PipeEffects.store k k.backing u.pipes (Pipe.KeepsReaders.insert found same)).trans
        (Pipe.PipeEffects.epolls u _)
    have srcEq : (Pipe.afterWrite k l.ports.sink next).pipe? l.ports.source = k.pipe? l.ports.source := by
      change (k.pipes.insert l.ports.sink next).get? l.ports.source = _
      rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
      simp [Ne.symm l.ok.distinct, KernelData.pipe?]
    have sinkEq : (Pipe.afterWrite k l.ports.sink next).pipe? l.ports.sink = some next := by
      simp [KernelData.pipe?, Pipe.afterWrite, KernelData.notifyPipeReaders]
    exact phys.frame (s := { l.initial with external := k }) pf
      (by obtain ⟨qs, hqs⟩ := pf.source; exact ⟨qs, srcEq.trans hqs⟩) ⟨next, sinkEq, pk⟩
  cases eff with
  | importFault => exact pf
  | empty nil => rw [nil] at hPos; omega
  | @full q found =>
    obtain ⟨q0, fq0, pk0⟩ := pf.sink
    obtain rfl := Option.some.inj (found.symm.trans fq0)
    have hSmall' : bytes.length ≤ LinuxUser.Pipe.pageSize := by
      change bytes.length ≤ 4096; exact hSmall
    have pk := (Pipe.short_copy pk0 bytes hPos hSmall').1
    exact afterPf q (Pipe.putBytes q bytes) found (Pipe.putBytes_readers q bytes) pk
  | @noMemory q found =>
    obtain ⟨q0, fq0, pk0⟩ := pf.sink
    obtain rfl := Option.some.inj (found.symm.trans fq0)
    exact afterPf q q found rfl pk0
  | @copyFault q found =>
    obtain ⟨q0, fq0, pk0⟩ := pf.sink
    obtain rfl := Option.some.inj (found.symm.trans fq0)
    have eqBuf : (Pipe.faultPipe q bytes.length).buffers = q.buffers := by
      unfold Pipe.faultPipe; split <;> rfl
    have pk : Pipe.Packed (Pipe.faultPipe q bytes.length) := by
      have packed_same : ∀ {u : LinuxUser.Pipe}, u.buffers = q.buffers → Pipe.Packed u := by
        intro u hu; obtain ⟨h1, h2⟩ := pk0; cases q; cases u; cases hu; exact ⟨h1, h2⟩
      exact packed_same eqBuf
    exact afterPf q (Pipe.faultPipe q bytes.length) found (Pipe.faultPipe_readers q _) pk

/-- Transport `PipeFrame` across a full `PipeWrite.pipeWriteSpec.post`. -/
theorem pipeFrame_of_pipeWrite {l c sp o rs}
    (pf : PipeFrame l { l.initial with external := c.mem })
    (hPost : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs)
    (hPos : 0 < WriteRequest.byteCount c) (hSmall : WriteRequest.byteCount c ≤ 4096) :
    PipeFrame l { l.initial with external := o.store } := by
  obtain ⟨before, answers, raw, kernel, resumed, v, mid, _, wPost, _, eqO, elapsed, _⟩ := hPost
  obtain ⟨prior, hExp, hPhPre⟩ := wPost.entered
  have pf1 := pipeFrame_of_kept pf (WriteRequest.frame c)
  have pf2 := pipeFrame_afterTimers hExp pf1
  have pf3 := pipeFrame_afterPhase hPhPre pf2
  have pf4 := pipeFrame_of_pipeWriteEffect pf3 wPost.effect
    (by rw [WriteRequest.outputLength]; exact hPos) (by rw [WriteRequest.outputLength]; exact hSmall)
  have pf5 := pipeFrame_afterPhase wPost.phase pf4
  have pf6 := pipeFrame_of_kept pf5 wPost.returned.frame
  exact pipeFrame_afterTimers elapsed pf6

private theorem preciseWrites_stdout_facts {l entry} {c : Call} (p : ChatPersistent l entry c.mem)
    (hFile : word c.args 7 = stdout) (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 144 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d) :
    ∀ w ∈ WriteRequest.preciseWrites c,
      StdoutWriteRange w ∧ w.1.toNat + w.2 ≤ c.rsp.toNat := by
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega : d ≤ 32712)
  have spillF (i : WriteRequest.Slot) (hi : 1 ≤ i.val) :
      StdoutWriteRange (StackWords.slot c i, 8) ∧ (StackWords.slot c i).toNat + 8 ≤ c.rsp.toNat := by
    have eq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * i.val) := by
      unfold StackWords.slot; rw [hRsp, sub_sub_ofNat_eq']
    have ilt := i.isLt
    have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (d + 8 * i.val) := by
      rw [eq]; exact p.window.at_ (by omega)
    have hHi := p.window.high
    exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by omega⟩
  have errnoEq : Musl.errnoSlot (WriteRequest.prepared c) (word c.args 53) = 0x4180ac := by
    have prepFr := WriteRequest.frame c
    have hTp : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
    have selfEq : memLoad (WriteRequest.prepared c) 0x418078 64 = 0x418078 := by
      have eqL : memLoad (WriteRequest.prepared c) 0x418078 64 = memLoad c.mem 0x418078 64 := by
        apply prepFr.load_disj p.window.injective (by decide)
        intro u hu
        unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
        simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        obtain ⟨⟨i, _⟩, hi, rfl⟩ := hu
        have hb : 1 ≤ i.val := by
          rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
        have eqI : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * i.val) := by
          unfold StackWords.slot; rw [hRsp, sub_sub_ofNat_eq']
        have ilt := i.isLt
        have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (d + 8 * i.val) := by
          rw [eqI]; exact p.window.at_ (by omega)
        have hHi := p.window.high
        exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
      exact eqL.trans p.errno.2.1
    unfold Musl.errnoSlot; rw [hFs, selfEq]; decide
  intro w hw
  rcases List.mem_append.mp hw with h1 | hFileW
  · rcases List.mem_append.mp h1 with hSpill | hErr
    · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpill
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpill
      obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSpill
      have hb : 1 ≤ i.val := by
        rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
      exact spillF i hb
    · unfold WriteRequest.errnoRanges at hErr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
      have hHi := p.window.high
      rcases hErr with rfl | rfl | rfl | rfl
      · have eq : WriteRequest.linkSlot c = (mainBase entry + 968) - BitVec.ofNat 64 (d + 112) := by
          unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x; rw [BitVec.ofNat_add]; bv_omega
        have sNat : (WriteRequest.linkSlot c).toNat = (mainBase entry + 968).toNat - (d + 112) := by
          rw [eq]; exact p.window.at_ (by omega)
        exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
      · have eq : WriteRequest.linkSlot c - 16 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 128) := by
          unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x; rw [BitVec.ofNat_add]; bv_omega
        have sNat : (WriteRequest.linkSlot c - 16).toNat = (mainBase entry + 968).toNat - (d + 128) := by
          rw [eq]; exact p.window.at_ (by omega)
        exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
      · have eq : WriteRequest.linkSlot c - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 144) := by
          unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x; rw [BitVec.ofNat_add]; bv_omega
        have sNat : (WriteRequest.linkSlot c - 32).toNat = (mainBase entry + 968).toNat - (d + 144) := by
          rw [eq]; exact p.window.at_ (by omega)
        exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
      · rw [errnoEq]
        have hErrB : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
        exact ⟨.inr (.inr (.inr (by unfold Within; decide))), by dsimp only; omega⟩
  · unfold WriteRequest.fileWrites WriteRequest.file at hFileW
    rw [hFile] at hFileW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFileW
    have hOutLim : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have hOut0 : stdout.toNat + 4 ≤ 0x419000 := by decide
    have hOut56 : (stdout + 56).toNat + 8 ≤ 0x419000 := by decide
    have hOut32 : (stdout + 32).toNat + 16 ≤ 0x419000 := by decide
    rcases hFileW with rfl | rfl | rfl
    all_goals exact ⟨.inr (.inl (by unfold Within; decide)), by dsimp only; omega⟩

private theorem failed_sets_error_flag {c m} (acc : FileAccess m (WriteRequest.file c)) :
    memLoad (WriteRequest.failed c m) (WriteRequest.file c) 32 &&& 32#32 ≠ 0 := by
  let p := WriteRequest.file c
  let mark := memStore m p (memLoad m p 32 ||| 32)
  have fr1 := KeptBytes.store m p (memLoad m p 32 ||| 32)
  have wr0 : Writable Img.code m p 4 := acc.write.sub (Nat.le_refl _) (by dsimp [p]; omega)
  have eqMark : memLoad mark p 32 = memLoad m p 32 ||| 32 :=
    memLoad_memStore_kernel Img.code m p (by decide) (by decide) _ wr0
  have keep : memLoad (WriteRequest.failed c m) p 32 = memLoad mark p 32 := by
    apply ((KeptBytes.store mark (p + 56) (0 : Ptr)).trans (KeptBytes.store _ (p + 32) (0 : BitVec 128))).load
      (acc.read.sub (Nat.le_refl _) (by dsimp [p]; omega)).1
    intro w hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · apply Apart.of_space' fr1.space
      simpa using acc.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · apply Apart.of_space' fr1.space
      simpa using acc.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  change memLoad (WriteRequest.failed c m) p 32 &&& 32#32 ≠ 0
  rw [keep, eqMark]
  intro h
  have b5 := congrArg (fun x : BitVec 32 => x.getLsbD 5) h
  simp at b5

private theorem completed_keeps_flag {c m} (acc : FileAccess m (WriteRequest.file c)) :
    memLoad (WriteRequest.completed c m) (WriteRequest.file c) 32 = memLoad m (WriteRequest.file c) 32 := by
  let p := WriteRequest.file c
  apply ((KeptBytes.store m (p + 56) (field m p 88 64)).trans
    (KeptBytes.store _ (p + 32) (Towrite.writePair (field m p 96 64 + field m p 88 64) (field m p 88 64)))).load
    (acc.read.sub (Nat.le_refl _) (by dsimp [p]; omega)).1
  intro w hw
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · simpa using acc.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
  · simpa using acc.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))

/-- Complete state transport across a regular `__stdio_write` call
    (`PipeWrite.pipeWriteSpec.post`) on `stdout` below `Alloc.sp`. -/
theorem stdoutPipeWrite_state {l entry H c sp o rs remaining}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := c.mem })
    (input : PipeInputWindow l { l.initial with external := c.mem } remaining)
    (hFile : word c.args 7 = stdout) (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 144 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hPos : 0 < WriteRequest.byteCount c) (hSmall : WriteRequest.byteCount c ≤ 4096)
    (hBudget : Loop.pipeSpent l c.mem + (WriteRequest.count c).toNat ≤ Spec.Llama2c.outMax)
    (hScratch : WriteRequest.Scratch c)
    (hPost : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs) :
    ChatPersistent l entry o.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } ∧
      PipeInputWindow l { l.initial with external := o.store } remaining ∧
      Loop.pipeSpent l o.store ≤ Loop.pipeSpent l c.mem + (WriteRequest.count c).toNat ∧
      SuccessfulBytes (formatterSink l) stdout
        (WriteRequest.chunk c.mem ⟨(word c.args 6).toNat, (word c.args 2).toNat⟩) c.mem o.store ∧
      (∀ x : Ptr, c.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte o.store x = memByte c.mem x) ∧
      StdoutBytesKept entry c.rsp c.mem o.store := by
  have p' := p.afterPipeWrite_below hFile hFs hd1 hd2 hRsp hPost hScratch
  have pwF := preciseWrites_stdout_facts p hFile hFs hd1 hd2 hRsp
  have hFileEq : WriteRequest.file c = stdout := hFile
  have rep := stdio.staticOut
  have acc0 := p.stdoutAccess rep
  -- Extract raw components from `hPost`
  have hPostCopy := hPost
  obtain ⟨before, answers, raw, kernel, resumed, v, mid, hRs, wPost, wAns, eqO, elapsed, _⟩ := hPost
  obtain ⟨mPre, frPre, _, _, hStore⟩ := wPost.returned.store
  obtain ⟨prior, hExpPre, hPhPre⟩ := wPost.entered
  have curPrior := hPhPre.current.symm.trans wPost.current
  have curKernel := wPost.effect.memory.1.trans wPost.current
  have mBefore := hPhPre.memory curPrior
  have mAfter := wPost.phase.memory curKernel
  have hs : resumed.currentSpace? = (WriteRequest.prepared c).currentSpace? :=
    mAfter.1.trans (wPost.effect.memory.2.2.2.2.2.2.trans (mBefore.1.trans hExpPre.memory.1))
  have hb : resumed.backing = (WriteRequest.prepared c).backing :=
    mAfter.2.trans (wPost.effect.memory.2.2.2.2.1.trans (mBefore.2.trans hExpPre.memory.2.1))
  have viewRes : Memory.space resumed = Memory.space c.mem :=
    (congrArg (·.getD {}) hs).trans (WriteRequest.frame c).space
  have viewPre : Memory.space mPre = Memory.space c.mem := frPre.space.trans viewRes
  have viewMid : Memory.space mid.store = Memory.space c.mem := (wPost.keeps hScratch).1
  have spO : o.store.currentSpace? = c.mem.currentSpace? := by
    obtain ⟨_, eqP⟩ := (WriteRequest.frame c).eq
    obtain ⟨_, eqR⟩ := wPost.returned.frame.eq
    have spPrep : (WriteRequest.prepared c).currentSpace? = c.mem.currentSpace? := by rw [eqP]; rfl
    have spMid : mid.store.currentSpace? = resumed.currentSpace? := by rw [eqR]; rfl
    exact elapsed.memory.1.trans (spMid.trans (hs.trans spPrep))
  -- 1. `mPre` matches `c.mem` on all `stdout` fields
  have preField (off bits : Nat) (hpos : 0 < bits / 8) (hhi : off + bits / 8 ≤ Musl.Stdio.fileBytes) :
      field mPre stdout off bits = field c.mem stdout off bits := by
    have ranges := hScratch.replyRanges wPost.loop.sp (congrArg Prod.fst wPost.loop.controls) hs hb
    have hOutHi : (stdout + BitVec.ofNat 64 off).toNat + bits / 8 ≤ 0x419000 := by
      have aEq := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
      have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      rw [aEq]; omega
    have hSubOut : Within (stdout + BitVec.ofNat 64 off, bits / 8) (stdout, Musl.Stdio.fileBytes) := by
      have aEq := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (by decide) (show off < Musl.Stdio.fileBytes by omega)
      unfold Within; dsimp only; rw [aEq]; omega
    have outApart (w : Range) (hw : w ∈ StackWords.ranges c (WriteRequest.spills c) ++ WriteRequest.errnoRanges c) :
        Apart c.mem (stdout + BitVec.ofNat 64 off) (bits / 8) w.1 w.2 := by
      have hmem : w ∈ WriteRequest.preciseWrites c := List.mem_append_left _ hw
      have hHiW := p.window.high
      have hLowW := p.window.low
      have hSbW := p.layout.stackBase
      have hNotFile : 0x419000 ≤ w.1.toNat ∨ Within w (0x4180ac, 4) := by
        rcases List.mem_append.mp hw with hSp | hEr
        · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSp
          simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSp
          obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSp
          have hb1 : 1 ≤ i.val := by rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
          have eq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * i.val) := by
            unfold StackWords.slot; rw [hRsp, sub_sub_ofNat_eq']
          have ilt := i.isLt
          have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (d + 8 * i.val) := by
            rw [eq]; exact p.window.at_ (by omega)
          exact .inl (by dsimp only; omega)
        · unfold WriteRequest.errnoRanges at hEr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hEr
          rcases hEr with rfl | rfl | rfl | rfl
          · have eq : WriteRequest.linkSlot c = (mainBase entry + 968) - BitVec.ofNat 64 (d + 112) := by
              unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x; rw [BitVec.ofNat_add]; bv_omega
            have sNat : (WriteRequest.linkSlot c).toNat = (mainBase entry + 968).toNat - (d + 112) := by
              rw [eq]; exact p.window.at_ (by omega)
            exact .inl (by dsimp only; omega)
          · have eq : WriteRequest.linkSlot c - 16 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 128) := by
              unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x; rw [BitVec.ofNat_add]; bv_omega
            have sNat : (WriteRequest.linkSlot c - 16).toNat = (mainBase entry + 968).toNat - (d + 128) := by
              rw [eq]; exact p.window.at_ (by omega)
            exact .inl (by dsimp only; omega)
          · have eq : WriteRequest.linkSlot c - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 144) := by
              unfold WriteRequest.linkSlot; rw [hRsp]; generalize mainBase entry + 968 = x; rw [BitVec.ofNat_add]; bv_omega
            have sNat : (WriteRequest.linkSlot c - 32).toNat = (mainBase entry + 968).toNat - (d + 144) := by
              rw [eq]; exact p.window.at_ (by omega)
            exact .inl (by dsimp only; omega)
          · have hEqE : Musl.errnoSlot (WriteRequest.prepared c) (word c.args 53) = 0x4180ac := by
              have prepFr := WriteRequest.frame c
              have eqL : memLoad (WriteRequest.prepared c) 0x418078 64 = memLoad c.mem 0x418078 64 := by
                apply prepFr.load_disj p.window.injective (by decide)
                intro u hu
                unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
                simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                obtain ⟨⟨i, _⟩, hi, rfl⟩ := hu
                have hb1 : 1 ≤ i.val := by rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
                have eq : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (d + 8 * i.val) := by
                  unfold StackWords.slot; rw [hRsp, sub_sub_ofNat_eq']
                have ilt := i.isLt
                have sNat : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (d + 8 * i.val) := by
                  rw [eq]; exact p.window.at_ (by omega)
                have hTp : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
                exact ⟨by dsimp only; omega, .inl (by dsimp only; change (0x418078 : BitVec 64).toNat + 8 ≤ _; omega)⟩
              unfold Musl.errnoSlot; rw [hFs, eqL.trans p.errno.2.1]; decide
            rw [hEqE]; exact .inr ⟨Nat.le_refl _, Nat.le_refl _⟩
      have rspNatW : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
        rw [hRsp]; exact p.window.at_ (by omega : d ≤ 32712)
      have wLim : w.1.toNat + w.2 ≤ Memory.userLimit := by
        have := (pwF w hmem).2; omega
      apply p.window.injective.apart (Nat.le_trans hOutHi (by decide)) wLim
      rcases hNotFile with hSt | hE
      · exact .inl (by change (stdout + BitVec.ofNat 64 off).toNat + bits / 8 ≤ w.1.toNat; omega)
      · exact NumDisjoint.within hSubOut hE (by unfold NumDisjoint; decide)
    have hLowOff := (acc0.readAt off (bits / 8) hhi hpos).1
    apply (frPre.load hLowOff (fun w hw =>
      Apart.of_space' viewRes (outApart w (List.mem_append_right _ (ranges w hw))))).trans
    exact (Musl.memLoad_of_memory hs hb _ _).trans
      ((WriteRequest.frame c).load hLowOff (fun w hw => outApart w (List.mem_append_left _ hw)))
  -- 2. `FileRep mid.store stdout .stdout` → `FileRep o.store stdout .stdout`
  have accPre : FileAccess mPre (WriteRequest.file c) := hFileEq.symm ▸ WriteRequest.fileAccessOfSpace acc0 viewPre
  have hChanged : mid.store = WriteRequest.failed c mPre ∨ mid.store = WriteRequest.completed c mPre := by
    rw [hStore]; split <;> simp
  have outRepMid : FileRep mid.store stdout .stdout := by
    have rdMid {a n} (h : Readable c.mem a n) : Readable mid.store a n := ⟨h.1, Accessible.of_space' viewMid h.2⟩
    have wrMid {a n} (h : Writable Img.code c.mem a n) : Writable Img.code mid.store a n :=
      ⟨h.1, Accessible.of_space' viewMid h.2.1, fun x hx => Apart.of_space' viewMid (h.2.2 x hx)⟩
    have keepO (off bits : Nat) (h1 : 0 < bits / 8) (h2 : off + bits / 8 ≤ Musl.Stdio.fileBytes)
        (h3 : 4 ≤ off) (h4 : off + bits / 8 ≤ 32 ∨ 48 ≤ off) (h5 : off + bits / 8 ≤ 56 ∨ 64 ≤ off) :
        field mid.store stdout off bits = field c.mem stdout off bits :=
      (hFileEq ▸ WriteRequest.resetOther accPre hChanged off bits h1 h2 h3 h4 h5).trans
        (preField off bits h1 h2)
    have flMid : field mid.store stdout 0 32 &&& ~~~48 = FileKind.stdout.baseFlags := by
      have rf := hFileEq ▸ WriteRequest.resetFlags accPre hChanged
      rw [rf, preField 0 32 (by decide) (by decide)]
      exact rep.flags
    have wbMid : WriteBounds (FileKind.buffer stdout .stdout) (field mid.store stdout 56 64)
        (field mid.store stdout 40 64) (field mid.store stdout 32 64) FileKind.stdout.capacity := by
      rcases hChanged with hF | hC
      · rw [hF]
        have fr := WriteRequest.failedReset accPre
        rw [hFileEq] at fr
        exact .inl ⟨fr.base, fr.pos, fr.end_⟩
      · rw [hC]
        have cr := WriteRequest.completedReset accPre
        rw [hFileEq] at cr
        have b88 := (preField 88 64 (by decide) (by decide)).trans rep.buf
        have s96 := (preField 96 64 (by decide) (by decide)).trans rep.size
        rw [cr.base, cr.pos, cr.end_, b88, s96]
        right
        unfold FileKind.buffer FileKind.capacity
        refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_⟩ <;> decide
    refine {
      nonnull := rep.nonnull
      readable := rdMid rep.readable
      writable := wrMid rep.writable
      descriptor := (keepO 120 32 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans rep.descriptor
      getlnUnused := (keepO 168 64 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans rep.getlnUnused
      lock := (keepO 140 32 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans rep.lock
      stderrLbf := fun h => by cases h
      flags := flMid
      callbacks := ?_
      buf := (keepO 88 64 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans rep.buf
      size := (keepO 96 64 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))).trans rep.size
      bufLow := rep.bufLow
      bufRead := rdMid rep.bufRead
      bufWrite := wrMid rep.bufWrite
      readBounds := ?_
      writeBounds := wbMid
      noPendingWrite := fun h => (h rfl).elim
      noPendingRead := ?_
    }
    · simpa only [Callbacks,
        keepO 24 64 (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide)),
        keepO 80 64 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide)),
        keepO 64 64 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide)),
        keepO 72 64 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))] using rep.callbacks
    · rw [keepO 8 64 (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide)),
          keepO 16 64 (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide))]
      exact rep.readBounds
    · intro _
      rw [keepO 8 64 (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide)),
          keepO 16 64 (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide))]
      exact rep.noPendingRead (.inl rfl)
  have outRepO : FileRep o.store stdout .stdout := fileRep_afterTimers elapsed outRepMid
  -- 3. `PipeInputWindow`, `pipeSpent`, `PipeStdioInv`, and `aboveKept` via `writerReturnFrame`
  have wFrame := Output.writerReturnFrame hPostCopy hScratch
  have bytesOut : ∀ x : Ptr, x.toNat < Memory.userLimit →
      (∀ w ∈ WriteRequest.preciseWrites c, Apart c.mem x 1 w.1 w.2) →
      memByte o.store x = memByte c.mem x := fun x hx hap =>
    memByte_eq_of_memLoad8 (wFrame.2 x 8 (by change x.toNat + 1 ≤ _; omega) hap)
  have errApart : ∀ off, off = 40 ∨ off = 56 → ∀ r ∈ WriteRequest.preciseWrites c,
      Apart c.mem (stderr + BitVec.ofNat 64 off) 8 r.1 r.2 := by
    intro off hoff r hr
    have hLowE : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by
      rcases hoff with rfl | rfl <;> decide
    have hSubE : Within (stderr + BitVec.ofNat 64 off, 8) (stderr, Musl.Stdio.fileBytes) := by
      rcases hoff with rfl | rfl <;> (unfold Within; decide)
    have sf := stdoutWriteRange_staticFacts (stderr, Musl.Stdio.fileBytes) (by simp)
    have d := stdoutWriteRange_disj (pwF r hr).1 hLowE
      (NumDisjoint.within hSubE ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.1)
      (NumDisjoint.within hSubE ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.1)
      (NumDisjoint.within hSubE ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.2)
    exact p.window.injective.apart (Nat.le_trans hLowE (by decide)) d.1 d.2
  have spentLe : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l c.mem + (WriteRequest.count c).toNat := by
    rw [Guide.spentAfterTimers l elapsed]
    exact stdoutWriterCost wPost hScratch hFileEq (hFileEq.symm ▸ rep) (hFileEq.symm ▸ acc0) errApart
  have inApartC : ∀ off, off = 8 ∨ off = 16 → ∀ r ∈ WriteRequest.preciseWrites c,
      Apart c.mem (stdin + BitVec.ofNat 64 off) 8 r.1 r.2 := by
    intro off hoff r hr
    have hLowI : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by
      rcases hoff with rfl | rfl <;> decide
    have hSubI : Within (stdin + BitVec.ofNat 64 off, 8) (stdin, Musl.Stdio.fileBytes) := by
      rcases hoff with rfl | rfl <;> (unfold Within; decide)
    have sf := stdoutWriteRange_staticFacts (stdin, Musl.Stdio.fileBytes) (by simp)
    have d := stdoutWriteRange_disj (pwF r hr).1 hLowI
      (NumDisjoint.within hSubI ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.1)
      (NumDisjoint.within hSubI ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.1)
      (NumDisjoint.within hSubI ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.2)
    exact p.window.injective.apart (Nat.le_trans hLowI (by decide)) d.1 d.2
  have inRepC : FileRep c.mem stdin .stdin := stdio.staticIn
  have inApartB : ∀ i, (field c.mem stdin 8 64).toNat + i < (field c.mem stdin 16 64).toNat →
      ∀ r ∈ WriteRequest.preciseWrites c, Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 r.1 r.2 := by
    intro i hi r hr
    have hBound := ChatPersistent.stdinLiveByteBound inRepC hi
    have hSub : Within (field c.mem stdin 8 64 + BitVec.ofNat 64 i, 1) (0x4177e8, 1024) := by
      rcases inRepC.readBounds with ⟨z0, z1⟩ | ⟨r1, r2, r3⟩
      · rw [z0, z1] at hi; simp at hi
      · have hBufEq : (FileKind.buffer stdin .stdin).toNat = (0x4177e8 : BitVec 64).toNat := by
          unfold FileKind.buffer; decide
        have hCapEq : FileKind.stdin.capacity = 1024 := rfl
        rw [hBufEq] at r1; rw [hBufEq, hCapEq] at r3
        have hBHi : (0x4177e8 : BitVec 64).toNat + 1024 ≤ 0x419000 := by decide
        have hLim : (0x419000 : Nat) < 2 ^ 64 := by decide
        have aEq : (field c.mem stdin 8 64 + BitVec.ofNat 64 i).toNat = (field c.mem stdin 8 64).toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        unfold Within; dsimp only; rw [aEq]; omega
    have sf := stdoutWriteRange_staticFacts (0x4177e8, 1024) (by simp)
    have d := stdoutWriteRange_disj (pwF r hr).1 hBound
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.1)
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.1)
      (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.2)
    exact p.window.injective.apart (Nat.le_trans hBound (by decide)) d.1 d.2
  have input' : PipeInputWindow l { l.initial with external := o.store } remaining :=
    Guide.windowAfterTimers elapsed (writerInputWindow wPost hScratch input inApartC inApartB)
  have stdin' : StdinWindow l { l.initial with external := o.store } := by
    obtain ⟨n, hn⟩ := stdio.input
    exact ⟨n, Guide.windowAfterTimers elapsed (writerInputWindow wPost hScratch hn inApartC inApartB)⟩
  have pf' : PipeFrame l { l.initial with external := o.store } :=
    pipeFrame_of_pipeWrite stdio.pipes hPostCopy hPos hSmall
  have stdio' : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } :=
    stdioInv_of_stdout_update stdio p spO pf' outRepO stdin' (by omega)
      (fun w hw => (pwF w hw).1) bytesOut
  -- 4. `SuccessfulBytes`: if `clearFile stdout o.store`, then `¬ ErrorResult raw`, so `.full` occurred!
  have succ : SuccessfulBytes (formatterSink l) stdout
      (WriteRequest.chunk c.mem ⟨(word c.args 6).toNat, (word c.args 2).toNat⟩) c.mem o.store := by
    intro hClear
    have hClearMid : memLoad mid.store stdout 32 &&& 32#32 = 0 := by
      have eqF := memLoad_afterTimers elapsed stdout 32
      exact eqF ▸ hClear
    have hNoErr : ¬ Musl.ErrorResult (word v 0) := by
      intro hErr
      have hMidFail : mid.store = WriteRequest.failed c mPre := by
        rw [hStore, ite_eq_left hErr]
      have hSet := failed_sets_error_flag accPre
      rw [hFileEq] at hSet
      exact hSet (hMidFail ▸ hClearMid)
    have hMidComp : mid.store = WriteRequest.completed c mPre := by
      rw [hStore, ite_eq_right hNoErr]
    have hClearC : clearFile stdout c.mem := by
      have eq1 : memLoad mid.store stdout 32 = memLoad mPre stdout 32 := by
        rw [hMidComp]; exact hFileEq ▸ completed_keeps_flag accPre
      have eq2 : memLoad mPre stdout 32 = memLoad c.mem stdout 32 := by
        simpa [field] using preField 0 32 (by decide) (by decide)
      unfold clearFile; rw [← eq2, ← eq1]; exact hClearMid
    -- Also `Musl.Stdio.pending o.store stdout = 0`
    have hPendO : Musl.Stdio.pending o.store stdout = 0 := by
      have eq40 : field o.store stdout 40 64 = field mid.store stdout 40 64 := memLoad_afterTimers elapsed (stdout + 40) 64
      have eq56 : field o.store stdout 56 64 = field mid.store stdout 56 64 := memLoad_afterTimers elapsed (stdout + 56) 64
      have cr := WriteRequest.completedReset accPre
      rw [hFileEq] at cr
      unfold Musl.Stdio.pending
      rw [eq40, eq56, hMidComp, cr.pos, cr.base, Nat.sub_self]
    -- Show `wPost.effect` is `.full`, so sink grew by `WriteRequest.outputBytes c`
    have hSinkEq : Spec.Llama2c.pipeBytes { l.initial with external := mid.store } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink ++ WriteRequest.outputBytes c := by
      have hNoErrRaw : ¬ Musl.ErrorResult raw := wPost.rax ▸ hNoErr
      have pipesPrep : (WriteRequest.prepared c).pipes = c.mem.pipes := by
        obtain ⟨_, eqP⟩ := (WriteRequest.frame c).eq; rw [eqP]
      have pipesExp : prior.pipes = (WriteRequest.prepared c).pipes := pipes_afterTimers hExpPre
      have pipesBefore : before.external.pipes = c.mem.pipes := by
        have h1 := congrArg KernelData.pipes hPhPre.eq_tasks
        exact h1.trans (pipesExp.trans pipesPrep)
      have pipesMid : mid.store.pipes = kernel.pipes := by
        obtain ⟨_, eqR⟩ := wPost.returned.frame.eq
        have h1 := congrArg KernelData.pipes wPost.phase.eq_tasks
        exact (show mid.store.pipes = resumed.pipes by rw [eqR]).trans h1
      cases wPost.effect with
      | importFault => exact (hNoErrRaw (Musl.errorResult_result _)).elim
      | noMemory _ => exact (hNoErrRaw (Musl.errorResult_result _)).elim
      | copyFault _ => exact (hNoErrRaw (Musl.errorResult_result _)).elim
      | empty nil =>
        have : WriteRequest.byteCount c = 0 := by rw [← WriteRequest.outputLength, nil]; rfl
        omega
      | @full q hit =>
        unfold Spec.Llama2c.pipeBytes KernelData.pipe?
        rw [pipesMid, ← pipesBefore]
        have hIns : (Pipe.afterWrite before.external l.ports.sink (Pipe.putBytes q (WriteRequest.outputBytes c))).pipes.get? l.ports.sink =
            some (Pipe.putBytes q (WriteRequest.outputBytes c)) := by
          simp [Pipe.afterWrite, KernelData.notifyPipeReaders]
        have hHit : before.external.pipes.get? l.ports.sink = some q := hit
        dsimp only
        rw [hIns, hHit]
        simp [Pipe.putBytes_bytes]
    have hOutputDecomp : WriteRequest.outputBytes c =
        WriteRequest.chunk c.mem ⟨(field c.mem stdout 56 64).toNat, Musl.Stdio.pending c.mem stdout⟩ ++
        WriteRequest.chunk c.mem ⟨(word c.args 6).toNat, (word c.args 2).toNat⟩ := by
      unfold WriteRequest.outputBytes WriteRequest.entries
      by_cases hEmp : WriteRequest.pos c = WriteRequest.base c
      · simp only [hEmp, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hP0 : Musl.Stdio.pending c.mem stdout = 0 := by
          unfold Musl.Stdio.pending; rw [← hFileEq]; unfold WriteRequest.pos WriteRequest.base at hEmp; rw [hEmp, Nat.sub_self]
        rw [hP0]; rfl
      · simp only [hEmp, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hBc := WriteRequest.bufferedCount (hFileEq.symm ▸ rep)
        rw [hFileEq] at hBc
        unfold WriteRequest.bufferVec WriteRequest.callerVec WriteRequest.base WriteRequest.bytes WriteRequest.count
        rw [hFileEq, hBc]
    refine ⟨hClearC, ?_⟩
    change pipeContents l stdout o.store = pipeContents l stdout c.mem ++ _
    rw [Output.contentsAfterTimers l stdout elapsed]
    unfold pipeContents
    have hPendMid : Musl.Stdio.pending mid.store stdout = 0 := by
      have eq40 : field o.store stdout 40 64 = field mid.store stdout 40 64 := memLoad_afterTimers elapsed (stdout + 40) 64
      have eq56 : field o.store stdout 56 64 = field mid.store stdout 56 64 := memLoad_afterTimers elapsed (stdout + 56) 64
      unfold Musl.Stdio.pending at hPendO ⊢
      rw [← eq40, ← eq56]; exact hPendO
    rw [hPendMid, hSinkEq, hOutputDecomp]
    simp [WriteRequest.chunk, List.append_assoc]
  have sbk : StdoutBytesKept entry c.rsp c.mem o.store := by
    have hLocF := p.preciseWrites_facts hFile hFs hd1 hd2 hRsp
    have hLow := p.window.low; have hHi := p.window.high
    have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
      rw [hRsp]; exact p.window.at_ (by omega : d ≤ 32712)
    exact StdoutBytesKept.of_bytes p bytesOut
      (fun w hw => StdoutBytesKept.of_local_stdout (hLocF w hw).1 (pwF w hw).1 (pwF w hw).2)
      (by omega)
  have aboveKept : ∀ x : Ptr, c.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o.store x = memByte c.mem x :=
    sbk.above p (by have hLow := p.window.low; rw [hRsp, p.window.at_ (by omega : d ≤ 32712)]; omega)
  exact ⟨p', stdio', input', spentLe, succ, aboveKept, sbk⟩

/-! ### `__stdout_write` (`FirstProbe`) state transport -/

private theorem stdoutWrites_facts {l entry} {c : Call} (p : ChatPersistent l entry c.mem)
    (hFile : word c.args 7 = stdout)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 32 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d) :
    ∀ w ∈ StdoutWrite.writes c,
      StdoutWriteRange w ∧ w.1.toNat + w.2 ≤ c.rsp.toNat ∧
        (Within w (stdout + 72, 8) ∨ Within w (stdout + 144, 4) ∨
          (0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ c.rsp.toNat)) := by
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega : d ≤ 32712)
  have hOut72 : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
  have hOut144 : (stdout + 144).toNat + 4 ≤ 0x419000 := by decide
  intro w hw
  unfold StdoutWrite.writes at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · rw [hFile]
    exact ⟨.inr (.inl (by unfold Within; decide)), by dsimp only; omega, .inl ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  · have eq16 : c.rsp - 16 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 16) := by
      change c.rsp - BitVec.ofNat 64 16 = _; rw [hRsp, sub_sub_ofNat_eq']
    have s16 : (c.rsp - 16).toNat = (mainBase entry + 968).toNat - (d + 16) := by
      rw [eq16]; exact p.window.at_ (by omega)
    exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega,
      .inr (.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩
  · rw [hFile]
    exact ⟨.inr (.inl (by unfold Within; decide)), by dsimp only; omega, .inr (.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)⟩
  · have eq32 : c.rsp - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 32) := by
      change c.rsp - BitVec.ofNat 64 32 = _; rw [hRsp, sub_sub_ofNat_eq']
    have s32 : (c.rsp - 32).toNat = (mainBase entry + 968).toNat - (d + 32) := by
      rw [eq32]; exact p.window.at_ (by omega)
    exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega,
      .inr (.inr ⟨by dsimp only; omega, by dsimp only; omega⟩)⟩

private theorem stdoutWrites_apart_range {l entry} {c : Call} (p : ChatPersistent l entry c.mem)
    (hFile : word c.args 7 = stdout)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 32 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    {a : Ptr} {n : Nat} (hLowA : a.toNat + n ≤ Memory.userLimit)
    (hCase : (a.toNat + n ≤ 0x419000 ∧ NumDisjoint (a, n) (stdout + 72, 8) ∧
              NumDisjoint (a, n) (stdout + 144, 4)) ∨ c.rsp.toNat ≤ a.toNat) :
    ∀ w ∈ StdoutWrite.writes c, Apart c.mem a n w.1 w.2 := by
  have wf := stdoutWrites_facts p hFile hd1 hd2 hRsp
  have hLow := p.window.low
  have hHi := p.window.high
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega : d ≤ 32712)
  intro w hw
  have f := wf w hw
  have wLim : w.1.toNat + w.2 ≤ Memory.userLimit := by omega
  apply p.window.injective.apart hLowA wLim
  rcases hCase with ⟨hHiA, h72, h144⟩ | hAbove
  · rcases f.2.2 with w72 | w144 | wSt
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ w72 h72
    · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ w144 h144
    · exact .inl (by change a.toNat + n ≤ w.1.toNat; omega)
  · exact .inr (by change w.1.toNat + w.2 ≤ a.toNat; omega)

/-- Complete state transport across a first-use `__stdout_write` call
    (`FirstProbe.spec.post`) on `stdout` below `Alloc.sp`. -/
theorem stdoutFirstProbe_state {entry H} {a : FirstProbe.Context} {o rs remaining}
    (p : ChatPersistent a.launch entry a.caller.mem)
    (stdio : PipeStdioInv a.launch (FileHeap.owns H) [] { a.launch.initial with external := a.caller.mem })
    (input : PipeInputWindow a.launch { a.launch.initial with external := a.caller.mem } remaining)
    (hFile : word a.caller.args 7 = stdout) (hFs : word a.caller.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 176 ≤ 32712)
    (hRsp : a.caller.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hSrcRead : Readable a.caller.mem (word a.caller.args 6) (word a.caller.args 2).toNat)
    (hSrcSafe : (word a.caller.args 6).toNat + (word a.caller.args 2).toNat ≤ 0x416fa0 ∨
      a.caller.rsp.toNat ≤ (word a.caller.args 6).toNat)
    (hPos : 0 < WriteRequest.byteCount a.caller) (hSmall : WriteRequest.byteCount a.caller ≤ 4096)
    (hBudget : Loop.pipeSpent a.launch a.caller.mem + (word a.caller.args 2).toNat ≤ Spec.Llama2c.outMax)
    (hInnerScratch : ∀ before m, FirstProbe.Probed a before m →
      ∀ inner, StdoutWrite.Child a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m inner →
        WriteRequest.Scratch inner)
    (hPost : FirstProbe.spec.post a o rs) :
    ChatPersistent a.launch entry o.store ∧
      PipeStdioInv a.launch (FileHeap.owns H) [] { a.launch.initial with external := o.store } ∧
      PipeInputWindow a.launch { a.launch.initial with external := o.store } remaining ∧
      Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch a.caller.mem + (word a.caller.args 2).toNat ∧
      SuccessfulBytes (formatterSink a.launch) stdout
        (WriteRequest.chunk a.caller.mem ⟨(word a.caller.args 6).toNat, (word a.caller.args 2).toNat⟩)
        a.caller.mem o.store ∧
      (∀ x : Ptr, a.caller.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte o.store x = memByte a.caller.mem x) ∧
      StdoutBytesKept entry a.caller.rsp a.caller.mem o.store := by
  have pO := p.afterFirstProbe hFile hFs hd1 hd2 hRsp hPost hInnerScratch
  obtain ⟨_, _, before, m, inner, mid, tail, kernel, _, _, io, child, wPost, _, lastExp, _, _⟩ := hPost
  have pref := io.prefix child
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have rspNat : a.caller.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega : d ≤ 32712)
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [mainBase_usrSent_eq' entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have prefLoad {x : Ptr} {bits : Nat} (hLowX : x.toNat + bits / 8 ≤ Memory.userLimit)
      (hCase : (x.toNat + bits / 8 ≤ 0x419000 ∧ NumDisjoint (x, bits / 8) (stdout + 72, 8) ∧
                NumDisjoint (x, bits / 8) (stdout + 144, 4)) ∨ a.caller.rsp.toNat ≤ x.toNat) :
      memLoad inner.mem x bits = memLoad a.caller.mem x bits :=
    pref.load x bits hLowX (stdoutWrites_apart_range p hFile hd1 (by omega) hRsp hLowX hCase)
  -- Step 1: `a.caller.mem` → `installed a.caller` → `prior` → `m` → `inner.mem`
  have instFr := StdoutWrite.installedFrame a.caller
  have spInst : (StdoutWrite.installed a.caller).currentSpace? = a.caller.mem.currentSpace? := by
    obtain ⟨_, eq⟩ := instFr.eq; rw [eq]; rfl
  obtain ⟨prior, hExp1, hPh1⟩ := io.entered
  have curPrior := hPh1.current.symm.trans io.current
  have phases := hPh1.trans io.resumed
  have phMem := phases.memory curPrior
  have chFr := StdoutWrite.childFrame a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m
  have spChild : (StdoutWrite.childStore a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m).currentSpace? = m.currentSpace? := by
    obtain ⟨_, eq⟩ := chFr.eq; rw [eq]; rfl
  have spInner : inner.mem.currentSpace? = a.caller.mem.currentSpace? := by
    rw [child.memory]
    exact spChild.trans (phMem.1.trans (hExp1.memory.1.trans spInst))
  have pfInner : PipeFrame a.launch { a.launch.initial with external := inner.mem } := by
    rw [child.memory]
    exact pipeFrame_of_kept (pipeFrame_afterPhase phases (pipeFrame_afterTimers hExp1
      (pipeFrame_of_kept stdio.pipes instFr))) chFr
  have spillEq : a.caller.rsp - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 32) := by
    change a.caller.rsp - BitVec.ofNat 64 32 = _; rw [hRsp, sub_sub_ofNat_eq']
  have spF := p.belowChatSp_facts (w := (a.caller.rsp - 32, 8)) (k := d + 32)
    (by omega) (by omega) (by dsimp only; omega) spillEq
  have pInner : ChatPersistent a.launch entry inner.mem := by
    have pInst : ChatPersistent a.launch entry (StdoutWrite.installed a.caller) := by
      apply p.afterLocalWrites instFr
      · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]; exact .inr (.inr (.inl (by unfold Within; decide)))
      · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]; unfold NumDisjoint; decide
      · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]
        have : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
        exact .inr (by dsimp only; omega)
    have pM := ((pInst.afterTimers hExp1).afterPhaseChanged hPh1 curPrior).afterPhaseChanged io.resumed io.current
    rw [child.memory]
    apply pM.afterLocalWrites chFr
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; exact .inr (.inr (.inl (by unfold Within; decide)))
      · exact spF.1
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; unfold NumDisjoint; decide
      · exact spF.2.1
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; have : (stdout + 144).toNat + 4 ≤ 0x419000 := by decide
        exact .inr (by dsimp only; omega)
      · exact spF.2.2.1
  have prefBytes : ∀ x : Ptr, x.toNat < Memory.userLimit →
      (∀ w ∈ StdoutWrite.writes a.caller, Apart a.caller.mem x 1 w.1 w.2) →
      memByte inner.mem x = memByte a.caller.mem x := fun x hx hap =>
    memByte_eq_of_memLoad8 (pref.load x 8 (by change x.toNat + 1 ≤ _; omega) hap)
  have wfAll := stdoutWrites_facts p hFile hd1 (by omega) hRsp
  have inputInner : PipeInputWindow a.launch { a.launch.initial with external := inner.mem } remaining :=
    pipeInputWindow_of_stdout_writes p stdio.staticIn input spInner
      (by simp only [KernelData.pipe?, pref.pipes]) (fun w hw => (wfAll w hw).1) prefBytes
  have o40 : field inner.mem stdout 40 64 = field a.caller.mem stdout 40 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have o56 : field inner.mem stdout 56 64 = field a.caller.mem stdout 56 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have e40 : field inner.mem stderr 40 64 = field a.caller.mem stderr 40 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have e56 : field inner.mem stderr 56 64 = field a.caller.mem stderr 56 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have spentInner : Loop.pipeSpent a.launch inner.mem = Loop.pipeSpent a.launch a.caller.mem := by
    change (Spec.Llama2c.pipeBytes { a.launch.initial with external := inner.mem } a.launch.ports.sink).length +
      Musl.Stdio.pending inner.mem stdout + Musl.Stdio.pending inner.mem stderr =
      (Spec.Llama2c.pipeBytes { a.launch.initial with external := a.caller.mem } a.launch.ports.sink).length +
      Musl.Stdio.pending a.caller.mem stdout + Musl.Stdio.pending a.caller.mem stderr
    have pbEq : Spec.Llama2c.pipeBytes { a.launch.initial with external := inner.mem } a.launch.ports.sink =
        Spec.Llama2c.pipeBytes { a.launch.initial with external := a.caller.mem } a.launch.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pref.pipes]
    unfold Musl.Stdio.pending; rw [pbEq, o40, o56, e40, e56]
  have outRepInner : FileRep inner.mem stdout .stdout := by
    have rep := stdio.staticOut
    have rdIn {x n} (h : Readable a.caller.mem x n) : Readable inner.mem x n :=
      ⟨h.1, Accessible.of_space' pref.space h.2⟩
    have wrIn {x n} (h : Writable Img.code a.caller.mem x n) : Writable Img.code inner.mem x n :=
      ⟨h.1, Accessible.of_space' pref.space h.2.1, fun y hy => Apart.of_space' pref.space (h.2.2 y hy)⟩
    have keepField (off bits : Nat) (hLowF : (stdout + BitVec.ofNat 64 off).toNat + bits / 8 ≤ 0x419000)
        (h72 : NumDisjoint (stdout + BitVec.ofNat 64 off, bits / 8) (stdout + 72, 8))
        (h144 : NumDisjoint (stdout + BitVec.ofNat 64 off, bits / 8) (stdout + 144, 4)) :
        field inner.mem stdout off bits = field a.caller.mem stdout off bits :=
      prefLoad (Nat.le_trans hLowF (by decide)) (.inl ⟨hLowF, h72, h144⟩)
    have eq72 : field inner.mem stdout 72 64 = 0x40efff := by
      have acc := p.stdoutAccess rep
      have wr72 : Writable Img.code a.caller.mem (stdout + 72) 8 := acc.writeAt 72 8 (by decide) (by decide)
      have vInst : memLoad (StdoutWrite.installed a.caller) (stdout + 72) 64 = 0x40efff := by
        unfold StdoutWrite.installed; rw [hFile]
        exact memLoad_memStore_kernel Img.code a.caller.mem (stdout + 72) (by decide) (by decide) _ wr72
      have vPrior : memLoad prior (stdout + 72) 64 = 0x40efff :=
        (memLoad_afterTimers hExp1 _ _).trans vInst
      have vM : memLoad m (stdout + 72) 64 = 0x40efff :=
        (Musl.memLoad_of_memory phMem.1 phMem.2 _ _).trans vPrior
      rw [child.memory]
      have vCh : memLoad (StdoutWrite.childStore a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m) (stdout + 72) 64 =
          memLoad m (stdout + 72) 64 := by
        apply chFr.load (by decide)
        intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have viewM : Memory.space m = Memory.space a.caller.mem :=
          (congrArg (·.getD {}) (phMem.1.trans hExp1.memory.1)).trans instFr.space
        apply Apart.of_space' viewM
        rcases hw with rfl | rfl
        · rw [hFile]; exact acc.apartAt 72 8 144 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
        · have : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
          have hSp1 := spF.2.2.2.1; dsimp only at hSp1
          exact p.window.injective.apart (by decide) spF.2.2.2.2 (.inl (by dsimp only; omega))
      exact vCh.trans vM
    exact {
      nonnull := rep.nonnull
      readable := rdIn rep.readable
      writable := wrIn rep.writable
      descriptor := (keepField 120 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.descriptor
      getlnUnused := (keepField 168 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.getlnUnused
      lock := (keepField 140 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.lock
      stderrLbf := fun h => by cases h
      flags := by rw [keepField 0 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.flags
      callbacks := ⟨(keepField 24 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.1,
        (keepField 80 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.2.1,
        (keepField 64 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.2.2.1,
        .inr eq72⟩
      buf := (keepField 88 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.buf
      size := (keepField 96 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.size
      bufLow := rep.bufLow
      bufRead := rdIn rep.bufRead
      bufWrite := wrIn rep.bufWrite
      readBounds := by rw [keepField 8 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide),
             keepField 16 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.readBounds
      writeBounds := by rw [o56, o40, keepField 32 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.writeBounds
      noPendingWrite := fun h => (h rfl).elim
      noPendingRead := fun _ => by rw [keepField 8 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide),
                      keepField 16 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.noPendingRead (.inl rfl)
    }
  have stdinInner : StdinWindow a.launch { a.launch.initial with external := inner.mem } := by
    obtain ⟨n, hn⟩ := stdio.input
    exact ⟨n, pipeInputWindow_of_stdout_writes p stdio.staticIn hn spInner
      (by simp only [KernelData.pipe?, pref.pipes]) (fun w hw => (wfAll w hw).1) prefBytes⟩
  have stdioInner : PipeStdioInv a.launch (FileHeap.owns H) [] { a.launch.initial with external := inner.mem } :=
    stdioInv_of_stdout_update stdio p spInner pfInner outRepInner stdinInner
      (by rw [spentInner]; exact stdio.budget) (fun w hw => (wfAll w hw).1) prefBytes
  -- Step 2: `inner.mem` → `mid.store` via `stdoutPipeWrite_state`, then `lastExp`
  have innerFs : word inner.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst child.abi.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have pendEq : Musl.Stdio.pending inner.mem stdout = Musl.Stdio.pending a.caller.mem stdout := by
    unfold Musl.Stdio.pending; rw [o40, o56]
  have bcEq : WriteRequest.byteCount inner = WriteRequest.byteCount a.caller := by
    have b1 := WriteRequest.bufferedCount (c := inner) (k := .stdout) (by rw [WriteRequest.file, child.file.trans hFile]; exact outRepInner)
    have b2 := WriteRequest.bufferedCount (c := a.caller) (k := .stdout) (by rw [WriteRequest.file, hFile]; exact stdio.staticOut)
    rw [WriteRequest.file, child.file.trans hFile] at b1
    rw [WriteRequest.file, hFile] at b2
    unfold WriteRequest.byteCount WriteRequest.count
    rw [b1, b2, pendEq, child.count]
  have hInnerBudget : Loop.pipeSpent a.launch inner.mem + (WriteRequest.count inner).toNat ≤ Spec.Llama2c.outMax := by
    unfold WriteRequest.count; rw [spentInner, child.count]; exact hBudget
  obtain ⟨_, stdioMid, inputMid, spentMid, succMid, _, sbkMid0⟩ :=
    stdoutPipeWrite_state pInner stdioInner inputInner (child.file.trans hFile) innerFs
      (d := d + 32) (by omega) (by omega) (child.stack.trans spillEq)
      (bcEq.symm ▸ hPos) (bcEq.symm ▸ hSmall) hInnerBudget (hInnerScratch before m io inner child) wPost
  have stdioO := Loop.stdioAfterTimers stdioMid lastExp
  have inputO := Guide.windowAfterTimers lastExp inputMid
  have spentO : Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch a.caller.mem + (word a.caller.args 2).toNat := by
    rw [Guide.spentAfterTimers _ lastExp]
    unfold WriteRequest.count at spentMid
    rw [spentInner, child.count] at spentMid
    exact spentMid
  -- `SuccessfulBytes` across `a.caller.mem` → `inner.mem` → `mid.store` → `o.store`
  have chunkEq : WriteRequest.chunk inner.mem ⟨(word inner.args 6).toNat, (word inner.args 2).toNat⟩ =
      WriteRequest.chunk a.caller.mem ⟨(word a.caller.args 6).toNat, (word a.caller.args 2).toNat⟩ := by
    rw [child.source, child.count]
    apply List.ext_getElem
    · simp [WriteRequest.chunk]
    · intro i hi1 _
      simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
      apply UInt8.toBitVec_inj.mp
      have hSrcLow := hSrcRead.1
      have aEq := toNat_add_ofNat hSrcLow hi1
      apply prefLoad (by change _ + 1 ≤ _; omega)
      rcases hSrcSafe with hLo | hHiS
      · left
        have hOut72 : 0x416fa0 ≤ (stdout + 72).toNat := by decide
        have hOut144 : 0x416fa0 ≤ (stdout + 144).toNat := by decide
        refine ⟨by change _ + 1 ≤ _; omega,
          .inl (by dsimp only; change _ + 1 ≤ (stdout + 72).toNat; omega),
          .inl (by dsimp only; change _ + 1 ≤ (stdout + 144).toNat; omega)⟩
      · exact .inr (by omega)
  have prefQuiet : SuccessfulBytes (formatterSink a.launch) stdout [] a.caller.mem inner.mem := by
    intro hClearIn
    have flEq : memLoad inner.mem stdout 32 = memLoad a.caller.mem stdout 32 :=
      prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
    refine ⟨by unfold clearFile at hClearIn ⊢; rwa [← flEq], ?_⟩
    change pipeContents a.launch stdout inner.mem = pipeContents a.launch stdout a.caller.mem ++ []
    rw [List.append_nil]; unfold pipeContents
    have pbEq : Spec.Llama2c.pipeBytes { a.launch.initial with external := inner.mem } a.launch.ports.sink =
        Spec.Llama2c.pipeBytes { a.launch.initial with external := a.caller.mem } a.launch.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pref.pipes]
    rw [pbEq, o56, pendEq]
    apply congrArg (Spec.Llama2c.pipeBytes { a.launch.initial with external := a.caller.mem } a.launch.ports.sink ++ ·)
    apply List.ext_getElem
    · simp [WriteRequest.chunk]
    · intro i hi1 _
      simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
      apply UInt8.toBitVec_inj.mp
      have outRep0 : FileRep a.caller.mem stdout .stdout := stdio.staticOut
      rcases outRep0.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · unfold Musl.Stdio.pending at hi1; rw [hb0, hp0] at hi1; simp at hi1
      · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
        have hCap : FileKind.stdout.capacity = 1024 := rfl
        rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
        have hBufUser : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
        have hLowB : (field a.caller.mem stdout 56 64).toNat + Musl.Stdio.pending a.caller.mem stdout ≤ Memory.userLimit := by
          unfold Musl.Stdio.pending; omega
        have aEq := toNat_add_ofNat hLowB hi1
        have hOut72End : (stdout + 72).toNat + 8 ≤ 0x417c08 := by decide
        have hOut144End : (stdout + 144).toNat + 4 ≤ 0x417c08 := by decide
        have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
        apply prefLoad (by change _ + 1 ≤ _; omega)
        exact .inl ⟨by change _ + 1 ≤ _; unfold Musl.Stdio.pending at hi1; omega,
          .inr (by dsimp only; change (stdout + 72).toNat + 8 ≤ _; omega),
          .inr (by dsimp only; change (stdout + 144).toNat + 4 ≤ _; omega)⟩
  have succO : SuccessfulBytes (formatterSink a.launch) stdout
      (WriteRequest.chunk a.caller.mem ⟨(word a.caller.args 6).toNat, (word a.caller.args 2).toNat⟩)
      a.caller.mem o.store := by
    intro hClearO
    have hClearMid : clearFile stdout mid.store := by
      unfold clearFile at hClearO ⊢; rwa [memLoad_afterTimers lastExp stdout 32] at hClearO
    obtain ⟨hClearIn, hEmitMid⟩ := succMid hClearMid
    obtain ⟨hClear0, hEmitPref⟩ := prefQuiet hClearIn
    refine ⟨hClear0, ?_⟩
    change pipeContents a.launch stdout o.store = _
    rw [Output.contentsAfterTimers a.launch stdout lastExp]
    change pipeContents a.launch stdout mid.store = pipeContents a.launch stdout inner.mem ++ _ at hEmitMid
    change pipeContents a.launch stdout inner.mem = pipeContents a.launch stdout a.caller.mem ++ [] at hEmitPref
    rw [hEmitMid, hEmitPref, List.append_nil, chunkEq]
  have sbkO : StdoutBytesKept entry a.caller.rsp a.caller.mem o.store := by
    have spInnerNat : inner.rsp.toNat = (mainBase entry + 968).toNat - (d + 32) := by
      rw [child.stack, spillEq]; exact p.window.at_ (by omega)
    have sbkPref : StdoutBytesKept entry a.caller.rsp a.caller.mem inner.mem := by
      have wf := stdoutWrites_facts p hFile hd1 (by omega) hRsp
      apply StdoutBytesKept.of_bytes p
        (fun x hlt hAp => memByte_eq_of_memLoad8 (pref.load x 8 (by change _ + 1 ≤ _; omega) hAp))
      · intro w hw
        have f := wf w hw
        rcases f.2.2 with w72 | w144 | wSt
        · exact .inr (.inl ⟨Nat.le_trans (by decide) w72.1, Nat.le_trans w72.2 (by decide)⟩)
        · exact .inr (.inl ⟨Nat.le_trans (by decide) w144.1, Nat.le_trans w144.2 (by decide)⟩)
        · -- `w` is `(a.caller.rsp - 16, 8)` or `(a.caller.rsp - 32, 8)`
          unfold StdoutWrite.writes at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with hEq | hEq | hEq | hEq
          · rw [hEq, hFile] at wSt; dsimp only at wSt
            have : (stdout + 72).toNat < 0x419000 := by decide
            omega
          · have eq16 : a.caller.rsp - 16 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 16) := by
              change a.caller.rsp - BitVec.ofNat 64 16 = _; rw [hRsp, sub_sub_ofNat_eq']
            rw [hEq]; dsimp only
            exact .inl ⟨by rw [eq16, p.window.at_ (by omega)]; omega, by rw [eq16, p.window.at_ (by omega)]; omega⟩
          · rw [hEq, hFile] at wSt; dsimp only at wSt
            have : (stdout + 144).toNat < 0x419000 := by decide
            omega
          · rw [hEq]; dsimp only
            exact .inl ⟨by rw [spillEq, p.window.at_ (by omega)]; omega, by rw [spillEq, p.window.at_ (by omega)]; omega⟩
      · omega
    have sbkMid : StdoutBytesKept entry a.caller.rsp inner.mem mid.store :=
      sbkMid0.mono (by omega)
    have sbkLast : StdoutBytesKept entry a.caller.rsp mid.store o.store :=
      fun x _ _ _ _ _ => memByte_afterTimers lastExp x
    exact (sbkPref.trans sbkMid).trans sbkLast
  have aboveKept : ∀ x : Ptr, a.caller.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o.store x = memByte a.caller.mem x :=
    sbkO.above p (by omega)
  exact ⟨pO, stdioO, inputO, spentO, succO, aboveKept, sbkO⟩

/-! ### Admission builders from `ChatPersistent` + `PipeStdioInv` -/

private theorem subWindow {m : KernelData} {rsp : Ptr} {below above k b a : Nat}
    (w : Llama2c.Calls.Window m rsp below above)
    (hk : k + b ≤ below) (ha : a ≤ k + above) :
    Llama2c.Calls.Window m (rsp - BitVec.ofNat 64 k) b a := by
  have hLow := w.low
  have hHi := w.high
  have baseNat : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := w.at_ (by omega)
  have loEq : (rsp - BitVec.ofNat 64 k) - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (k + b) :=
    sub_sub_ofNat_eq' rsp k b
  refine ⟨by omega, by omega, ?_, ?_, w.injective⟩
  · rw [loEq]; exact w.readAt hk (by omega)
  · rw [loEq]; exact w.writeAt hk (by omega)

/-- Build `WriteRequest.Scratch c` for any `__stdio_write` call below `Alloc.sp`
    with `fs = 0x418078` and 144 bytes of stack room. -/
theorem ChatPersistent.writerScratch {l entry c}
    (p : ChatPersistent l entry c.mem)
    (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 144 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d) :
    WriteRequest.Scratch c := by
  have w : Llama2c.Calls.Window c.mem c.rsp 144 8 :=
    hRsp ▸ subWindow p.window (k := d) (b := 144) (a := 8) (by omega) (by omega)
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega)
  have hFsHi : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
  have hErrHi : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
  have hErrEq : Musl.errnoSlot c.mem (word c.args 53) = 0x4180ac := by
    unfold Musl.errnoSlot; rw [hFs, p.errno.2.1]; decide
  have t : Llama2c.Calls.Tls c.mem (word c.args 53) c.rsp 144 8 := by
    refine ⟨hFs ▸ p.errno.1, ⟨by rw [hFs]; decide, .inl (by rw [hFs]; omega)⟩,
      by rw [hErrEq]; exact p.errno.2.2.2, ⟨by rw [hErrEq]; decide, .inl (by rw [hErrEq]; omega)⟩⟩
  have fr := WriteRequest.frame c
  have w' := w.of_space fr.space
  have t' := t.kept w fr (Llama2c.Calls.slotsIn c rfl (by decide) (by decide) _)
  have addr : WriteRequest.linkSlot c = c.rsp - 112 := by unfold WriteRequest.linkSlot; bv_omega
  have errnoMem {r : Range} (hr : r ∈ WriteRequest.errnoRanges c) :
      (∃ k ∈ ([112, 128, 144] : List Nat), r = (c.rsp - BitVec.ofNat 64 k, 8)) ∨
      r = (Musl.errnoSlot (WriteRequest.prepared c) (word c.args 53), 4) := by
    simp only [WriteRequest.errnoRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inl ⟨112, by decide, Prod.ext (by unfold WriteRequest.linkSlot; bv_omega) rfl⟩
    · exact .inl ⟨128, by decide, Prod.ext (by unfold WriteRequest.linkSlot; bv_omega) rfl⟩
    · exact .inl ⟨144, by decide, Prod.ext (by unfold WriteRequest.linkSlot; bv_omega) rfl⟩
    · exact .inr rfl
  refine ⟨fun u sp fs => Llama2c.Calls.syscallRetOk w' t' (k := 112) (by decide) (by decide) u (sp.trans addr) fs,
    t'.fsRead, ?_, ?_⟩
  · have hAp := w'.outApart (x := (c.rsp - BitVec.ofNat 64 112, 8)) t'.fsOut ⟨112, by decide, by dsimp only; decide, rfl⟩
    rw [addr]; exact hAp
  · intro i live r hr
    rcases errnoMem hr with ⟨k, member, rfl⟩ | rfl
    · have hi : i.val ≤ 12 := by rcases live with a | rfl | rfl <;> first | omega | decide
      have lk : 112 ≤ k ∧ k ≤ 144 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
      apply w'.apartAt (k := 8 * i.val) (k' := k) <;> omega
    · exact (w'.outApart (x := (StackWords.slot c i, 8)) t'.errnoOut
        ⟨8 * i.val, by have := i.isLt; omega, by show 8 ≤ 8 * i.val + 8; omega, rfl⟩).symm

/-- Build `PipeWrite.WriterEntry` for a `stdout` `__stdio_write` call below `Alloc.sp`
    whose source is either static/rodata (`≤ 0x416fa0`) or on the stack at/above `c.rsp`. -/
theorem ChatPersistent.writerEntry {l entry H c sp}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := c.mem })
    (cur : c.mem.current = some l.tid)
    (hSp : c.mem.currentSpace? = some sp)
    (hFile : word c.args 7 = stdout) (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 144 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hRet : c.ret.toNat < Memory.userLimit)
    (hSrcRead : Readable c.mem (word c.args 6) (word c.args 2).toNat)
    (hSrcUser : (word c.args 6).toNat + (word c.args 2).toNat ≤ AddressSpace.userAddressLimit)
    (hSrcSafe : (word c.args 6).toNat + (word c.args 2).toNat ≤ 0x416fa0 ∨
      c.rsp.toNat ≤ (word c.args 6).toNat)
    (hCount : (word c.args 2).toNat ≤ 3072)
    (hBudget : Loop.pipeSpent l c.mem + (word c.args 2).toNat ≤ Spec.Llama2c.outMax) :
    PipeWrite.WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩ := by
  have w : Llama2c.Calls.Window c.mem c.rsp 144 8 :=
    hRsp ▸ subWindow p.window (k := d) (b := 144) (a := 8) (by omega) (by omega)
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega)
  have rep : FileRep c.mem stdout .stdout := stdio.staticOut
  have acc := p.stdoutAccess rep
  have hFileEq : WriteRequest.file c = stdout := hFile
  -- 1. `WriteRequest.Input c 1`
  have room14 : StackWords.Room 14 c := by
    refine ⟨fun i => ?_, fun i hi0 => ?_, fun i j hij => ?_⟩
    · have hi := i.isLt
      exact w.readAt (k := 8 * i.val) (by omega) (by omega)
    · have hi := i.isLt
      have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      exact w.writeAt (k := 8 * i.val) (by omega) (by omega)
    · have hi := i.isLt; have hj := j.isLt
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      exact w.apartAt (k := 8 * i.val) (k' := 8 * j.val) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hInput : WriteRequest.Input c 1 := by
    have hOutHi : stdout.toNat + 232 ≤ 0x419000 := by decide
    refine WriteRequest.Input.of_file (kind := .stdout) (hFileEq.symm ▸ rep) (hFileEq.symm ▸ acc) room14 ?_ (.inl rfl)
    intro i
    have hi := i.isLt
    have sNat : (StackWords.slot c i).toNat = c.rsp.toNat - 8 * i.val := w.at_ (by omega)
    rw [hFileEq]
    exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  -- 2. `WriteRequest.Source c sp`
  have hPendLe : Musl.Stdio.pending c.mem stdout ≤ 1024 := by
    rcases rep.writeBounds with ⟨hb, hp, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
    · unfold Musl.Stdio.pending; rw [hb, hp]; simp
    · have hCap : FileKind.stdout.capacity = 1024 := rfl
      rw [hCap] at wb4
      unfold Musl.Stdio.pending; omega
  have hBufCnt : (WriteRequest.buffered c).toNat = Musl.Stdio.pending c.mem stdout := by
    have b := WriteRequest.bufferedCount (hFileEq.symm ▸ rep)
    rwa [hFileEq] at b
  have hByteCnt : WriteRequest.byteCount c = Musl.Stdio.pending c.mem stdout + (word c.args 2).toNat := by
    unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt]
  have hSmall : WriteRequest.byteCount c ≤ 4096 := by omega
  have hSrc : WriteRequest.Source c sp := by
    have hUserLim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
    have hBufUser : ∀ v ∈ WriteRequest.entries c, v.address + v.length ≤ AddressSpace.userAddressLimit ∧
        Readable c.mem (BitVec.ofNat 64 v.address) v.length ∧
        ∀ r ∈ StackWords.ranges c (WriteRequest.spills c), Apart c.mem (BitVec.ofNat 64 v.address) v.length r.1 r.2 := by
      intro v hv
      have spillFacts : ∀ r ∈ StackWords.ranges c (WriteRequest.spills c),
          0x419000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ c.rsp.toNat := by
        intro r hr
        unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hr
        simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        obtain ⟨⟨i, _⟩, hi, rfl⟩ := hr
        have hb : 1 ≤ i.val := by rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
        have ilt := i.isLt
        have sNat : (StackWords.slot c i).toNat = c.rsp.toNat - 8 * i.val := w.at_ (by omega)
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      unfold WriteRequest.entries at hv
      split at hv
      · obtain rfl := List.mem_singleton.mp hv
        unfold WriteRequest.callerVec WriteRequest.bytes WriteRequest.count
        have hPtrC : BitVec.ofNat 64 (word c.args 6).toNat = word c.args 6 := by
          simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        refine ⟨hSrcUser, by dsimp only; rw [hPtrC]; exact hSrcRead, fun r hr => ?_⟩
        have sf := spillFacts r hr
        dsimp only; rw [hPtrC]
        apply p.window.injective.apart hSrcRead.1 (by omega)
        rcases hSrcSafe with hLo | hAbove
        · exact .inl (by change (word c.args 6).toNat + (word c.args 2).toNat ≤ r.1.toNat; omega)
        · exact .inr (by change r.1.toNat + r.2 ≤ (word c.args 6).toNat; omega)
      · rename_i hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · unfold WriteRequest.bufferVec WriteRequest.base
          rw [hFileEq, hBufCnt]
          rcases rep.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
          · unfold WriteRequest.pos WriteRequest.base at hne; rw [hFileEq, hb0, hp0] at hne; exact (hne rfl).elim
          · have hBufEq : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
            have hCap : FileKind.stdout.capacity = 1024 := rfl
            rw [hBufEq] at wb1; rw [hBufEq, hCap] at wb4
            have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
            have hLimU : (0x419000 : Nat) ≤ AddressSpace.userAddressLimit := by decide
            have hSub : (field c.mem stdout 56 64).toNat + Musl.Stdio.pending c.mem stdout ≤ 0x417c08 + 1024 := by
              unfold Musl.Stdio.pending; omega
            have hPtrB : BitVec.ofNat 64 (field c.mem stdout 56 64).toNat = field c.mem stdout 56 64 := by
              simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            refine ⟨by dsimp only; omega, ?_, fun r hr => ?_⟩
            · dsimp only; rw [hPtrB]
              exact rep.bufRead.sub (by rw [hBufEq]; omega) (by rw [hBufEq, hCap]; omega)
            · have sf := spillFacts r hr
              dsimp only; rw [hPtrB]
              exact p.window.injective.apart (by omega) (by omega)
                (.inl (by change (field c.mem stdout 56 64).toNat + Musl.Stdio.pending c.mem stdout ≤ r.1.toNat; omega))
        · unfold WriteRequest.callerVec WriteRequest.bytes WriteRequest.count
          have hPtrC : BitVec.ofNat 64 (word c.args 6).toNat = word c.args 6 := by
            simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          refine ⟨hSrcUser, by dsimp only; rw [hPtrC]; exact hSrcRead, fun r hr => ?_⟩
          have sf := spillFacts r hr
          dsimp only; rw [hPtrC]
          apply p.window.injective.apart hSrcRead.1 (by omega)
          rcases hSrcSafe with hLo | hAbove
          · exact .inl (by change (word c.args 6).toNat + (word c.args 2).toNat ≤ r.1.toNat; omega)
          · exact .inr (by change r.1.toNat + r.2 ≤ (word c.args 6).toNat; omega)
    refine ⟨hSp, p.sys.allocated.mapped, ?_, fun v hv => (hBufUser v hv).1,
      fun v hv => (hBufUser v hv).2.1, fun v hv => (hBufUser v hv).2.2, Nat.le_trans hSmall (by decide)⟩
    unfold WriteRequest.iovAddr WriteRequest.entries
    have hTop := p.top
    split
    · have a72 : (c.rsp - 72).toNat = c.rsp.toNat - 72 := w.at_ (k := 72) (by decide)
      simp only [List.length_cons, List.length_nil]; omega
    · have a88 : (c.rsp - 88).toNat = c.rsp.toNat - 88 := w.at_ (k := 88) (by decide)
      simp only [List.length_cons, List.length_nil]; omega
  -- 3. `PipeWrite.Environment`
  have hCharge : (Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink).length +
      WriteRequest.byteCount c ≤ Spec.Llama2c.outMax := by
    rw [hByteCnt]
    have hSpDef : Loop.pipeSpent l c.mem =
        (Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink).length +
        Musl.Stdio.pending c.mem stdout + Musl.Stdio.pending c.mem stderr := rfl
    omega
  exact ⟨hInput, hSrc, p.writerScratch hFs hd1 hd2 hRsp, p.pipeWriteEnv stdio cur hSmall hCharge, hRet, cur⟩

/-- Build `FirstProbe.Room` for a first-use `__stdout_write` call below `Alloc.sp`
    whose source is either static/rodata (`≤ 0x416fa0`) or on the stack at/above `c.rsp`. -/
theorem ChatPersistent.firstProbeRoom {l entry H c sp}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := c.mem })
    (cur : c.mem.current = some l.tid)
    (hSp : c.mem.currentSpace? = some sp)
    (hFile : word c.args 7 = stdout) (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 176 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hRet : c.Returnable)
    (hSrcRead : Readable c.mem (word c.args 6) (word c.args 2).toNat)
    (hSrcUser : (word c.args 6).toNat + (word c.args 2).toNat ≤ AddressSpace.userAddressLimit)
    (hSrcSafe : (word c.args 6).toNat + (word c.args 2).toNat ≤ 0x416fa0 ∨
      c.rsp.toNat ≤ (word c.args 6).toNat)
    (hCount : (word c.args 2).toNat ≤ 3072)
    (hBudget : Loop.pipeSpent l c.mem + (word c.args 2).toNat ≤ Spec.Llama2c.outMax) :
    FirstProbe.Room ⟨c, l, sp, c.mem⟩ := by
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega)
  have spillEq : c.rsp - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 32) := by
    change c.rsp - BitVec.ofNat 64 32 = _; rw [hRsp, sub_sub_ofNat_eq']
  obtain ⟨_, htim⟩ := p.timers
  have hSpillW : Writable Img.code c.mem (c.rsp - 32) 8 := by
    rw [spillEq]; exact p.window.writeAt (by omega) (by omega)
  have hApart : ∀ r ∈ StdoutWrite.writes c, Apart c.mem c.rsp 8 r.1 r.2 :=
    stdoutWrites_apart_range p hFile hd1 (by omega) hRsp (by omega) (.inr (Nat.le_refl _))
  refine ⟨hFile.symm ▸ stdio.staticOut, hFile.symm ▸ p.stdoutAccess stdio.staticOut,
    p.firstProbeKernel stdio cur, ⟨.refl _, htim.quiet⟩, hRet, hSpillW, hApart, ?_⟩
  intro before m io inner child
  have pref := io.prefix child
  have instFr := StdoutWrite.installedFrame c
  have spInst : (StdoutWrite.installed c).currentSpace? = c.mem.currentSpace? := by
    obtain ⟨_, eq⟩ := instFr.eq; rw [eq]; rfl
  obtain ⟨prior, hExp1, hPh1⟩ := io.entered
  have curPrior := hPh1.current.symm.trans io.current
  have phases := hPh1.trans io.resumed
  have phMem := phases.memory curPrior
  have chFr := StdoutWrite.childFrame c LinuxUser.Syscalls.Errno.ENOTTY.result m
  have spChild : (StdoutWrite.childStore c LinuxUser.Syscalls.Errno.ENOTTY.result m).currentSpace? = m.currentSpace? := by
    obtain ⟨_, eq⟩ := chFr.eq; rw [eq]; rfl
  have spInner : inner.mem.currentSpace? = some sp := by
    rw [child.memory]; exact (spChild.trans (phMem.1.trans (hExp1.memory.1.trans spInst))).trans hSp
  have curInner : inner.mem.current = some l.tid := by
    rw [child.memory]; obtain ⟨_, eq⟩ := chFr.eq; rw [eq]
    exact io.resumed.current.trans io.current
  have spF := p.belowChatSp_facts (w := (c.rsp - 32, 8)) (k := d + 32)
    (by omega) (by omega) (by dsimp only; omega) spillEq
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [mainBase_usrSent_eq' entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have pInner : ChatPersistent l entry inner.mem := by
    have pInst : ChatPersistent l entry (StdoutWrite.installed c) := by
      apply p.afterLocalWrites instFr
      · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]; exact .inr (.inr (.inl (by unfold Within; decide)))
      · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]; unfold NumDisjoint; decide
      · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [hFile]
        have : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
        exact .inr (by dsimp only; omega)
    have pM := ((pInst.afterTimers hExp1).afterPhaseChanged hPh1 curPrior).afterPhaseChanged io.resumed io.current
    rw [child.memory]
    apply pM.afterLocalWrites chFr
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; exact .inr (.inr (.inl (by unfold Within; decide)))
      · exact spF.1
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; unfold NumDisjoint; decide
      · exact spF.2.1
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · rw [hFile]; have : (stdout + 144).toNat + 4 ≤ 0x419000 := by decide
        exact .inr (by dsimp only; omega)
      · exact spF.2.2.1
  have prefLoad {x : Ptr} {bits : Nat} (hLowX : x.toNat + bits / 8 ≤ Memory.userLimit)
      (hCase : (x.toNat + bits / 8 ≤ 0x419000 ∧ NumDisjoint (x, bits / 8) (stdout + 72, 8) ∧
                NumDisjoint (x, bits / 8) (stdout + 144, 4)) ∨ c.rsp.toNat ≤ x.toNat) :
      memLoad inner.mem x bits = memLoad c.mem x bits :=
    pref.load x bits hLowX (stdoutWrites_apart_range p hFile hd1 (by omega) hRsp hLowX hCase)
  have o40 : field inner.mem stdout 40 64 = field c.mem stdout 40 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have o56 : field inner.mem stdout 56 64 = field c.mem stdout 56 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have e40 : field inner.mem stderr 40 64 = field c.mem stderr 40 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have e56 : field inner.mem stderr 56 64 = field c.mem stderr 56 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have spentInner : Loop.pipeSpent l inner.mem = Loop.pipeSpent l c.mem := by
    change (Spec.Llama2c.pipeBytes { l.initial with external := inner.mem } l.ports.sink).length +
      Musl.Stdio.pending inner.mem stdout + Musl.Stdio.pending inner.mem stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink).length +
      Musl.Stdio.pending c.mem stdout + Musl.Stdio.pending c.mem stderr
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := inner.mem } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pref.pipes]
    unfold Musl.Stdio.pending; rw [pbEq, o40, o56, e40, e56]
  have wfAll := stdoutWrites_facts p hFile hd1 (by omega) hRsp
  have prefBytes : ∀ x : Ptr, x.toNat < Memory.userLimit →
      (∀ w ∈ StdoutWrite.writes c, Apart c.mem x 1 w.1 w.2) →
      memByte inner.mem x = memByte c.mem x := fun x hx hap =>
    memByte_eq_of_memLoad8 (pref.load x 8 (by change x.toNat + 1 ≤ _; omega) hap)
  have outRepInner : FileRep inner.mem stdout .stdout := by
    have rep := stdio.staticOut
    have rdIn {x n} (h : Readable c.mem x n) : Readable inner.mem x n :=
      ⟨h.1, Accessible.of_space' pref.space h.2⟩
    have wrIn {x n} (h : Writable Img.code c.mem x n) : Writable Img.code inner.mem x n :=
      ⟨h.1, Accessible.of_space' pref.space h.2.1, fun y hy => Apart.of_space' pref.space (h.2.2 y hy)⟩
    have keepField (off bits : Nat) (hLowF : (stdout + BitVec.ofNat 64 off).toNat + bits / 8 ≤ 0x419000)
        (h72 : NumDisjoint (stdout + BitVec.ofNat 64 off, bits / 8) (stdout + 72, 8))
        (h144 : NumDisjoint (stdout + BitVec.ofNat 64 off, bits / 8) (stdout + 144, 4)) :
        field inner.mem stdout off bits = field c.mem stdout off bits :=
      prefLoad (Nat.le_trans hLowF (by decide)) (.inl ⟨hLowF, h72, h144⟩)
    have eq72 : field inner.mem stdout 72 64 = 0x40efff := by
      have acc := p.stdoutAccess rep
      have wr72 : Writable Img.code c.mem (stdout + 72) 8 := acc.writeAt 72 8 (by decide) (by decide)
      have vInst : memLoad (StdoutWrite.installed c) (stdout + 72) 64 = 0x40efff := by
        unfold StdoutWrite.installed; rw [hFile]
        exact memLoad_memStore_kernel Img.code c.mem (stdout + 72) (by decide) (by decide) _ wr72
      have vPrior := (memLoad_afterTimers hExp1 _ _).trans vInst
      have vM := (Musl.memLoad_of_memory phMem.1 phMem.2 _ _).trans vPrior
      rw [child.memory]
      have vCh : memLoad (StdoutWrite.childStore c LinuxUser.Syscalls.Errno.ENOTTY.result m) (stdout + 72) 64 =
          memLoad m (stdout + 72) 64 := by
        apply chFr.load (by decide)
        intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have viewM : Memory.space m = Memory.space c.mem :=
          (congrArg (·.getD {}) (phMem.1.trans hExp1.memory.1)).trans instFr.space
        apply Apart.of_space' viewM
        rcases hw with rfl | rfl
        · rw [hFile]; exact acc.apartAt 72 8 144 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
        · have : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
          have hSp1 := spF.2.2.2.1; dsimp only at hSp1
          exact p.window.injective.apart (by decide) spF.2.2.2.2 (.inl (by dsimp only; omega))
      exact vCh.trans vM
    exact {
      nonnull := rep.nonnull
      readable := rdIn rep.readable
      writable := wrIn rep.writable
      descriptor := (keepField 120 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.descriptor
      getlnUnused := (keepField 168 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.getlnUnused
      lock := (keepField 140 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.lock
      stderrLbf := fun h => by cases h
      flags := by rw [keepField 0 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.flags
      callbacks := ⟨(keepField 24 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.1,
        (keepField 80 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.2.1,
        (keepField 64 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.2.2.1,
        .inr eq72⟩
      buf := (keepField 88 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.buf
      size := (keepField 96 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.size
      bufLow := rep.bufLow
      bufRead := rdIn rep.bufRead
      bufWrite := wrIn rep.bufWrite
      readBounds := by rw [keepField 8 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide),
             keepField 16 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.readBounds
      writeBounds := by rw [o56, o40, keepField 32 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.writeBounds
      noPendingWrite := fun h => (h rfl).elim
      noPendingRead := fun _ => by rw [keepField 8 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide),
                      keepField 16 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.noPendingRead (.inl rfl)
    }
  have stdinInner : StdinWindow l { l.initial with external := inner.mem } := by
    obtain ⟨n, hIn0⟩ := stdio.input
    exact ⟨n, pipeInputWindow_of_stdout_writes p stdio.staticIn hIn0 (spInner.trans hSp.symm)
      (by simp only [KernelData.pipe?, pref.pipes]) (fun w hw => (wfAll w hw).1) prefBytes⟩
  have pfInner : PipeFrame l { l.initial with external := inner.mem } := by
    rw [child.memory]
    exact pipeFrame_of_kept (pipeFrame_afterPhase phases (pipeFrame_afterTimers hExp1
      (pipeFrame_of_kept stdio.pipes instFr))) chFr
  have stdioInner : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } :=
    stdioInv_of_stdout_update stdio p (spInner.trans hSp.symm) pfInner outRepInner stdinInner
      (by rw [spentInner]; exact stdio.budget) (fun w hw => (wfAll w hw).1) prefBytes
  have innerFs : word inner.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst child.abi.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have innerRet : inner.ret = 0x40f15a := by
    unfold Call.ret
    rw [child.stack, child.memory]
    have viewM : Memory.space m = Memory.space c.mem :=
      (congrArg (·.getD {}) (phMem.1.trans hExp1.memory.1)).trans instFr.space
    have hSpillM : Writable Img.code m (c.rsp - 32) 8 :=
      ⟨hSpillW.1, Accessible.of_space' viewM hSpillW.2.1, fun x hx => Apart.of_space' viewM (hSpillW.2.2 x hx)⟩
    have flagFr : KeptBytes m (StdoutWrite.lineMode c LinuxUser.Syscalls.Errno.ENOTTY.result m) [(word c.args 7 + 144, 4)] := by
      unfold StdoutWrite.lineMode; split
      · exact KeptBytes.refl _ _
      · exact KeptBytes.store ..
    exact memLoad_memStore_kernel Img.code _ (c.rsp - 32) (by decide) (by decide) (0x40f15a : Ptr) (flagFr.writable hSpillM)
  have spInNat : inner.rsp.toNat = (mainBase entry + 968).toNat - (d + 32) := by
    rw [child.stack, spillEq]; exact p.window.at_ (by omega)
  have hEntry := pInner.writerEntry stdioInner curInner spInner (child.file.trans hFile) innerFs
    (d := d + 32) (by omega) (by omega) (child.stack.trans spillEq)
    (by rw [innerRet]; decide)
    (by rw [child.source, child.count]; exact ⟨hSrcRead.1, Accessible.of_space' pref.space hSrcRead.2⟩)
    (by rw [child.source, child.count]; exact hSrcUser)
    (by rw [child.source, child.count]; dsimp only; rcases hSrcSafe with hLo | hAb; exact .inl hLo; exact .inr (by omega))
    (by rw [child.count]; exact hCount)
    (by rw [spentInner, child.count]; exact hBudget)
  refine ⟨hEntry, ?_⟩
  intro r hr
  have pfIn := preciseWrites_stdout_facts pInner (child.file.trans hFile) innerFs
    (d := d + 32) (by omega) (by omega) (child.stack.trans spillEq)
  have rBound : r.1.toNat + r.2 ≤ c.rsp.toNat := by
    -- `WriteRequest.footprint inner = ranges inner (spills inner) ++ errnoRanges inner ++ [(file inner, 232)]`
    rcases List.mem_append.mp hr with h1 | hFileR
    · have h2 := (pfIn r (List.mem_append_left _ h1)).2; omega
    · obtain rfl := List.mem_singleton.mp hFileR
      dsimp only
      rw [WriteRequest.file, child.file.trans hFile]
      have : stdout.toNat + 232 ≤ 0x419000 := by decide
      omega
  dsimp only
  exact pInner.window.injective.apart (by omega) (by omega) (.inr (by change r.1.toNat + r.2 ≤ c.rsp.toNat; exact rBound))

/-! ### `Musl.Fmt.Print.WriterUse` for `Fwritex.stdoutWriterSpec` -/

/-- A newline-free byte sequence has `Fwritex.throughLF = 0`. -/
theorem throughLF_eq_zero_of_noLF {c : Call} {m : KernelData} {n : Nat}
    (hNoLF : ∀ i < n, memLoad m (Fwritex.src c + BitVec.ofNat 64 i) 8 ≠ 10) :
    Fwritex.throughLF c m n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold Fwritex.throughLF
    rw [ite_eq_right (hNoLF k (Nat.lt_succ_self k))]
    exact ih (fun i hi => hNoLF i (Nat.lt_succ_of_lt hi))

/-- Unified `WriterChoice` for `Fwritex.stdoutWriterSpec` on `stdout`:
    dispatches fitting writes to `.inl d` and overflowing writes to `.inr`
    (selecting `__stdout_write` vs `__stdio_write` from `FILE.write`). -/
noncomputable def stdoutWriterChoice (l : Launch) (sp : AddressSpace) (limit : Nat) :
    WriterChoice (formatterSink l) Fwritex.stdoutWriterSpec where
  limit := limit
  context
    | .direct => fun d =>
        let avail := (field (Fwritex.setup d) (Fwritex.fp d) 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat
        if (Fwritex.count d).toNat ≤ avail then .inl d
        else .inr ⟨decide (field (Fwritex.setup d) stdout 72 64 = 0x40f10a),
          d, l, sp, Fwritex.setup d⟩
    | .padZero => fun c => ⟨c, fun d => .inl d, limit⟩

private theorem current_afterTimers {m k : KernelData} (elapsed : TimersExpired m k) :
    k.current = m.current := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem fs_afterTimers {m k : KernelData} (elapsed : TimersExpired m k) :
    k.fileSystem = m.fileSystem := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem fs_afterPhase {m k tid} (ph : PhaseChanged m k tid) :
    k.fileSystem = m.fileSystem := by
  obtain ⟨_, _, _, _, _, rfl⟩ := ph; rfl

private theorem pipeWrite_cur_sp {c : Call} {l : Launch} {sp : AddressSpace} {o : Musl.Fmt.Print.Output} {rs}
    (hPost : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs) :
    o.store.current = some l.tid ∧ o.store.currentSpace? = c.mem.currentSpace? ∧
    o.store.fileSystem = c.mem.fileSystem := by
  obtain ⟨_, _, _, _, resumed, _, mid, _, wPost, _, _, elapsed, _⟩ := hPost
  obtain ⟨prior, hExpPre, hPhPre⟩ := wPost.entered
  have curPrior := hPhPre.current.symm.trans wPost.current
  have curKernel := wPost.effect.memory.1.trans wPost.current
  obtain ⟨_, eqP⟩ := (WriteRequest.frame c).eq
  obtain ⟨_, eqR⟩ := wPost.returned.frame.eq
  have curMid : mid.store.current = some l.tid := by
    rw [eqR]; exact wPost.phase.current.trans curKernel
  have spMid : mid.store.currentSpace? = c.mem.currentSpace? := by
    have hs : resumed.currentSpace? = (WriteRequest.prepared c).currentSpace? :=
      (wPost.phase.memory curKernel).1.trans
        (wPost.effect.memory.2.2.2.2.2.2.trans ((hPhPre.memory curPrior).1.trans hExpPre.memory.1))
    have spPrep : (WriteRequest.prepared c).currentSpace? = c.mem.currentSpace? := by rw [eqP]; rfl
    have spM : mid.store.currentSpace? = resumed.currentSpace? := by rw [eqR]; rfl
    exact spM.trans (hs.trans spPrep)
  have fsMid : mid.store.fileSystem = c.mem.fileSystem := by
    have fsEff : wPost.effect.memory.1 = wPost.effect.memory.1 := rfl
    have hEff : ∀ {k id bs rw n}, PipeWrite.Effect k id bs rw n → n.fileSystem = k.fileSystem := by
      intro k id bs rw n e; cases e <;> rfl
    have h1 : mid.store.fileSystem = resumed.fileSystem := by rw [eqR]
    have h2 : resumed.fileSystem = (WriteRequest.prepared c).fileSystem :=
      (fs_afterPhase wPost.phase).trans ((hEff wPost.effect).trans ((fs_afterPhase hPhPre).trans (fs_afterTimers hExpPre)))
    have h3 : (WriteRequest.prepared c).fileSystem = c.mem.fileSystem := by rw [eqP]
    exact h1.trans (h2.trans h3)
  exact ⟨(current_afterTimers elapsed).trans curMid, elapsed.memory.1.trans spMid, (fs_afterTimers elapsed).trans fsMid⟩

private theorem firstProbe_cur_sp {a : FirstProbe.Context} {o : Musl.Fmt.Print.Output} {rs}
    (hPost : FirstProbe.spec.post a o rs) :
    o.store.current = some a.launch.tid ∧ o.store.currentSpace? = a.caller.mem.currentSpace? ∧
    o.store.fileSystem = a.caller.mem.fileSystem := by
  obtain ⟨_, _, _, m, inner, mid, _, _, _, _, io, child, wPost, _, lastExp, _, _⟩ := hPost
  obtain ⟨curMid, spMid, fsMid⟩ := pipeWrite_cur_sp wPost
  have instFr := StdoutWrite.installedFrame a.caller
  have chFr := StdoutWrite.childFrame a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m
  obtain ⟨prior, hExp1, hPh1⟩ := io.entered
  have phMem := (hPh1.trans io.resumed).memory (hPh1.current.symm.trans io.current)
  have spInst : (StdoutWrite.installed a.caller).currentSpace? = a.caller.mem.currentSpace? := by
    obtain ⟨_, eq⟩ := instFr.eq; rw [eq]; rfl
  have spChild : (StdoutWrite.childStore a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m).currentSpace? = m.currentSpace? := by
    obtain ⟨_, eq⟩ := chFr.eq; rw [eq]; rfl
  have spInner : inner.mem.currentSpace? = a.caller.mem.currentSpace? := by
    rw [child.memory]; exact spChild.trans (phMem.1.trans (hExp1.memory.1.trans spInst))
  have fsInner : inner.mem.fileSystem = a.caller.mem.fileSystem := by
    have fsI : (StdoutWrite.installed a.caller).fileSystem = a.caller.mem.fileSystem := by obtain ⟨_, eq⟩ := instFr.eq; rw [eq]
    have fsC : (StdoutWrite.childStore a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m).fileSystem = m.fileSystem := by obtain ⟨_, eq⟩ := chFr.eq; rw [eq]
    rw [child.memory]; exact fsC.trans ((fs_afterPhase io.resumed).trans ((fs_afterPhase hPh1).trans ((fs_afterTimers hExp1).trans fsI)))
  exact ⟨(current_afterTimers lastExp).trans curMid, lastExp.memory.1.trans (spMid.trans spInner), (fs_afterTimers lastExp).trans (fsMid.trans fsInner)⟩

/-- Canonical invariant preserved across any `Fwritex.stdoutWriterSpec` call. -/
def StdoutWriterPost (l : Launch) (entry : KernelState) (H : HeapState)
    (d : Call) (remaining : List UInt8) (o : Musl.Fmt.Print.Output) : Prop :=
  ChatPersistent l entry o.store ∧
  PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } ∧
  PipeInputWindow l { l.initial with external := o.store } remaining ∧
  Loop.pipeSpent l o.store ≤ Loop.pipeSpent l d.mem + (Fwritex.count d).toNat ∧
  (∀ x : Ptr, d.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
    memByte o.store x = memByte d.mem x) ∧
  o.store.current = d.mem.current ∧
  o.store.currentSpace? = d.mem.currentSpace? ∧
  (Fwritex.count d = 0 → memLoad o.store stdout 32 = memLoad d.mem stdout 32) ∧
  StdoutBytesKept entry d.rsp d.mem o.store ∧
  o.store.fileSystem = d.mem.fileSystem

set_option maxHeartbeats 600000 in
/-- Build `Musl.Fmt.Print.WriterUse` for any newline-free `stdout` `__fwritex` call
    (`bs.length ≤ limit`, `limit ≤ 3072`) below `Alloc.sp`. -/
theorem stdoutFwritexUse {l entry H sp limit before d bs remaining}
    {after_ : Musl.Fmt.Print.Output → Prop}
    (p : ChatPersistent l entry d.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := d.mem })
    (input : PipeInputWindow l { l.initial with external := d.mem } remaining)
    (cur : d.mem.current = some l.tid)
    (hSp : d.mem.currentSpace? = some sp)
    (hFile : Fwritex.fp d = stdout)
    (hCount : Fwritex.count d = BitVec.ofNat 64 bs.length)
    (hChunk : Musl.Fmt.Print.chunk d.mem (Fwritex.src d) bs.length = bs)
    (hLen : bs.length ≤ limit) (hLim : limit ≤ 3072)
    (hNoLF : (10 : UInt8) ∉ bs)
    (hFs : word d.args 53 = 0x418078)
    (hDf : d.args[22].get 1 = 0)
    (hRet : d.Returnable)
    {off : Nat} (hoff1 : 3352 ≤ off) (hoff2 : off + 176 ≤ 32712)
    (hRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 off)
    (hSrcRead : Readable d.mem (Fwritex.src d) bs.length)
    (hSrcUser : (Fwritex.src d).toNat + bs.length ≤ AddressSpace.userAddressLimit)
    (hSrcSafe : (Fwritex.src d).toNat + bs.length ≤ 0x416fa0 ∨ d.rsp.toNat ≤ (Fwritex.src d).toNat)
    (hBudget : Loop.pipeSpent l d.mem + bs.length ≤ Spec.Llama2c.outMax)
    (hQuiet : SuccessfulBytes (formatterSink l) stdout [] before d.mem)
    (hCont : ∀ o, StdoutWriterPost l entry H d remaining o → after_ o) :
    WriterUse (stdoutWriterChoice l sp limit) .direct before d stdout bs after_ := by
  have hCntNat : (Fwritex.count d).toNat = bs.length := by
    rw [hCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have rspNat : d.rsp.toNat = (mainBase entry + 968).toNat - off := by
    rw [hRsp]; exact p.window.at_ (by omega)
  have wWin : Llama2c.Calls.Window d.mem d.rsp 176 8 :=
    hRsp ▸ subWindow p.window (k := off) (b := 176) (a := 8) (by omega) (by omega)
  have rep : FileRep d.mem stdout .stdout := stdio.staticOut
  have acc := p.stdoutAccess rep
  -- Shared `Fwritex.Entry d`
  have hEntry : Fwritex.Entry d := by
    refine ⟨hFile.symm ▸ acc, ⟨fun i => ?_, fun i hi0 => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
    · have hi := i.isLt; exact wWin.readAt (k := 8 * i.val) (by omega) (by omega)
    · have hi := i.isLt
      have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      exact wWin.writeAt (k := 8 * i.val) (by omega) (by omega)
    · have hi := i.isLt; have hj := j.isLt
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      exact wWin.apartAt (k := 8 * i.val) (k' := 8 * j.val) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have hi := i.isLt
      have sNat : (StackWords.slot d i).toNat = d.rsp.toNat - 8 * i.val := wWin.at_ (by omega)
      have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      rw [hFile]
      exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  have hAllowed : Towrite.denied (memLoad d.mem (Fwritex.fp d) 32) = false := by
    rw [hFile]; exact Fwritex.outputAllowed rep (.inl rfl)
  obtain ⟨setupRep, setupPend, setupFlag, setupZero⟩ := setup_stdout_state rep hFile hEntry
  -- Case split matching `stdoutWriterChoice`
  let avail := (field (Fwritex.setup d) (Fwritex.fp d) 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat
  by_cases hFits : (Fwritex.count d).toNat ≤ avail
  · -- Branch 1: fitting buffered write (`.inl d`)
    have hCtx : (stdoutWriterChoice l sp limit).context .direct d = .inl d := by
      dsimp only [stdoutWriterChoice]; exact ite_eq_left hFits
    have hRoom : Fwritex.FittingRoom d := by
      have hSetupWritesBound : ∀ w ∈ Fwritex.setupWrites d,
          (0x416fa0 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ d.rsp.toNat) := by
        have hOutLo : 0x416fa0 ≤ stdout.toNat := by decide
        have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        intro w hw
        rcases List.mem_append.mp hw with hSpill | hMode
        · unfold Fwritex.spills StackWords.ranges at hSpill
          simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSpill
          obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSpill
          have hb : 1 ≤ i.val := by rcases hi with h | h | h | h | h <;> cases h <;> decide
          have ilt := i.isLt
          have sNat : (StackWords.slot d i).toNat = d.rsp.toNat - 8 * i.val := wWin.at_ (by omega)
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · split at hMode
          · simp only [Fwritex.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hMode
            rcases hMode with rfl | rfl | rfl | rfl | rfl | rfl
            · have sNat : (Fwritex.childSlot d).toNat = d.rsp.toNat - 48 := wWin.at_ (k := 48) (by decide)
              exact ⟨by dsimp only; omega, by dsimp only; omega⟩
            all_goals rw [hFile]; exact ⟨by decide, Nat.le_trans (m := 0x419000) (by decide) (by omega)⟩
          · cases hMode
      have hAway : ∀ w ∈ Fwritex.setupWrites d, Apart d.mem w.1 w.2 (Fwritex.src d) (Fwritex.count d).toNat := by
        intro w hw
        have wb := hSetupWritesBound w hw
        apply p.window.injective.apart (by omega) (hCntNat ▸ hSrcRead.1)
        rcases hSrcSafe with hLo | hAb
        · exact .inr (by dsimp only; rw [hCntNat]; omega)
        · exact .inl (by dsimp only; omega)
      have hNoLF' : ∀ i < (Fwritex.count d).toNat, memLoad d.mem (Fwritex.src d + BitVec.ofNat 64 i) 8 ≠ 10 := by
        intro i hi
        have hiB : i < bs.length := hCntNat ▸ hi
        intro heq
        have hMem : bs[i] = (10 : UInt8) := by
          have hGet := congrArg (fun l : List UInt8 => l[i]?) hChunk
          rw [List.getElem?_eq_getElem hiB] at hGet
          simp only [Musl.Fmt.Print.chunk, WriteRequest.chunk, List.getElem?_ofFn, hiB, ↓reduceDIte,
            BitVec.ofNat_toNat, BitVec.setWidth_eq, Option.some.injEq] at hGet
          rw [← hGet]
          apply UInt8.toBitVec_inj.mp; exact heq
        exact hNoLF (hMem ▸ List.getElem_mem hiB)
      have hNoFlush : ¬ ((Fwritex.lineMode d (Fwritex.setup d)).msb = false ∧ Fwritex.lineCount d ≠ 0) :=
        fun h => h.2 (throughLF_eq_zero_of_noLF hNoLF')
      -- Bounds on `(Fwritex.currentPos d, (Fwritex.count d).toNat)`
      have hCurRange : (0x417c08 ≤ (Fwritex.currentPos d).toNat ∧
          (Fwritex.currentPos d).toNat + (Fwritex.count d).toNat ≤ 0x418008) ∨
          (Fwritex.currentPos d = 0 ∧ (Fwritex.count d).toNat = 0) := by
        rcases setupRep.writeBounds with ⟨hb, hp, he⟩ | ⟨wb1, wb2, wb3, wb4⟩
        · have f1 := hFits
          change _ ≤ (field (Fwritex.setup d) (Fwritex.fp d) 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat at f1
          unfold Fwritex.writePos at f1; rw [hFile, he, hp] at f1; simp at f1
          exact .inr ⟨by unfold Fwritex.currentPos Fwritex.writePos; rw [hFile, hp], f1⟩
        · have f1 := hFits
          change _ ≤ (field (Fwritex.setup d) (Fwritex.fp d) 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat at f1
          unfold Fwritex.writePos at f1; rw [hFile] at f1
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr wb3)] at f1
          have hBufEq : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
          have hCap : FileKind.stdout.capacity = 1024 := rfl
          rw [hBufEq] at wb1; rw [hBufEq, hCap] at wb4
          left
          unfold Fwritex.currentPos Fwritex.writePos; rw [hFile]; omega
      have hDestW : Writable Img.code d.mem (Fwritex.currentPos d) (Fwritex.count d).toNat := by
        rcases hCurRange with ⟨c1, c2⟩ | ⟨c0, cz⟩
        · have hBufEq : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
          have hCap : FileKind.stdout.capacity = 1024 := rfl
          exact rep.bufWrite.sub (by rw [hBufEq]; omega) (by rw [hBufEq, hCap]; omega)
        · rw [c0, cz]
          exact ⟨by decide, fun _ h => by omega, fun _ _ _ h => by omega⟩
      have hSep : NumDisjoint (Fwritex.src d, (Fwritex.count d).toNat) (Fwritex.currentPos d, (Fwritex.count d).toNat) := by
        rcases hCurRange with ⟨c1, c2⟩ | ⟨c0, cz⟩
        · rcases hSrcSafe with hLo | hAb
          · exact .inl (by dsimp only; rw [hCntNat]; omega)
          · exact .inr (by dsimp only; omega)
        · rw [c0, cz]; exact .inr (by dsimp only; have : (0 : BitVec 64).toNat = 0 := rfl; omega)
      have hChNat : (Fwritex.childSlot d).toNat = d.rsp.toNat - 48 := wWin.at_ (k := 48) (by decide)
      have hLinkDest : NumDisjoint (Fwritex.childSlot d, 8) (Fwritex.currentPos d, (Fwritex.count d).toNat) := by
        rcases hCurRange with ⟨c1, c2⟩ | ⟨c0, cz⟩
        · exact .inr (by dsimp only; omega)
        · rw [c0, cz]; exact .inr (by dsimp only; have : (0 : BitVec 64).toNat = 0 := rfl; omega)
      have hLinkSrc : Apart d.mem (Fwritex.childSlot d) 8 (Fwritex.src d) (Fwritex.count d).toNat := by
        apply p.window.injective.apart (by omega) (hCntNat ▸ hSrcRead.1)
        rcases hSrcSafe with hLo | hAb
        · exact .inr (by dsimp only; rw [hCntNat]; omega)
        · exact .inl (by dsimp only; omega)
      have hBufLimM : (0x418008 : Nat) ≤ Memory.userLimit := by decide
      have hBufAp : Apart d.mem (Fwritex.currentPos d) (Fwritex.count d).toNat (Fwritex.fp d) Musl.Stdio.fileBytes := by
        rcases hCurRange with ⟨c1, c2⟩ | ⟨c0, cz⟩
        · rw [hFile]; have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x417c08 := by decide
          exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
        · rw [cz]; intro _ h; omega
      have hStAp : ∀ i : Fwritex.Slot, Apart d.mem (StackWords.slot d i) 8 (Fwritex.currentPos d) (Fwritex.count d).toNat := by
        intro i; have hi := i.isLt
        have sNat : (StackWords.slot d i).toNat = d.rsp.toNat - 8 * i.val := wWin.at_ (by omega)
        rcases hCurRange with ⟨c1, c2⟩ | ⟨c0, cz⟩
        · exact p.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
        · rw [cz]; intro _ _ _ h; omega
      exact ⟨⟨hEntry, hAllowed, hFits, hCntNat ▸ hSrcRead, hAway⟩, hNoFlush, hRet, hDf,
        ⟨p.window.injective, wWin.readAt (k := 48) (by decide) (by decide),
         wWin.writeAt (k := 48) (by decide) (by decide), hCntNat ▸ hSrcRead, hDestW, hSep, hLinkDest, hLinkSrc⟩,
        hBufAp, hStAp⟩
    refine ⟨hQuiet, by rw [hCtx]; exact ⟨⟨rfl, rfl⟩, hRoom⟩, by rw [hCtx]; change (Fwritex.count d).toNat ≤ limit; omega, ?_⟩
    intro o rs hPost
    rw [hCtx] at hPost
    obtain ⟨_, df, native, fitPost, eqO, elapsed⟩ := hPost
    obtain ⟨pN, stdioN, inputN, spentN, flagN, contentsN, aboveN, sbkN⟩ :=
      stdoutFitting_state p stdio input hFile hoff1 (by omega) hRsp hRoom fitPost (by rw [hCntNat]; exact hBudget)
    have hAbi : d.Returns o := by
      have a := fitPost.abi
      rw [eqO]; exact ⟨a.1, a.2.1, a.2.2⟩
    have hSucc : SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
      intro hClearO
      have hClearN : clearFile stdout native.store := by
        unfold clearFile at hClearO ⊢; rwa [memLoad_afterTimers elapsed stdout 32] at hClearO
      refine ⟨by unfold clearFile at hClearN ⊢; rwa [flagN] at hClearN, ?_⟩
      change pipeContents l stdout o.store = pipeContents l stdout d.mem ++ bs
      rw [Output.contentsAfterTimers l stdout elapsed, contentsN, hCntNat]
      have hWChunk : WriteRequest.chunk d.mem ⟨(Fwritex.src d).toNat, bs.length⟩ = bs := hChunk
      rw [hWChunk]
    have hCurO : o.store.current = d.mem.current := by
      obtain ⟨_, eqF⟩ := fitPost.frame.eq
      exact (current_afterTimers elapsed).trans (by rw [eqF])
    have hSpO : o.store.currentSpace? = d.mem.currentSpace? := by
      obtain ⟨_, eqF⟩ := fitPost.frame.eq
      exact elapsed.memory.1.trans (by rw [eqF]; rfl)
    have hFsO : o.store.fileSystem = d.mem.fileSystem := by
      obtain ⟨_, eqF⟩ := fitPost.frame.eq
      exact (fs_afterTimers elapsed).trans (by rw [eqF])
    have hSbkO : StdoutBytesKept entry d.rsp d.mem o.store :=
      sbkN.trans (fun x _ _ _ _ _ => memByte_afterTimers elapsed x)
    have hPostO : StdoutWriterPost l entry H d remaining o :=
      ⟨pN.afterTimers elapsed, Loop.stdioAfterTimers stdioN elapsed,
       Guide.windowAfterTimers elapsed inputN,
       by rw [Guide.spentAfterTimers l elapsed, spentN]; exact Nat.le_refl _,
       fun x hge hlt => (memByte_afterTimers elapsed x).trans (aboveN x hge hlt),
       hCurO, hSpO, fun _ => (memLoad_afterTimers elapsed stdout 32).trans flagN, hSbkO, hFsO⟩
    exact ⟨hAbi, df, hSucc, hCont o hPostO⟩
  · -- Branch 2: direct overflow (`__stdout_write` or `__stdio_write`, `.inr dc`)
    have hOv : avail < (Fwritex.count d).toNat := Nat.lt_of_not_ge hFits
    generalize hFirst : decide (field (Fwritex.setup d) stdout 72 64 = 0x40f10a) = first
    let dc : Fwritex.DirectContext := ⟨first, d, l, sp, Fwritex.setup d⟩
    have hCtx : (stdoutWriterChoice l sp limit).context .direct d = .inr dc := by
      dsimp only [stdoutWriterChoice]
      exact (ite_eq_right hFits).trans (congrArg Sum.inr (by dsimp only [dc]; rw [hFirst]))
    have hPosCnt : 0 < (Fwritex.count d).toNat := by omega
    have hTarget : field (Fwritex.setup d) (Fwritex.fp d) 72 64 = Img.link (Fwritex.writer first) := by
      rw [hFile]
      rcases setupRep.callbacks.2.2.2 with h1 | h2
      · rw [h1] at hFirst
        have hf : first = true := hFirst.symm.trans (by decide)
        rw [hf, h1]; unfold Fwritex.writer; decide +kernel
      · rw [h2] at hFirst
        have hf : first = false := hFirst.symm.trans (by decide)
        rw [hf, h2]; unfold Fwritex.writer; decide +kernel
    -- Setup state transport: `ChatPersistent`, `PipeStdioInv`, `PipeInputWindow`, `pipeSpent`, `pipeContents`, `aboveKept`
    have setupFr := Fwritex.setupFrame d
    have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [mainBase_usrSent_eq' entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
    have hSetupWFacts : ∀ w ∈ Fwritex.setupWrites d,
        StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
          NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧ NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
          w.1.toNat + w.2 ≤ d.rsp.toNat ∧ (0x416fa0 ≤ w.1.toNat) := by
      have hOutLo : 0x416fa0 ≤ stdout.toNat := by decide
      have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      have outSub {w : Range} (hw : Within w (stdout, Musl.Stdio.fileBytes)) :
          StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
            NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧ NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
            w.1.toNat + w.2 ≤ d.rsp.toNat ∧ 0x416fa0 ≤ w.1.toNat :=
        ⟨.inr (.inl hw), .inr (.inr (.inl hw)),
          NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hw (by unfold NumDisjoint; decide),
          .inr (by dsimp only; have h2 := hw.2; dsimp only at h2; omega),
          by have h2 := hw.2; dsimp only at h2; omega,
          by have h1 := hw.1; dsimp only at h1; omega⟩
      have slotF (i : Fwritex.Slot) (hi : 1 ≤ i.val) :
          StdoutWriteRange (StackWords.slot d i, 8) ∧ ChatLocalWrite entry (StackWords.slot d i, 8) ∧
            NumDisjoint (stdin, Musl.Stdio.fileBytes) (StackWords.slot d i, 8) ∧
            NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) (StackWords.slot d i, 8) ∧
            (StackWords.slot d i).toNat + 8 ≤ d.rsp.toNat ∧ 0x416fa0 ≤ (StackWords.slot d i).toNat := by
        have eq : StackWords.slot d i = (mainBase entry + 968) - BitVec.ofNat 64 (off + 8 * i.val) := by
          unfold StackWords.slot; rw [hRsp, sub_sub_ofNat_eq']
        have ilt := i.isLt
        have bf := p.belowChatSp_facts (w := (StackWords.slot d i, 8)) (k := off + 8 * i.val)
          (by omega) (by omega) (by dsimp only; omega) eq
        have sNat : (StackWords.slot d i).toNat = (mainBase entry + 968).toNat - (off + 8 * i.val) := by
          rw [eq]; exact p.window.at_ (by omega)
        exact ⟨.inl bf.2.2.2, bf.1, bf.2.1, bf.2.2.1, by omega, by omega⟩
      intro w hw
      rcases List.mem_append.mp hw with hSpill | hMode
      · unfold Fwritex.spills StackWords.ranges at hSpill
        simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSpill
        obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSpill
        have hb : 1 ≤ i.val := by rcases hi with h | h | h | h | h <;> cases h <;> decide
        exact slotF i hb
      · split at hMode
        · simp only [Fwritex.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hMode
          rcases hMode with rfl | rfl | rfl | rfl | rfl | rfl
          · exact slotF 6 (by decide)
          all_goals rw [hFile]; exact outSub (by unfold Within; decide)
        · cases hMode
    have spSetup : (Fwritex.setup d).currentSpace? = d.mem.currentSpace? := by
      obtain ⟨_, eq⟩ := setupFr.eq; rw [eq]; rfl
    have pipesSetup : (Fwritex.setup d).pipes = d.mem.pipes := by
      obtain ⟨_, eq⟩ := setupFr.eq; rw [eq]
    have curSetup : (Fwritex.setup d).current = some l.tid := by
      obtain ⟨_, eq⟩ := setupFr.eq; rw [eq]; exact cur
    have pSetup : ChatPersistent l entry (Fwritex.setup d) :=
      p.afterLocalWrites setupFr (fun w hw => (hSetupWFacts w hw).2.1)
        (fun w hw => (hSetupWFacts w hw).2.2.1) (fun w hw => (hSetupWFacts w hw).2.2.2.1)
    have inputSetup : PipeInputWindow l { l.initial with external := Fwritex.setup d } remaining :=
      pipeInputWindow_of_stdout_writes p stdio.staticIn input spSetup
        (by simp only [KernelData.pipe?, pipesSetup]) (fun w hw => (hSetupWFacts w hw).1) setupFr.bytes
    have spentSetup : Loop.pipeSpent l (Fwritex.setup d) = Loop.pipeSpent l d.mem := by
      have errDisj (offE : Nat) (hE : offE = 40 ∨ offE = 56) :
          field (Fwritex.setup d) stderr offE 64 = field d.mem stderr offE 64 := by
        have hLo : (stderr + BitVec.ofNat 64 offE).toNat + 8 ≤ 0x419000 := by rcases hE with rfl | rfl <;> decide
        have hSub : Within (stderr + BitVec.ofNat 64 offE, 8) (stderr, Musl.Stdio.fileBytes) := by rcases hE with rfl | rfl <;> (unfold Within; decide)
        have sf := stdoutWriteRange_staticFacts (stderr, Musl.Stdio.fileBytes) (by simp)
        apply setupFr.load (Nat.le_trans hLo (by decide))
        intro w hw
        have dW := stdoutWriteRange_disj (hSetupWFacts w hw).1 hLo
          (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.1)
          (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.1)
          (NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ sf.2.2.2)
        exact p.window.injective.apart (Nat.le_trans hLo (by decide)) dW.1 dW.2
      have errEq : Musl.Stdio.pending (Fwritex.setup d) stderr = Musl.Stdio.pending d.mem stderr := by
        unfold Musl.Stdio.pending; rw [errDisj 40 (.inl rfl), errDisj 56 (.inr rfl)]
      change (Spec.Llama2c.pipeBytes { l.initial with external := Fwritex.setup d } l.ports.sink).length +
        Musl.Stdio.pending (Fwritex.setup d) stdout + Musl.Stdio.pending (Fwritex.setup d) stderr =
        (Spec.Llama2c.pipeBytes { l.initial with external := d.mem } l.ports.sink).length +
        Musl.Stdio.pending d.mem stdout + Musl.Stdio.pending d.mem stderr
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesSetup, setupPend, errEq]
    have stdinSetup : StdinWindow l { l.initial with external := Fwritex.setup d } := by
      obtain ⟨n, hn⟩ := stdio.input
      exact ⟨n, pipeInputWindow_of_stdout_writes p stdio.staticIn hn spSetup
        (by simp only [KernelData.pipe?, pipesSetup]) (fun w hw => (hSetupWFacts w hw).1) setupFr.bytes⟩
    have stdioSetup : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Fwritex.setup d } :=
      stdioInv_of_stdout_update stdio p spSetup (pipeFrame_of_kept stdio.pipes setupFr)
        setupRep stdinSetup (by rw [spentSetup]; exact stdio.budget)
        (fun w hw => (hSetupWFacts w hw).1) setupFr.bytes
    have setupAbove : ∀ x : Ptr, d.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte (Fwritex.setup d) x = memByte d.mem x := by
      intro x hge hlt
      apply setupFr.bytes x hlt
      intro w hw
      have wf := (hSetupWFacts w hw).2.2.2.2.1
      exact p.window.injective.apart (by omega) (by omega) (.inr (by change w.1.toNat + w.2 ≤ x.toNat; omega))
    have setupSrcChunk : WriteRequest.chunk (Fwritex.setup d) ⟨(Fwritex.src d).toNat, (Fwritex.count d).toNat⟩ = bs := by
      rw [hCntNat, ← hChunk]
      apply List.ext_getElem
      · simp [Musl.Fmt.Print.chunk, WriteRequest.chunk]
      · intro i hi1 _
        simp only [Musl.Fmt.Print.chunk, WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
        apply UInt8.toBitVec_inj.mp
        have hSrcLow := hSrcRead.1
        have aEq := toNat_add_ofNat hSrcLow hi1
        apply setupFr.load (by change _ + 1 ≤ _; omega)
        intro w hw
        have wf := hSetupWFacts w hw
        apply p.window.injective.apart (by change _ + 1 ≤ _; omega) (by omega)
        rcases hSrcSafe with hLo | hAb
        · exact .inl (by dsimp only; change (Fwritex.src d + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; omega)
        · exact .inr (by dsimp only; change w.1.toNat + w.2 ≤ (Fwritex.src d + BitVec.ofNat 64 i).toNat; omega)
    have setupQuiet : SuccessfulBytes (formatterSink l) stdout [] d.mem (Fwritex.setup d) := by
      intro hClearS
      refine ⟨by unfold clearFile at hClearS ⊢; rwa [setupFlag] at hClearS, ?_⟩
      change pipeContents l stdout (Fwritex.setup d) = pipeContents l stdout d.mem ++ []
      rw [List.append_nil]; unfold pipeContents
      have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := Fwritex.setup d } l.ports.sink =
          Spec.Llama2c.pipeBytes { l.initial with external := d.mem } l.ports.sink := by
        simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesSetup]
      rw [pbEq, setupPend]
      apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := d.mem } l.ports.sink ++ ·)
      by_cases hz : Fwritex.limit d = 0
      · rw [(setupZero hz).1]; rfl
      · have hSetupEq : Fwritex.setup d = Fwritex.pushed d := by unfold Fwritex.setup; rw [ite_eq_right hz]
        have baseEq : field (Fwritex.setup d) stdout 56 64 = field d.mem stdout 56 64 := by
          rw [hSetupEq]; simpa [hFile] using Fwritex.pushedField hEntry 56 64 (by decide) (by decide)
        rw [baseEq]
        apply List.ext_getElem
        · simp [WriteRequest.chunk]
        · intro i hi1 _
          simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
          apply UInt8.toBitVec_inj.mp
          rcases rep.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
          · unfold Musl.Stdio.pending at hi1; rw [hb0, hp0] at hi1; simp at hi1
          · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
            have hCap : FileKind.stdout.capacity = 1024 := rfl
            rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
            have hBufUser : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
            have hLowB : (field d.mem stdout 56 64).toNat + Musl.Stdio.pending d.mem stdout ≤ Memory.userLimit := by
              unfold Musl.Stdio.pending; omega
            have aEq := toNat_add_ofNat hLowB hi1
            have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
            have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x417c08 := by decide
            apply setupFr.load (by change _ + 1 ≤ _; omega)
            intro w hw
            have wf := hSetupWFacts w hw
            apply p.window.injective.apart (by change _ + 1 ≤ _; omega) (by omega)
            rcases wf.1 with hSt | hO | hB | hE
            · exact .inl (by dsimp only; change (field d.mem stdout 56 64 + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; unfold Musl.Stdio.pending at hi1; omega)
            · exact .inr (by dsimp only; change w.1.toNat + w.2 ≤ (field d.mem stdout 56 64 + BitVec.ofNat 64 i).toNat; have h2 := hO.2; dsimp only at h2; omega)
            · -- `setupWrites` never touches `0x417c00..0x418008`
              rcases List.mem_append.mp hw with hSp | hMo
              · unfold Fwritex.spills StackWords.ranges at hSp
                simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
                obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSp
                have ilt := k.isLt; have sNat : (StackWords.slot d k).toNat = d.rsp.toNat - 8 * k.val := wWin.at_ (by omega)
                have h2 := hB.2; dsimp only at h2
                have : (0x417c00 : BitVec 64).toNat + 1032 ≤ 0x419000 := by decide
                omega
              · rw [ite_eq_right hz] at hMo; cases hMo
            · rcases List.mem_append.mp hw with hSp | hMo
              · unfold Fwritex.spills StackWords.ranges at hSp
                simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
                obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSp
                have ilt := k.isLt; have sNat : (StackWords.slot d k).toNat = d.rsp.toNat - 8 * k.val := wWin.at_ (by omega)
                have h2 := hE.2; dsimp only at h2
                have : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
                omega
              · rw [ite_eq_right hz] at hMo; cases hMo
    -- Helper for `inner : Call` with `TailChild d inner (Fwritex.setup d)`
    have innerInfo (inner : Call) (ch : Fwritex.TailChild d inner (Fwritex.setup d)) :
        word inner.args 53 = 0x418078 ∧
          inner.Returnable ∧
          Readable inner.mem (word inner.args 6) (word inner.args 2).toNat ∧
          (word inner.args 6).toNat + (word inner.args 2).toNat ≤ AddressSpace.userAddressLimit ∧
          ((word inner.args 6).toNat + (word inner.args 2).toNat ≤ 0x416fa0 ∨
            inner.rsp.toNat ≤ (word inner.args 6).toNat) ∧
          (word inner.args 2).toNat ≤ 3072 ∧
          Loop.pipeSpent l inner.mem + (word inner.args 2).toNat ≤ Spec.Llama2c.outMax ∧
          0 < WriteRequest.byteCount inner ∧ WriteRequest.byteCount inner ≤ 4096 := by
      have inFs : word inner.args 53 = 0x418078 := by
        have hEq := congrArg Prod.fst ch.saved.2.2.2.2.2.2
        simpa [word, savedControls] using hEq.trans hFs
      have ex := hEntry.exitSetup hRet
      have inRetEq : inner.ret = d.ret := by
        unfold Call.ret; rw [ch.memory, ch.stack]
        simpa [Fwritex.spills, StackWords.readSaved, StackWords.slot] using ex.saved 0 (by decide)
      have inRet : inner.Returnable :=
        ⟨by rw [ch.memory, ch.stack]; exact setupFr.readable hRet.1, by rw [inRetEq]; exact hRet.2⟩
      have inPendLe : Musl.Stdio.pending (Fwritex.setup d) stdout ≤ 1024 := by
        rcases setupRep.writeBounds with ⟨hb, hp, _⟩ | ⟨wb1, _, wb3, wb4⟩
        · unfold Musl.Stdio.pending; rw [hb, hp]; simp
        · have hCap : FileKind.stdout.capacity = 1024 := rfl
          rw [hCap] at wb4
          unfold Musl.Stdio.pending; omega
      have inBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending (Fwritex.setup d) stdout := by
        have b := WriteRequest.bufferedCount (c := inner) (k := .stdout)
          (by rw [ch.memory, WriteRequest.file, ch.file.trans hFile]; exact setupRep)
        rwa [ch.memory, WriteRequest.file, ch.file.trans hFile] at b
      have inBc : WriteRequest.byteCount inner = Musl.Stdio.pending (Fwritex.setup d) stdout + bs.length := by
        unfold WriteRequest.byteCount WriteRequest.count
        rw [inBufCnt, ch.count, hCntNat]
      refine ⟨inFs, inRet,
        by rw [ch.memory, ch.source, ch.count, hCntNat]; exact setupFr.readable hSrcRead,
        by rw [ch.source, ch.count, hCntNat]; exact hSrcUser,
        by rw [ch.stack, ch.source, ch.count, hCntNat]; exact hSrcSafe,
        by rw [ch.count, hCntNat]; omega,
        by rw [ch.memory, spentSetup, ch.count, hCntNat]; exact hBudget,
        by rw [inBc]; omega, by rw [inBc]; omega⟩
    have hReady : Output.Fwritex.DirectReady dc := by
      refine ⟨hEntry, hRet, hAllowed, hOv, hTarget, cur, ?_⟩
      intro inner ch
      obtain ⟨inFs, inRet, inRd, inUser, inSafe, inCnt, inBud, _, _⟩ := innerInfo inner ch
      cases first
      · exact (ch.memory ▸ pSetup).writerEntry (ch.memory ▸ stdioSetup) (ch.memory ▸ curSetup)
          (ch.memory ▸ spSetup.trans hSp) (ch.file.trans hFile) inFs hoff1 (by omega)
          (ch.stack.trans hRsp) inRet.2 inRd inUser inSafe inCnt inBud
      · have r := (ch.memory ▸ pSetup).firstProbeRoom (ch.memory ▸ stdioSetup) (ch.memory ▸ curSetup)
          (ch.memory ▸ spSetup.trans hSp) (ch.file.trans hFile) inFs hoff1 hoff2
          (ch.stack.trans hRsp) inRet inRd inUser inSafe inCnt inBud
        have hCtxEq : dc.firstCtx inner = ⟨inner, l, sp, inner.mem⟩ := by
          unfold Fwritex.DirectContext.firstCtx; dsimp only [dc]; rw [ch.memory]
        change FirstProbe.Room (dc.firstCtx inner)
        rw [hCtxEq]; exact r
    refine ⟨hQuiet, by rw [hCtx]; exact ⟨⟨rfl, rfl⟩, hReady⟩, by rw [hCtx]; exact Nat.zero_le _, ?_⟩
    intro o rs hPost
    rw [hCtx] at hPost
    obtain ⟨hAbi, df, _, inner, ch, body⟩ := hPost
    obtain ⟨inFs, inRet, inRd, inUser, inSafe, inCnt, inBud, inPos, inSmall⟩ := innerInfo inner ch
    have hState : StdoutWriterPost l entry H d remaining o ∧
        SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
      have fsSetup : (Fwritex.setup d).fileSystem = d.mem.fileSystem := by obtain ⟨_, eq⟩ := setupFr.eq; rw [eq]
      have sbkSetup : StdoutBytesKept entry d.rsp d.mem (Fwritex.setup d) :=
        StdoutBytesKept.of_bytes p setupFr.bytes
          (fun w hw => StdoutBytesKept.of_local_stdout (hSetupWFacts w hw).2.1 (hSetupWFacts w hw).1 (hSetupWFacts w hw).2.2.2.2.1)
          (by omega)
      cases first
      · dsimp only [dc] at body
        have hScr := (ch.memory ▸ pSetup).writerScratch inFs hoff1 (by omega) (ch.stack.trans hRsp)
        obtain ⟨pO, stdioO, inputO, spentO, succIn, aboveIn, sbkIn⟩ :=
          stdoutPipeWrite_state (ch.memory ▸ pSetup) (ch.memory ▸ stdioSetup) (ch.memory ▸ inputSetup)
            (ch.file.trans hFile) inFs hoff1 (by omega) (ch.stack.trans hRsp)
            inPos inSmall inBud hScr body
        have hSucc : SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
          have hComb := setupQuiet.append (by
            rw [ch.memory, ch.source, ch.count, setupSrcChunk] at succIn
            exact succIn)
          simpa using hComb
        obtain ⟨curO, spO, fsO⟩ := pipeWrite_cur_sp body
        refine ⟨⟨pO, stdioO, inputO, ?_, ?_, curO.trans cur.symm,
          spO.trans (by rw [ch.memory]; exact spSetup),
          fun hz => by rw [hz] at hPosCnt; simp at hPosCnt,
          sbkSetup.trans (ch.stack ▸ ch.memory ▸ sbkIn),
          fsO.trans (by rw [ch.memory]; exact fsSetup)⟩, hSucc⟩
        · rw [ch.memory, spentSetup] at spentO
          unfold WriteRequest.count at spentO; rw [ch.count] at spentO; exact spentO
        · intro x hge hlt
          exact (aboveIn x (by rw [ch.stack]; exact hge) hlt).trans (ch.memory ▸ setupAbove x hge hlt)
      · dsimp only [dc] at body
        have hInScr : ∀ before m, FirstProbe.Probed (dc.firstCtx inner) before m →
            ∀ inner2, StdoutWrite.Child inner LinuxUser.Syscalls.Errno.ENOTTY.result m inner2 →
              WriteRequest.Scratch inner2 := by
          intro before m io inner2 ch2
          have instFr2 := StdoutWrite.installedFrame inner
          obtain ⟨prior2, hExp2, hPh2⟩ := io.entered
          have curP2 := hPh2.current.symm.trans io.current
          have pIn : ChatPersistent l entry inner.mem := ch.memory ▸ pSetup
          have pInst2 : ChatPersistent l entry (StdoutWrite.installed inner) := by
            apply pIn.afterLocalWrites instFr2
            · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [ch.file.trans hFile]; exact .inr (.inr (.inl (by unfold Within; decide)))
            · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [ch.file.trans hFile]; unfold NumDisjoint; decide
            · intro w hw; obtain rfl := List.mem_singleton.mp hw; rw [ch.file.trans hFile]
              have : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
              exact .inr (by dsimp only; omega)
          have pM2 := ((pInst2.afterTimers hExp2).afterPhaseChanged hPh2 curP2).afterPhaseChanged io.resumed io.current
          have spillEq2 : inner.rsp - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (off + 32) := by
            change inner.rsp - BitVec.ofNat 64 32 = _; rw [ch.stack.trans hRsp, sub_sub_ofNat_eq']
          have spF2 := pM2.belowChatSp_facts (w := (inner.rsp - 32, 8)) (k := off + 32)
            (by omega) (by omega) (by dsimp only; omega) spillEq2
          have pIn2 : ChatPersistent l entry inner2.mem := by
            rw [ch2.memory]
            apply pM2.afterLocalWrites (StdoutWrite.childFrame inner LinuxUser.Syscalls.Errno.ENOTTY.result m)
            · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · rw [ch.file.trans hFile]; exact .inr (.inr (.inl (by unfold Within; decide)))
              · exact spF2.1
            · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · rw [ch.file.trans hFile]; unfold NumDisjoint; decide
              · exact spF2.2.1
            · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · rw [ch.file.trans hFile]; have : (stdout + 144).toNat + 4 ≤ 0x419000 := by decide
                exact .inr (by dsimp only; omega)
              · exact spF2.2.2.1
          have in2Fs : word inner2.args 53 = 0x418078 := by
            have hEq := congrArg Prod.fst ch2.abi.2.2.2.2.2.2
            simpa [word, savedControls] using hEq.trans inFs
          exact pIn2.writerScratch in2Fs (d := off + 32) (by omega) (by omega) (ch2.stack.trans spillEq2)
        obtain ⟨pO, stdioO, inputO, spentO, succIn, aboveIn, sbkIn⟩ :=
          stdoutFirstProbe_state (a := dc.firstCtx inner) (ch.memory ▸ pSetup) (ch.memory ▸ stdioSetup)
            (ch.memory ▸ inputSetup) (ch.file.trans hFile) inFs hoff1 hoff2 (ch.stack.trans hRsp)
            inRd inSafe inPos inSmall inBud hInScr body
        have hSucc : SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
          dsimp only [Fwritex.DirectContext.firstCtx, dc] at succIn
          have hComb := setupQuiet.append (by
            rw [ch.memory, ch.source, ch.count, setupSrcChunk] at succIn
            exact succIn)
          simpa using hComb
        obtain ⟨curO, spO, fsO⟩ := firstProbe_cur_sp body
        refine ⟨⟨pO, stdioO, inputO, ?_, ?_, curO.trans cur.symm,
          spO.trans (by dsimp only [Fwritex.DirectContext.firstCtx, dc]; rw [ch.memory]; exact spSetup),
          fun hz => by rw [hz] at hPosCnt; simp at hPosCnt,
          sbkSetup.trans (by dsimp only [Fwritex.DirectContext.firstCtx, dc] at sbkIn; rw [ch.stack, ch.memory] at sbkIn; exact sbkIn),
          fsO.trans (by dsimp only [Fwritex.DirectContext.firstCtx, dc]; rw [ch.memory]; exact fsSetup)⟩, hSucc⟩
        · dsimp only [Fwritex.DirectContext.firstCtx, dc] at spentO
          rw [ch.memory, spentSetup, ch.count] at spentO; exact spentO
        · intro x hge hlt
          dsimp only [Fwritex.DirectContext.firstCtx, dc] at aboveIn
          exact (aboveIn x (by rw [ch.stack]; exact hge) hlt).trans (ch.memory ▸ setupAbove x hge hlt)
    exact ⟨hAbi, df, hState.2, hCont o hState.1⟩

end ProvableZdr.Llama2c.ChatLoop

