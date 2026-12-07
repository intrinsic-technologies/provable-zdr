import ProvableZdr.Llama2c.ChatLoop.StdoutWriter
import ProvableZdr.Llama2c.ChatLoop.Output.FwritexLine

/-! Full stdout `__fwritex` writer admission (`stdoutFwritexUseFull`) for
    arbitrary byte sequences (including `'\n'`) from any source disjoint from
    chat's active scratch stack, `stdout`'s FILE/buffer, and `errno` — covering
    `.rodata` literals, main-frame byte tables (`tok.byte_pieces`), and
    heap-allocated vocabulary pieces (`(t.ptr m id, piece.length + 1) ∈ H.allocs`).

    Dispatches across all three `__fwritex` paths in `Fwritex.stdoutWriterSpecFull`:
    1. fitting buffered write (`Fwritex.fittingSpec` + `TimersExpired`),
    2. direct overflow (`Fwritex.directSpec`, first-use `__stdout_write` or regular `__stdio_write`),
    3. line-buffered LF split (`Fwritex.lineSpec`, flushing through the last `'\n'`
       via `__stdout_write` / `__stdio_write` and copying the suffix into the reset buffer). -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Llama2c.Calls Output
open Musl.Fmt (FileSink)
open Musl.Fmt.Print (WriterChoice WriterUse SuccessfulBytes clearFile)

/-! ### Source-away geometry covering `.rodata`, main frame, and heap allocations -/

/-- Source buffer `(src, len)` lies below `AddressSpace.userAddressLimit` and is
    disjoint from chat's active stack below `rsp`, `stdout`'s FILE struct,
    `stdout`'s 1032-byte buffer slot, and `errno`. -/
def PieceSrcAway (entry : KernelState) (rsp src : Ptr) (len : Nat) : Prop :=
  src.toNat + len ≤ AddressSpace.userAddressLimit ∧
  (src.toNat + len ≤ (mainBase entry + 968).toNat - 32712 ∨ rsp.toNat ≤ src.toNat) ∧
  NumDisjoint (src, len) (stdout, Musl.Stdio.fileBytes) ∧
  NumDisjoint (src, len) (0x417c00, 1032) ∧
  NumDisjoint (src, len) (0x4180ac, 4)

theorem PieceSrcAway.of_rodata {l entry m} (p : ChatPersistent l entry m)
    {rsp src : Ptr} {len : Nat} (hLo : src.toNat + len ≤ 0x416fa0) :
    PieceSrcAway entry rsp src len := by
  have hSb := p.layout.stackBase
  have hU : (0x416fa0 : Nat) ≤ AddressSpace.userAddressLimit := by decide
  have hOut : 0x416fa0 ≤ stdout.toNat := by decide
  have hBuf : 0x416fa0 ≤ (0x417c00 : BitVec 64).toNat := by decide
  have hErr : 0x416fa0 ≤ (0x4180ac : BitVec 64).toNat := by decide
  exact ⟨by omega, .inl (by omega), .inl (by dsimp only; omega),
    .inl (by dsimp only; omega), .inl (by dsimp only; omega)⟩

theorem PieceSrcAway.of_above {l entry m} (_p : ChatPersistent l entry m)
    {rsp src : Ptr} {len : Nat} (hRspGe : 0x419000 ≤ rsp.toNat)
    (hGe : rsp.toNat ≤ src.toNat) (hUser : src.toNat + len ≤ AddressSpace.userAddressLimit) :
    PieceSrcAway entry rsp src len := by
  have hOut : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have hBuf : (0x417c00 : BitVec 64).toNat + 1032 ≤ 0x419000 := by decide
  have hErr : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
  exact ⟨hUser, .inr hGe,
    .inr (Nat.le_trans hOut (Nat.le_trans hRspGe hGe)),
    .inr (Nat.le_trans hBuf (Nat.le_trans hRspGe hGe)),
    .inr (Nat.le_trans hErr (Nat.le_trans hRspGe hGe))⟩

theorem PieceSrcAway.of_alloc {l entry m H} (p : ChatPersistent l entry m)
    (inv : HeapInv (heapEnv l) m H) {rsp src : Ptr} {len : Nat} {a : Range}
    (ha : a ∈ H.allocs) (hIn : Within (src, len) a)
    (hRspHi : rsp.toNat ≤ (mainBase entry + 968).toNat + 56) :
    PieceSrcAway entry rsp src len := by
  obtain ⟨r, hr, _, hlo, hhi⟩ := inv.1.allocsGroup a ha
  have hRegUser : r.base.toNat + r.len ≤ AddressSpace.userAddressLimit :=
    inv.1.regionsBelowTaskSize r hr
  have hSubR : Within (src, len) r.range := ⟨Nat.le_trans hlo hIn.1, Nat.le_trans hIn.2 hhi⟩
  obtain ⟨fx, hfx, fxLo, fxHi⟩ := p.layout.stackForeign
  rw [p.window.base] at fxLo fxHi
  have hDisjFx := NumDisjoint.within hSubR ⟨Nat.le_refl _, Nat.le_refl _⟩ (inv.1.regionsForeign r hr fx hfx)
  have hDisjData := NumDisjoint.within hSubR ⟨Nat.le_refl _, Nat.le_refl _⟩ (inv.1.regionsForeign r hr _ p.layout.dataSeg)
  have hSt : src.toNat + len ≤ (mainBase entry + 968).toNat - 32712 ∨ rsp.toNat ≤ src.toNat := by
    rcases hDisjFx with hL | hR
    · exact .inl (by dsimp only at hL; omega)
    · exact .inr (by dsimp only at hR; omega)
  exact ⟨Nat.le_trans hSubR.2 hRegUser, hSt,
    NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (by unfold Within; decide) hDisjData,
    NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (by unfold Within; decide) hDisjData,
    NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ (by unfold Within; decide) hDisjData⟩

theorem PieceSrcAway.sub {entry : KernelState} {rsp src : Ptr} {len off k : Nat}
    (h : PieceSrcAway entry rsp src len) (hFit : off + k ≤ len) :
    PieceSrcAway entry rsp (src + BitVec.ofNat 64 off) k := by
  have hULim : AddressSpace.userAddressLimit < 2 ^ 64 := by decide
  have hAddr : (src + BitVec.ofNat 64 off).toNat = src.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 := h.1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hW : Within (src + BitVec.ofNat 64 off, k) (src, len) := by
    unfold Within; dsimp only; rw [hAddr]; exact ⟨by omega, by omega⟩
  refine ⟨by rw [hAddr]; have := h.1; omega, ?_,
    NumDisjoint.within hW ⟨Nat.le_refl _, Nat.le_refl _⟩ h.2.2.1,
    NumDisjoint.within hW ⟨Nat.le_refl _, Nat.le_refl _⟩ h.2.2.2.1,
    NumDisjoint.within hW ⟨Nat.le_refl _, Nat.le_refl _⟩ h.2.2.2.2⟩
  rcases h.2.1 with hL | hR
  · exact .inl (by rw [hAddr]; omega)
  · exact .inr (by rw [hAddr]; omega)

theorem PieceSrcAway.mono_rsp {entry : KernelState} {rsp1 rsp2 src : Ptr} {len : Nat}
    (h : PieceSrcAway entry rsp2 src len) (hLe : rsp1.toNat ≤ rsp2.toNat) :
    PieceSrcAway entry rsp1 src len :=
  ⟨h.1, h.2.1.imp id (fun hGe => Nat.le_trans hLe hGe), h.2.2⟩

theorem PieceSrcAway.disj_of_stdoutWrite {entry : KernelState} {rsp src : Ptr} {len : Nat}
    (h : PieceSrcAway entry rsp src len) {w : Range}
    (hW : ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ rsp.toNat) ∨
      Within w (stdout, Musl.Stdio.fileBytes) ∨ Within w (0x417c00, 1032) ∨ Within w (0x4180ac, 4)) :
    NumDisjoint (src, len) w := by
  rcases hW with ⟨w1, w2⟩ | hO | hB | hE
  · rcases h.2.1 with hL | hR
    · exact .inl (by dsimp only; omega)
    · exact .inr (by dsimp only; omega)
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hO h.2.2.1
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hB h.2.2.2.1
  · exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hE h.2.2.2.2

theorem PieceSrcAway.bytes_kept {entry : KernelState} {rsp src : Ptr} {len : Nat} {m m' : KernelData}
    (h : PieceSrcAway entry rsp src len) (hKept : StdoutBytesKept entry rsp m m') :
    ∀ i < len, memByte m' (src + BitVec.ofNat 64 i) = memByte m (src + BitVec.ofNat 64 i) := by
  intro i hi
  have hULim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have hAddr := toNat_add_ofNat (Nat.le_trans h.1 hULim) hi
  have hSub : Within (src + BitVec.ofNat 64 i, 1) (src, len) := by
    unfold Within; dsimp only; rw [hAddr]; exact ⟨by omega, by omega⟩
  apply hKept (src + BitVec.ofNat 64 i) (by have := h.1; omega)
  · rcases h.2.1 with hL | hR
    · exact .inl (by omega)
    · exact .inr (by omega)
  · exact NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ h.2.2.1
  · exact NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ h.2.2.2.1
  · exact NumDisjoint.within hSub ⟨Nat.le_refl _, Nat.le_refl _⟩ h.2.2.2.2

/-! ### Small private helpers -/

private theorem bv_sub_sub_pw (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem subWindow_pw {m : KernelData} {rsp : Ptr} {below above k b a : Nat}
    (w : Llama2c.Calls.Window m rsp below above)
    (hk : k + b ≤ below) (ha : a ≤ k + above) :
    Llama2c.Calls.Window m (rsp - BitVec.ofNat 64 k) b a := by
  have hLow := w.low; have hHi := w.high
  have baseNat : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := w.at_ (by omega)
  have loEq : (rsp - BitVec.ofNat 64 k) - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (k + b) :=
    bv_sub_sub_pw rsp k b
  refine ⟨by omega, by omega, ?_, ?_, w.injective⟩
  · rw [loEq]; exact w.readAt hk (by omega)
  · rw [loEq]; exact w.writeAt hk (by omega)

private theorem memByte_afterTimers_pw {k m : KernelData} (t : TimersExpired k m) (x : Ptr) :
    memByte m x = memByte k x := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem memLoad8_eq_of_memByte_eq {m m' : KernelData} {x y : Ptr} (h : memByte m x = memByte m' y) :
    memLoad m x 8 = memLoad m' y 8 := by
  simpa [memLoad] using congrArg UInt8.toBitVec h

private theorem memLoad_afterTimers_pw {k m : KernelData} (t : TimersExpired k m) (a : Ptr) (n : Nat) :
    memLoad m a n = memLoad k a n := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem current_afterTimers_pw {k m : KernelData} (t : TimersExpired k m) :
    m.current = k.current := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem fs_afterTimers_pw {k m : KernelData} (t : TimersExpired k m) :
    m.fileSystem = k.fileSystem := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem fs_afterPhase_pw {k m : KernelData} {tid} (ph : PhaseChanged k m tid) :
    m.fileSystem = k.fileSystem := by
  have h := congrArg KernelData.fileSystem ph.eq_tasks; exact h

theorem currentProcess_of_kept_pw {m k : KernelData} {W : List Range} (fr : KeptBytes m k W) :
    k.currentProcess? = m.currentProcess? := by
  obtain ⟨_, eq⟩ := fr.eq; rw [eq]; rfl

theorem currentProcess_afterTimers_pw {m k : KernelData} (t : TimersExpired m k) :
    k.currentProcess? = m.currentProcess? := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

theorem currentProcess_afterPhase_pw {m k : KernelData} {tid : Tid}
    (ph : PhaseChanged m k tid) :
    k.currentProcess? = m.currentProcess? := by
  obtain ⟨task, p, found, _, _, rfl⟩ := ph
  cases hC : m.current with
  | none =>
    unfold KernelData.currentProcess? KernelData.currentTask?
    change (m.current.bind _).bind _ = (m.current.bind _).bind _
    rw [hC]; rfl
  | some t =>
    by_cases he : t = tid
    · subst he
      simp [KernelData.currentProcess?, KernelData.currentTask?, hC, task?_setTask, found]
      rfl
    · simp [KernelData.currentProcess?, KernelData.currentTask?, hC, task?_setTask, Ne.symm he]
      rfl

theorem currentProcess_afterPipeWriteEffect_pw {k id bs rw n}
    (e : PipeWrite.Effect k id bs rw n) :
    n.currentProcess? = k.currentProcess? := by
  cases e <;> rfl

private theorem pipes_afterTimers_pw {k m : KernelData} (t : TimersExpired k m) :
    m.pipes = k.pipes := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem pipeFrame_of_kept_pw {l m m' W} (h : PipeFrame l { l.initial with external := m })
    (fr : KeptBytes m m' W) : PipeFrame l { l.initial with external := m' } := by
  obtain ⟨_, rfl⟩ := fr.eq
  exact ⟨h.stdin, h.stdout, h.stderr, h.identities, h.source, h.closed, h.sink, h.reader⟩

private theorem pipeFrame_afterTimers_pw {l m k} (t : TimersExpired m k)
    (h : PipeFrame l { l.initial with external := m }) :
    PipeFrame l { l.initial with external := k } := by
  induction t with
  | refl => exact h
  | expire tm found kind _ _ ih => exact ih (Main.BuildTokenizerSampler.pipeFrameAfterExpiry _ tm h found kind)

private theorem pipeFrame_afterPhase_pw {l m k} (ph : PhaseChanged m k l.tid)
    (h : PipeFrame l { l.initial with external := m }) :
    PipeFrame l { l.initial with external := k } := by
  obtain ⟨task, p, found, _, _, rfl⟩ := ph
  have descEq (fd : DescriptorNumber) :
      LinuxUserPrelude.descriptorFile? { l.initial with external := m.setTask l.tid { task with phase := p } } l.tid fd =
      LinuxUserPrelude.descriptorFile? { l.initial with external := m } l.tid fd := by
    unfold LinuxUserPrelude.descriptorFile?
    simp only [task?_setTask, found, ↓reduceIte]; rfl
  have idEq (fd : DescriptorNumber) :
      descriptionId? { l.initial with external := m.setTask l.tid { task with phase := p } } l.tid fd =
      descriptionId? { l.initial with external := m } l.tid fd := by
    unfold descriptionId?
    simp only [task?_setTask, found, ↓reduceIte]; rfl
  exact ⟨(descEq 0).trans h.stdin, (descEq 1).trans h.stdout, (descEq 2).trans h.stderr,
    fun fd hfd => (idEq fd).trans (h.identities fd hfd), h.source, h.closed, h.sink, h.reader⟩

theorem pipeInputWindow_of_writes_pw {l entry m m' remaining} {W : List Range}
    (p : ChatPersistent l entry m)
    (inRep : FileRep m stdin .stdin)
    (input : PipeInputWindow l { l.initial with external := m } remaining)
    (hSp : m'.currentSpace? = m.currentSpace?)
    (hPipeSrc : m'.pipe? l.ports.source = m.pipe? l.ports.source)
    (hW : ∀ w ∈ W, StdoutWriteRange w)
    (hBytes : ∀ x : Ptr, x.toNat < Memory.userLimit →
      (∀ w ∈ W, Apart m x 1 w.1 w.2) → memByte m' x = memByte m x) :
    PipeInputWindow l { l.initial with external := m' } remaining := by
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, hSp]
  have hLow := p.window.low; have hHi := p.window.high
  have loadDisj {a : Ptr} {bits : Nat} (hLo : a.toNat + bits / 8 ≤ 0x419000)
      (hOut : NumDisjoint (a, bits / 8) (stdout, Musl.Stdio.fileBytes))
      (hBuf : NumDisjoint (a, bits / 8) (0x417c00, 1032))
      (hErr : NumDisjoint (a, bits / 8) (0x4180ac, 4)) :
      memLoad m' a bits = memLoad m a bits := by
    have hULim : 0x419000 ≤ Memory.userLimit := by decide
    apply memLoad_congr; intro i hi
    have aEq := toNat_add_ofNat (Nat.le_trans hLo hULim) hi
    have hSub : Within (a + BitVec.ofNat 64 i, 1) (a, bits / 8) := by
      unfold Within; dsimp only; rw [aEq]; omega
    apply hBytes (a + BitVec.ofNat 64 i) (by omega)
    intro w hw
    rcases hW w hw with hS | hO | hB | hE
    · exact p.window.injective.apart (by omega) hS.2 (.inl (by dsimp only; omega))
    · exact p.window.injective.apart (by omega) (Nat.le_trans hO.2 (by decide))
        (NumDisjoint.within hSub hO hOut)
    · exact p.window.injective.apart (by omega) (Nat.le_trans hB.2 (by decide))
        (NumDisjoint.within hSub hB hBuf)
    · exact p.window.injective.apart (by omega) (Nat.le_trans hE.2 (by decide))
        (NumDisjoint.within hSub hE hErr)
  have h8 : field m' stdin 8 64 = field m stdin 8 64 :=
    loadDisj (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)
  have h16 : field m' stdin 16 64 = field m stdin 16 64 :=
    loadDisj (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)
  obtain ⟨xs, hB, hQ⟩ := input
  refine ⟨xs, ⟨by change (field m' stdin 16 64).toNat = (field m' stdin 8 64).toNat + xs.length; rw [h8, h16]; exact hB.extent,
    fun hne => by change Readable m' (field m' stdin 8 64) xs.length; rw [h8]; exact ⟨(hB.readable hne).1, Accessible.of_space' view (hB.readable hne).2⟩,
    fun i hi => by
      change memLoad m' (field m' stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
      rcases inRep.readBounds with ⟨z0, z1⟩ | ⟨rb1, _, rb3⟩
      · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hB.extent
        rw [z0, z1] at hExt; simp at hExt; omega
      · have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := hB.extent
        have hBufEq : (FileKind.stdin.buffer stdin).toNat = 0x4177e8 := by unfold FileKind.buffer; decide
        have hCapEq : FileKind.stdin.capacity = 1024 := rfl
        change (FileKind.stdin.buffer stdin).toNat ≤ (field m stdin 8 64).toNat at rb1
        change (field m stdin 16 64).toNat ≤ (FileKind.stdin.buffer stdin).toNat + FileKind.stdin.capacity at rb3
        rw [hBufEq] at rb1; rw [hBufEq, hCapEq] at rb3
        have hULim : 0x4177e8 + 1024 ≤ Memory.userLimit := by decide
        have aEq := toNat_add_ofNat (by omega : (field m stdin 8 64).toNat + xs.length ≤ Memory.userLimit) hi
        have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x4177e8 := by decide
        have hBufSt : 0x4177e8 + 1024 ≤ (0x417c00 : BitVec 64).toNat := by decide
        have hErrSt : 0x4177e8 + 1024 ≤ (0x4180ac : BitVec 64).toNat := by decide
        have hHiB : 0x4177e8 + 1024 ≤ 0x419000 := by decide
        have hEqB : memLoad m' (field m stdin 8 64 + BitVec.ofNat 64 i) 8 =
            memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 :=
          loadDisj (by rw [aEq]; omega) (.inr (by dsimp only; rw [aEq]; omega))
            (.inl (by dsimp only; rw [aEq]; omega)) (.inl (by dsimp only; rw [aEq]; omega))
        exact hEqB.trans (hB.bytes i hi)⟩,
    by simpa only [Spec.Llama2c.pipeBytes, hPipeSrc] using hQ⟩

private theorem memByte_eq_of_memLoad8_pw {m m' : KernelData} {x : Ptr}
    (h : memLoad m' x 8 = memLoad m x 8) : memByte m' x = memByte m x :=
  UInt8.toBitVec_inj.mp (by simpa [memLoad] using h)

private theorem taskAlone_afterPhase_pw {m k : KernelData} {tid : Tid}
    (hPh : PhaseChanged m k tid) (hAl : TaskAlone m tid) : TaskAlone k tid := by
  obtain ⟨_, _, _, _, _, hEq⟩ := hPh
  intro u' tk' hu'
  rw [hEq] at hu'
  by_cases he : u' = tid
  · exact he
  · rw [task?_setTask, ite_eq_right (Ne.symm he)] at hu'; exact hAl u' tk' hu'

private theorem taskAlone_afterTimers_pw {m k : KernelData} {tid : Tid}
    (el : TimersExpired m k) (hAl : TaskAlone m tid) : TaskAlone k tid := by
  intro u' tk' hu'
  change k.tasks.get? u' = some tk' at hu'
  rw [el.memory.2.2.2] at hu'
  exact hAl u' tk' hu'

private theorem pipeWrite_cur_sp_pw {c : Call} {l : Launch} {sp : AddressSpace} {o : Musl.Fmt.Print.Output} {rs}
    (hPost : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs) :
    o.store.current = some l.tid ∧ o.store.currentSpace? = c.mem.currentSpace? ∧
    o.store.fileSystem = c.mem.fileSystem ∧
    (TaskAlone c.mem l.tid → TaskAlone o.store l.tid) ∧
    o.store.currentProcess? = c.mem.currentProcess? := by
  obtain ⟨_, _, _, k, resumed, _, mid, _, wPost, _, eqO, elapsed, _⟩ := hPost
  obtain ⟨_, eqP⟩ := (WriteRequest.frame c).eq
  obtain ⟨_, eqR⟩ := wPost.returned.frame.eq
  obtain ⟨prior, hExpPre, hPhPre⟩ := wPost.entered
  have curPrior := hPhPre.current.symm.trans wPost.current
  have curKernel := wPost.effect.memory.1.trans wPost.current
  have curMid : mid.store.current = some l.tid := by
    have h1 : mid.store.current = resumed.current := by rw [eqR]
    exact h1.trans (wPost.phase.current.trans curKernel)
  have spMid : mid.store.currentSpace? = c.mem.currentSpace? := by
    have h1 : mid.store.currentSpace? = resumed.currentSpace? := by rw [eqR]; rfl
    have h2 := (wPost.phase.memory curKernel).1
    have hEffSp : ∀ {k id bs rw n}, PipeWrite.Effect k id bs rw n → n.currentSpace? = k.currentSpace? := by
      intro k id bs rw n e; cases e <;> rfl
    have h4 := (hPhPre.memory curPrior).1
    have h5 := hExpPre.memory.1
    have h6 : (WriteRequest.prepared c).currentSpace? = c.mem.currentSpace? := by rw [eqP]; rfl
    exact h1.trans (h2.trans ((hEffSp wPost.effect).trans (h4.trans (h5.trans h6))))
  have fsMid : mid.store.fileSystem = c.mem.fileSystem := by
    have hEffFs : ∀ {k id bs rw n}, PipeWrite.Effect k id bs rw n → n.fileSystem = k.fileSystem := by
      intro k id bs rw n e; cases e <;> rfl
    have h1 : mid.store.fileSystem = resumed.fileSystem := by rw [eqR]
    have h2 : resumed.fileSystem = (WriteRequest.prepared c).fileSystem :=
      (fs_afterPhase_pw wPost.phase).trans ((hEffFs wPost.effect).trans ((fs_afterPhase_pw hPhPre).trans (fs_afterTimers_pw hExpPre)))
    exact h1.trans (h2.trans (by rw [eqP]))
  have procMid : mid.store.currentProcess? = c.mem.currentProcess? :=
    (currentProcess_of_kept_pw wPost.returned.frame).trans
      ((currentProcess_afterPhase_pw wPost.phase).trans
        ((currentProcess_afterPipeWriteEffect_pw wPost.effect).trans
          ((currentProcess_afterPhase_pw hPhPre).trans
            ((currentProcess_afterTimers_pw hExpPre).trans (currentProcess_of_kept_pw (WriteRequest.frame c))))))
  have aloneO : TaskAlone c.mem l.tid → TaskAlone o.store l.tid := by
    intro hAl
    have hPrep : TaskAlone (WriteRequest.prepared c) l.tid := fun u' tk' hu' => by rw [eqP] at hu'; exact hAl u' tk' hu'
    have hPr := taskAlone_afterTimers_pw hExpPre hPrep
    have hBef := taskAlone_afterPhase_pw hPhPre hPr
    have hK : TaskAlone k l.tid := fun u' tk' hu' => by
      change k.tasks.get? u' = some tk' at hu'; rw [wPost.effect.memory.2.1] at hu'; exact hBef u' tk' hu'
    have hRes := taskAlone_afterPhase_pw wPost.phase hK
    have hMid : TaskAlone mid.store l.tid := fun u' tk' hu' => by rw [eqR] at hu'; exact hRes u' tk' hu'
    exact taskAlone_afterTimers_pw elapsed hMid
  rw [eqO]
  exact ⟨(current_afterTimers_pw elapsed).trans curMid, elapsed.memory.1.trans spMid,
    (fs_afterTimers_pw elapsed).trans fsMid, aloneO,
    (currentProcess_afterTimers_pw elapsed).trans procMid⟩

private theorem firstProbe_cur_sp_pw {a : FirstProbe.Context} {o : Musl.Fmt.Print.Output} {rs}
    (hPost : FirstProbe.spec.post a o rs) :
    o.store.current = some a.launch.tid ∧ o.store.currentSpace? = a.caller.mem.currentSpace? ∧
    o.store.fileSystem = a.caller.mem.fileSystem ∧
    (TaskAlone a.caller.mem a.launch.tid → TaskAlone o.store a.launch.tid) ∧
    o.store.currentProcess? = a.caller.mem.currentProcess? := by
  obtain ⟨_, _, _, m, inner, mid, _, _, _, _, io, child, wPost, _, lastExp, _, _⟩ := hPost
  obtain ⟨curMid, spMid, fsMid, aloneMid, procMid⟩ := pipeWrite_cur_sp_pw wPost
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
    rw [child.memory]; exact fsC.trans ((fs_afterPhase_pw io.resumed).trans ((fs_afterPhase_pw hPh1).trans ((fs_afterTimers_pw hExp1).trans fsI)))
  have procInner : inner.mem.currentProcess? = a.caller.mem.currentProcess? := by
    rw [child.memory]
    exact (currentProcess_of_kept_pw chFr).trans
      ((currentProcess_afterPhase_pw io.resumed).trans
        ((currentProcess_afterPhase_pw hPh1).trans
          ((currentProcess_afterTimers_pw hExp1).trans (currentProcess_of_kept_pw instFr))))
  have aloneO : TaskAlone a.caller.mem a.launch.tid → TaskAlone o.store a.launch.tid := by
    intro hAl
    have hInst : TaskAlone (StdoutWrite.installed a.caller) a.launch.tid := by
      obtain ⟨_, eq⟩ := instFr.eq; intro u' tk' hu'; rw [eq] at hu'; exact hAl u' tk' hu'
    have hPr := taskAlone_afterTimers_pw hExp1 hInst
    have hM := taskAlone_afterPhase_pw io.resumed (taskAlone_afterPhase_pw hPh1 hPr)
    have hIn : TaskAlone inner.mem a.launch.tid := by
      obtain ⟨_, eq⟩ := chFr.eq; intro u' tk' hu'; rw [child.memory, eq] at hu'; exact hM u' tk' hu'
    exact taskAlone_afterTimers_pw lastExp (aloneMid hIn)
  exact ⟨(current_afterTimers_pw lastExp).trans curMid, lastExp.memory.1.trans (spMid.trans spInner),
    (fs_afterTimers_pw lastExp).trans (fsMid.trans fsInner), aloneO,
    (currentProcess_afterTimers_pw lastExp).trans (procMid.trans procInner)⟩

theorem stdoutWrites_facts_pw {l entry c} (p : ChatPersistent l entry c.mem)
    (hFile : word c.args 7 = stdout)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 32 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d) :
    ∀ w ∈ StdoutWrite.writes c,
      StdoutWriteRange w ∧
      ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ c.rsp.toNat ∨
        Within w (stdout, Musl.Stdio.fileBytes)) ∧
      w.1.toNat + w.2 ≤ Memory.userLimit := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by rw [hRsp]; exact p.window.at_ (by omega)
  have sp16Eq : c.rsp - 16 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 16) := by
    change c.rsp - BitVec.ofNat 64 16 = _; rw [hRsp, bv_sub_sub_pw]
  have sp16Nat : (c.rsp - 16).toNat = (mainBase entry + 968).toNat - (d + 16) := by
    rw [sp16Eq]; exact p.window.at_ (by omega)
  have sp32Eq : c.rsp - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 32) := by
    change c.rsp - BitVec.ofNat 64 32 = _; rw [hRsp, bv_sub_sub_pw]
  have sp32Nat : (c.rsp - 32).toNat = (mainBase entry + 968).toNat - (d + 32) := by
    rw [sp32Eq]; exact p.window.at_ (by omega)
  intro w hw
  unfold StdoutWrite.writes at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · rw [hFile]; exact ⟨.inr (.inl (by unfold Within; decide)), .inr (by unfold Within; decide), by decide⟩
  · exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
      .inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
  · rw [hFile]; exact ⟨.inr (.inl (by unfold Within; decide)), .inr (by unfold Within; decide), by decide⟩
  · exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩,
      .inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩

/-! ### `WriterEntry`, `FirstProbe.Room`, and `FirstProbe` state transport for `PieceSrcAway` -/

/-- Build `PipeWrite.WriterEntry` for a `stdout` `__stdio_write` call below `Alloc.sp`
    whose source satisfies `PieceSrcAway` (covering `.rodata`, stack/main frame, and heap). -/
theorem ChatPersistent.writerEntryAway {l entry H c sp}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := c.mem })
    (cur : c.mem.current = some l.tid)
    (hSp : c.mem.currentSpace? = some sp)
    (hFile : word c.args 7 = stdout) (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 144 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hRet : c.ret.toNat < Memory.userLimit)
    (hSrcRead : Readable c.mem (word c.args 6) (word c.args 2).toNat)
    (hSrcAway : PieceSrcAway entry c.rsp (word c.args 6) (word c.args 2).toNat)
    (hCount : (word c.args 2).toNat ≤ 3072)
    (hBudget : Loop.pipeSpent l c.mem + (word c.args 2).toNat ≤ Spec.Llama2c.outMax) :
    PipeWrite.WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩ := by
  have w : Llama2c.Calls.Window c.mem c.rsp 144 8 :=
    hRsp ▸ subWindow_pw p.window (k := d) (b := 144) (a := 8) (by omega) (by omega)
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by
    rw [hRsp]; exact p.window.at_ (by omega)
  have rep : FileRep c.mem stdout .stdout := stdio.staticOut
  have acc := p.stdoutAccess rep
  have hFileEq : WriteRequest.file c = stdout := hFile
  have room14 : StackWords.Room 14 c := by
    refine ⟨fun i => w.readAt (k := 8 * i.val) (by have := i.isLt; omega) (by have := i.isLt; omega),
      fun i hi0 => w.writeAt (k := 8 * i.val) (by have := i.isLt; omega)
        (by have := i.isLt; have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)); omega),
      fun i j hij => w.apartAt (k := 8 * i.val) (k' := 8 * j.val)
        (by have := i.isLt; omega) (by have := j.isLt; omega)
        (by have := i.isLt; omega) (by have := j.isLt; omega)
        (by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega)⟩
  have hInput : WriteRequest.Input c 1 := by
    have hOutHi : stdout.toNat + 232 ≤ 0x419000 := by decide
    refine WriteRequest.Input.of_file (kind := .stdout) (hFileEq.symm ▸ rep) (hFileEq.symm ▸ acc) room14 ?_ (.inl rfl)
    intro i; have hi := i.isLt
    have sNat : (StackWords.slot c i).toNat = c.rsp.toNat - 8 * i.val := w.at_ (by omega)
    rw [hFileEq]
    exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  have hPendLe : Musl.Stdio.pending c.mem stdout ≤ 1024 := by
    rcases rep.writeBounds with ⟨hb, hp, _⟩ | ⟨wb1, _, _, wb4⟩
    · unfold Musl.Stdio.pending; rw [hb, hp]; simp
    · have hCap : FileKind.stdout.capacity = 1024 := rfl; rw [hCap] at wb4; unfold Musl.Stdio.pending; omega
  have hBufCnt : (WriteRequest.buffered c).toNat = Musl.Stdio.pending c.mem stdout := by
    have b := WriteRequest.bufferedCount (hFileEq.symm ▸ rep); rwa [hFileEq] at b
  have hByteCnt : WriteRequest.byteCount c = Musl.Stdio.pending c.mem stdout + (word c.args 2).toNat := by
    unfold WriteRequest.byteCount WriteRequest.count; rw [hBufCnt]
  have hSmall : WriteRequest.byteCount c ≤ 4096 := by omega
  have hSrc : WriteRequest.Source c sp := by
    have hBufUser : ∀ v ∈ WriteRequest.entries c, v.address + v.length ≤ AddressSpace.userAddressLimit ∧
        Readable c.mem (BitVec.ofNat 64 v.address) v.length ∧
        ∀ r ∈ StackWords.ranges c (WriteRequest.spills c), Apart c.mem (BitVec.ofNat 64 v.address) v.length r.1 r.2 := by
      intro v hv
      have spillFacts : ∀ r ∈ StackWords.ranges c (WriteRequest.spills c),
          (mainBase entry + 968).toNat - 32712 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ c.rsp.toNat := by
        intro r hr
        unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hr
        simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        obtain ⟨⟨i, _⟩, hi, rfl⟩ := hr
        have hb : 1 ≤ i.val := by rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
        have ilt := i.isLt
        have sNat : (StackWords.slot c i).toNat = c.rsp.toNat - 8 * i.val := w.at_ (by omega)
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      have callerCase : (word c.args 6).toNat + (word c.args 2).toNat ≤ AddressSpace.userAddressLimit ∧
          Readable c.mem (BitVec.ofNat 64 (word c.args 6).toNat) (word c.args 2).toNat ∧
          ∀ r ∈ StackWords.ranges c (WriteRequest.spills c),
            Apart c.mem (BitVec.ofNat 64 (word c.args 6).toNat) (word c.args 2).toNat r.1 r.2 := by
        have hPtrC : BitVec.ofNat 64 (word c.args 6).toNat = word c.args 6 := by
          simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        refine ⟨hSrcAway.1, by rw [hPtrC]; exact hSrcRead, fun r hr => ?_⟩
        have sf := spillFacts r hr
        rw [hPtrC]
        exact p.window.injective.apart hSrcRead.1 (by omega) (hSrcAway.disj_of_stdoutWrite (.inl sf))
      unfold WriteRequest.entries at hv
      split at hv
      · obtain rfl := List.mem_singleton.mp hv; exact callerCase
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
            refine ⟨by dsimp only; omega, by dsimp only; rw [hPtrB]; exact rep.bufRead.sub (by rw [hBufEq]; omega) (by rw [hBufEq, hCap]; omega), fun r hr => ?_⟩
            have sf := spillFacts r hr; dsimp only; rw [hPtrB]
            exact p.window.injective.apart (by omega) (by omega) (.inl (by change (field c.mem stdout 56 64).toNat + Musl.Stdio.pending c.mem stdout ≤ r.1.toNat; omega))
        · exact callerCase
    refine ⟨hSp, p.sys.allocated.mapped, ?_, fun v hv => (hBufUser v hv).1,
      fun v hv => (hBufUser v hv).2.1, fun v hv => (hBufUser v hv).2.2, Nat.le_trans hSmall (by decide)⟩
    unfold WriteRequest.iovAddr WriteRequest.entries
    have hTop := p.top
    split
    · have a72 : (c.rsp - 72).toNat = c.rsp.toNat - 72 := w.at_ (k := 72) (by decide)
      simp only [List.length_cons, List.length_nil]; omega
    · have a88 : (c.rsp - 88).toNat = c.rsp.toNat - 88 := w.at_ (k := 88) (by decide)
      simp only [List.length_cons, List.length_nil]; omega
  have hCharge : (Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink).length +
      WriteRequest.byteCount c ≤ Spec.Llama2c.outMax := by
    rw [hByteCnt]
    have hSpDef : Loop.pipeSpent l c.mem =
        (Spec.Llama2c.pipeBytes { l.initial with external := c.mem } l.ports.sink).length +
        Musl.Stdio.pending c.mem stdout + Musl.Stdio.pending c.mem stderr := rfl
    omega
  exact ⟨hInput, hSrc, p.writerScratch hFs hd1 hd2 hRsp, p.pipeWriteEnv stdio cur hSmall hCharge, hRet, cur⟩

/-- Shared prefix transport for first-use `__stdout_write` from `a.caller.mem`
    through `ioctl(TIOCGWINSZ) → ENOTTY` to the nested `__stdio_write` call `inner`. -/
theorem firstProbePrefix_state {entry H} {a : FirstProbe.Context} {before m inner}
    (p : ChatPersistent a.launch entry a.caller.mem)
    (stdio : PipeStdioInv a.launch (FileHeap.owns H) [] { a.launch.initial with external := a.caller.mem })
    (hFile : word a.caller.args 7 = stdout) (hFs : word a.caller.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 176 ≤ 32712)
    (hRsp : a.caller.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (io : FirstProbe.Probed a before m)
    (child : StdoutWrite.Child a.caller LinuxUser.Syscalls.Errno.ENOTTY.result m inner) :
    ChatPersistent a.launch entry inner.mem ∧
    PipeStdioInv a.launch (FileHeap.owns H) [] { a.launch.initial with external := inner.mem } ∧
    Loop.pipeSpent a.launch inner.mem = Loop.pipeSpent a.launch a.caller.mem ∧
    inner.mem.current = some a.launch.tid ∧
    inner.mem.currentSpace? = a.caller.mem.currentSpace? ∧
    inner.rsp = (mainBase entry + 968) - BitVec.ofNat 64 (d + 32) ∧
    word inner.args 53 = 0x418078 ∧
    (∀ remaining, PipeInputWindow a.launch { a.launch.initial with external := a.caller.mem } remaining →
      PipeInputWindow a.launch { a.launch.initial with external := inner.mem } remaining) ∧
    (∀ x : Ptr, x.toNat < Memory.userLimit →
      (∀ w ∈ StdoutWrite.writes a.caller, Apart a.caller.mem x 1 w.1 w.2) →
      memByte inner.mem x = memByte a.caller.mem x) ∧
    (∀ {x : Ptr} {bits : Nat}, x.toNat + bits / 8 ≤ Memory.userLimit →
      ((x.toNat + bits / 8 ≤ 0x419000 ∧ NumDisjoint (x, bits / 8) (stdout + 72, 8) ∧
        NumDisjoint (x, bits / 8) (stdout + 144, 4)) ∨ a.caller.rsp.toNat ≤ x.toNat) →
      memLoad inner.mem x bits = memLoad a.caller.mem x bits) ∧
    (∀ {src : Ptr} {len : Nat}, PieceSrcAway entry a.caller.rsp src len →
      WriteRequest.chunk inner.mem ⟨src.toNat, len⟩ = WriteRequest.chunk a.caller.mem ⟨src.toNat, len⟩) ∧
    StdoutBytesKept entry a.caller.rsp a.caller.mem inner.mem ∧
    (Musl.Stdio.pending inner.mem stdout = Musl.Stdio.pending a.caller.mem stdout) := by
  have pref := io.prefix child
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have rspNat : a.caller.rsp.toNat = (mainBase entry + 968).toNat - d := by rw [hRsp]; exact p.window.at_ (by omega)
  have spill16Eq : a.caller.rsp - 16 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 16) := by
    change a.caller.rsp - BitVec.ofNat 64 16 = _; rw [hRsp, bv_sub_sub_pw]
  have sp16Nat : (a.caller.rsp - 16).toNat = (mainBase entry + 968).toNat - (d + 16) := by
    rw [spill16Eq]; exact p.window.at_ (by omega)
  have spillEq : a.caller.rsp - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 32) := by
    change a.caller.rsp - BitVec.ofNat 64 32 = _; rw [hRsp, bv_sub_sub_pw]
  have sp32Nat : (a.caller.rsp - 32).toNat = (mainBase entry + 968).toNat - (d + 32) := by
    rw [spillEq]; exact p.window.at_ (by omega)
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    have hE : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
      rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega
    rw [hE]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have wfAll := stdoutWrites_facts_pw p hFile hd1 (by omega) hRsp
  have prefLoad : ∀ {x : Ptr} {bits : Nat}, x.toNat + bits / 8 ≤ Memory.userLimit →
      ((x.toNat + bits / 8 ≤ 0x419000 ∧ NumDisjoint (x, bits / 8) (stdout + 72, 8) ∧
        NumDisjoint (x, bits / 8) (stdout + 144, 4)) ∨ a.caller.rsp.toNat ≤ x.toNat) →
      memLoad inner.mem x bits = memLoad a.caller.mem x bits := by
    intro x bits hLowX hCase
    apply pref.load x bits hLowX
    intro w hw
    unfold StdoutWrite.writes at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [hFile]
      apply p.window.injective.apart hLowX (by decide)
      rcases hCase with ⟨_, h72, _⟩ | hGe
      · exact h72
      · have : (stdout + 72).toNat + 8 ≤ 0x419000 := by decide
        exact .inr (by dsimp only; omega)
    · apply p.window.injective.apart hLowX (by dsimp only; omega)
      rcases hCase with ⟨hLoX, _, _⟩ | hGe
      · exact .inl (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
    · rw [hFile]
      apply p.window.injective.apart hLowX (by decide)
      rcases hCase with ⟨_, _, h144⟩ | hGe
      · exact h144
      · have : (stdout + 144).toNat + 4 ≤ 0x419000 := by decide
        exact .inr (by dsimp only; omega)
    · apply p.window.injective.apart hLowX (by dsimp only; omega)
      rcases hCase with ⟨hLoX, _, _⟩ | hGe
      · exact .inl (by dsimp only; omega)
      · exact .inr (by dsimp only; omega)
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
    rw [child.memory]; exact spChild.trans (phMem.1.trans (hExp1.memory.1.trans spInst))
  have curInner : inner.mem.current = some a.launch.tid := by
    rw [child.memory]; obtain ⟨_, eq⟩ := chFr.eq; rw [eq]
    exact io.resumed.current.trans io.current
  have pfInner : PipeFrame a.launch { a.launch.initial with external := inner.mem } := by
    rw [child.memory]
    exact pipeFrame_of_kept_pw (pipeFrame_afterPhase_pw phases (pipeFrame_afterTimers_pw hExp1
      (pipeFrame_of_kept_pw stdio.pipes instFr))) chFr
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
    memByte_eq_of_memLoad8_pw (pref.load x 8 (by change x.toNat + 1 ≤ _; omega) hap)
  have o40 : field inner.mem stdout 40 64 = field a.caller.mem stdout 40 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have o56 : field inner.mem stdout 56 64 = field a.caller.mem stdout 56 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have e40 : field inner.mem stderr 40 64 = field a.caller.mem stderr 40 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have e56 : field inner.mem stderr 56 64 = field a.caller.mem stderr 56 64 :=
    prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
  have pendEq : Musl.Stdio.pending inner.mem stdout = Musl.Stdio.pending a.caller.mem stdout := by
    unfold Musl.Stdio.pending; rw [o40, o56]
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
      have vPrior := (memLoad_afterTimers_pw hExp1 _ _).trans vInst
      have vM := (Musl.memLoad_of_memory phMem.1 phMem.2 _ _).trans vPrior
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
    refine ⟨rep.nonnull, rdIn rep.readable, wrIn rep.writable,
      (keepField 120 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.descriptor,
      (keepField 168 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.getlnUnused,
      (keepField 140 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.lock,
      (fun h => by cases h),
      by rw [keepField 0 32 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.flags,
      ⟨(keepField 24 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.1,
       (keepField 80 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.2.1,
       (keepField 64 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.callbacks.2.2.1,
       .inr eq72⟩,
      (keepField 88 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.buf,
      (keepField 96 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)).trans rep.size,
      rep.bufLow, rdIn rep.bufRead, wrIn rep.bufWrite,
      by rw [keepField 8 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide),
             keepField 16 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.readBounds,
      by rw [o56, o40, keepField 32 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.writeBounds,
      fun h => (h rfl).elim,
      fun _ => by rw [keepField 8 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide),
                      keepField 16 64 (by decide) (by unfold NumDisjoint; decide) (by unfold NumDisjoint; decide)]; exact rep.noPendingRead (.inl rfl)⟩
  have inputFn : ∀ remaining, PipeInputWindow a.launch { a.launch.initial with external := a.caller.mem } remaining →
      PipeInputWindow a.launch { a.launch.initial with external := inner.mem } remaining := fun rem inp =>
    pipeInputWindow_of_writes_pw p stdio.staticIn inp spInner
      (by simp only [KernelData.pipe?, pref.pipes]) (fun w hw => (wfAll w hw).1) prefBytes
  have stdinInner : StdinWindow a.launch { a.launch.initial with external := inner.mem } := by
    obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, inputFn ((Spec.Llama2c.stdin a.launch.sys a.launch.user).drop n) hn⟩
  have stdioInner : PipeStdioInv a.launch (FileHeap.owns H) [] { a.launch.initial with external := inner.mem } :=
    stdioInv_of_stdout_update stdio p spInner pfInner outRepInner stdinInner
      (by rw [spentInner]; exact stdio.budget) (fun w hw => (wfAll w hw).1) prefBytes
  have innerFs : word inner.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst child.abi.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have sbkInner : StdoutBytesKept entry a.caller.rsp a.caller.mem inner.mem :=
    StdoutBytesKept.of_bytes p prefBytes
      (fun w hw => by rcases (wfAll w hw).2.1 with hS | hO; exact .inl hS; exact .inr (.inl hO)) (by omega)
  have chunkFn : ∀ {src : Ptr} {len : Nat}, PieceSrcAway entry a.caller.rsp src len →
      WriteRequest.chunk inner.mem ⟨src.toNat, len⟩ = WriteRequest.chunk a.caller.mem ⟨src.toNat, len⟩ := by
    intro src len hAway
    apply List.ext_getElem
    · simp [WriteRequest.chunk]
    · intro i hi1 _
      simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
      apply UInt8.eq_of_toBitVec_eq
      exact memLoad8_eq_of_memByte_eq (hAway.bytes_kept sbkInner i hi1)
  exact ⟨pInner, stdioInner, spentInner, curInner, spInner, child.stack.trans spillEq, innerFs,
    inputFn, prefBytes, prefLoad, chunkFn, sbkInner, pendEq⟩

/-- Build `FirstProbe.Room` for a first-use `__stdout_write` call below `Alloc.sp`
    whose source satisfies `PieceSrcAway`. -/
theorem ChatPersistent.firstProbeRoomAway {l entry H c sp}
    (p : ChatPersistent l entry c.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := c.mem })
    (cur : c.mem.current = some l.tid)
    (hSp : c.mem.currentSpace? = some sp)
    (hFile : word c.args 7 = stdout) (hFs : word c.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 176 ≤ 32712)
    (hRsp : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hRet : c.Returnable)
    (hSrcRead : Readable c.mem (word c.args 6) (word c.args 2).toNat)
    (hSrcAway : PieceSrcAway entry c.rsp (word c.args 6) (word c.args 2).toNat)
    (hCount : (word c.args 2).toNat ≤ 3072)
    (hBudget : Loop.pipeSpent l c.mem + (word c.args 2).toNat ≤ Spec.Llama2c.outMax) :
    FirstProbe.Room ⟨c, l, sp, c.mem⟩ := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have rspNat : c.rsp.toNat = (mainBase entry + 968).toNat - d := by rw [hRsp]; exact p.window.at_ (by omega)
  have spillEq : c.rsp - 32 = (mainBase entry + 968) - BitVec.ofNat 64 (d + 32) := by
    change c.rsp - BitVec.ofNat 64 32 = _; rw [hRsp, bv_sub_sub_pw]
  have sp32Nat : (c.rsp - 32).toNat = (mainBase entry + 968).toNat - (d + 32) := by
    rw [spillEq]; exact p.window.at_ (by omega)
  obtain ⟨_, htim⟩ := p.timers
  have hSpillW : Writable Img.code c.mem (c.rsp - 32) 8 := by
    rw [spillEq]; exact p.window.writeAt (by omega) (by omega)
  have wfAll := stdoutWrites_facts_pw p hFile hd1 (by omega) hRsp
  have hApart : ∀ r ∈ StdoutWrite.writes c, Apart c.mem c.rsp 8 r.1 r.2 := by
    intro r hr
    apply p.window.injective.apart (by omega) (wfAll r hr).2.2
    rcases (wfAll r hr).2.1 with ⟨_, hHiR⟩ | hO
    · exact .inr (by dsimp only; omega)
    · have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      have := hO.2; dsimp only at this; exact .inr (by dsimp only; omega)
  refine ⟨hFile.symm ▸ stdio.staticOut, hFile.symm ▸ p.stdoutAccess stdio.staticOut,
    p.firstProbeKernel stdio cur, ⟨.refl _, htim.quiet⟩, hRet, hSpillW, hApart, ?_⟩
  intro before m io inner child
  have pref := io.prefix child
  obtain ⟨pInner, stdioInner, spentInner, curInner, spInner, rspInner, innerFs, _, _, _, _, _, _⟩ :=
    firstProbePrefix_state (a := ⟨c, l, sp, c.mem⟩) p stdio hFile hFs hd1 hd2 hRsp io child
  have innerRet : inner.ret = 0x40f15a := by
    unfold Call.ret
    rw [child.stack, child.memory]
    obtain ⟨prior, hExp1, hPh1⟩ := io.entered
    have phMem := (hPh1.trans io.resumed).memory (hPh1.current.symm.trans io.current)
    have viewM : Memory.space m = Memory.space c.mem :=
      (congrArg (·.getD {}) (phMem.1.trans hExp1.memory.1)).trans (StdoutWrite.installedFrame c).space
    have hSpillM : Writable Img.code m (c.rsp - 32) 8 :=
      ⟨hSpillW.1, Accessible.of_space' viewM hSpillW.2.1, fun x hx => Apart.of_space' viewM (hSpillW.2.2 x hx)⟩
    have flagFr : KeptBytes m (StdoutWrite.lineMode c LinuxUser.Syscalls.Errno.ENOTTY.result m) [(word c.args 7 + 144, 4)] := by
      unfold StdoutWrite.lineMode; split
      · exact KeptBytes.refl _ _
      · exact KeptBytes.store ..
    exact memLoad_memStore_kernel Img.code _ (c.rsp - 32) (by decide) (by decide) (0x40f15a : Ptr) (flagFr.writable hSpillM)
  have spInNat : inner.rsp.toNat = (mainBase entry + 968).toNat - (d + 32) := by
    rw [rspInner]; exact p.window.at_ (by omega)
  have hEntry := pInner.writerEntryAway stdioInner curInner (spInner.trans hSp)
    (child.file.trans hFile) innerFs (d := d + 32) (by omega) (by omega) rspInner
    (by rw [innerRet]; decide)
    (by rw [child.source, child.count]; exact ⟨hSrcRead.1, Accessible.of_space' pref.space hSrcRead.2⟩)
    (by rw [child.source, child.count]; exact hSrcAway.mono_rsp (by omega))
    (by rw [child.count]; exact hCount)
    (by rw [spentInner, child.count]; exact hBudget)
  refine ⟨hEntry, ?_⟩
  intro r hr
  have wIn : Llama2c.Calls.Window inner.mem inner.rsp 144 8 :=
    rspInner ▸ subWindow_pw pInner.window (k := d + 32) (b := 144) (a := 8) (by omega) (by omega)
  have rBound : r.1.toNat + r.2 ≤ c.rsp.toNat := by
    unfold WriteRequest.footprint at hr
    rcases List.mem_append.mp hr with h1 | hFileR
    · rcases List.mem_append.mp h1 with hSpill | hErr
      · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpill
        simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpill
        obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSpill
        have hb : 1 ≤ i.val := by rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
        have ilt := i.isLt
        have sNat : (StackWords.slot inner i).toNat = inner.rsp.toNat - 8 * i.val := wIn.at_ (by omega)
        dsimp only; omega
      · unfold WriteRequest.errnoRanges at hErr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
        have a112 : (WriteRequest.linkSlot inner).toNat = inner.rsp.toNat - 112 := by
          have hEq : WriteRequest.linkSlot inner = inner.rsp - BitVec.ofNat 64 112 := by
            unfold WriteRequest.linkSlot; bv_omega
          rw [hEq]; exact wIn.at_ (k := 112) (by decide)
        have a128 : (WriteRequest.linkSlot inner - 16).toNat = inner.rsp.toNat - 128 := by
          have hEq : WriteRequest.linkSlot inner - 16 = inner.rsp - BitVec.ofNat 64 128 := by
            unfold WriteRequest.linkSlot; bv_omega
          rw [hEq]; exact wIn.at_ (k := 128) (by decide)
        have a144 : (WriteRequest.linkSlot inner - 32).toNat = inner.rsp.toNat - 144 := by
          have hEq : WriteRequest.linkSlot inner - 32 = inner.rsp - BitVec.ofNat 64 144 := by
            unfold WriteRequest.linkSlot; bv_omega
          rw [hEq]; exact wIn.at_ (k := 144) (by decide)
        rcases hErr with rfl | rfl | rfl | rfl
        · dsimp only; omega
        · dsimp only; omega
        · dsimp only; omega
        · have errnoEq : Musl.errnoSlot (WriteRequest.prepared inner) (word inner.args 53) = 0x4180ac := by
            have prepFr := WriteRequest.frame inner
            have selfEq : memLoad (WriteRequest.prepared inner) 0x418078 64 = 0x418078 := by
              have eqL : memLoad (WriteRequest.prepared inner) 0x418078 64 = memLoad inner.mem 0x418078 64 := by
                apply prepFr.load_disj pInner.window.injective (by decide)
                intro u hu
                unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
                simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
                obtain ⟨⟨i, _⟩, hi, rfl⟩ := hu
                have hb : 1 ≤ i.val := by rcases hi with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
                have ilt := i.isLt
                have sNat : (StackWords.slot inner i).toNat = inner.rsp.toNat - 8 * i.val := wIn.at_ (by omega)
                have : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
                exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
              exact eqL.trans pInner.errno.2.1
            unfold Musl.errnoSlot; rw [innerFs, selfEq]; decide
          rw [errnoEq]
          have : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
          dsimp only; omega
    · obtain rfl := List.mem_singleton.mp hFileR
      rw [WriteRequest.file, child.file.trans hFile]
      have : stdout.toNat + 232 ≤ 0x419000 := by decide
      dsimp only; omega
  have hCLim : c.rsp.toNat + 8 ≤ Memory.userLimit := by omega
  exact pInner.window.injective.apart hCLim (Nat.le_trans rBound (by omega)) (.inr (by change r.1.toNat + r.2 ≤ c.rsp.toNat; exact rBound))

/-- State transport across first-use `__stdout_write` (`FirstProbe.spec.post`)
    for any source satisfying `PieceSrcAway`. -/
theorem stdoutFirstProbe_state_away {entry H} {a : FirstProbe.Context} {o rs remaining}
    (p : ChatPersistent a.launch entry a.caller.mem)
    (stdio : PipeStdioInv a.launch (FileHeap.owns H) [] { a.launch.initial with external := a.caller.mem })
    (input : PipeInputWindow a.launch { a.launch.initial with external := a.caller.mem } remaining)
    (hFile : word a.caller.args 7 = stdout) (hFs : word a.caller.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 176 ≤ 32712)
    (hRsp : a.caller.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hSrcAway : PieceSrcAway entry a.caller.rsp (word a.caller.args 6) (word a.caller.args 2).toNat)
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
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have rspNat : a.caller.rsp.toNat = (mainBase entry + 968).toNat - d := by rw [hRsp]; exact p.window.at_ (by omega)
  obtain ⟨pInner, stdioInner, spentInner, _, _, rspInner, innerFs, inputFn, _, prefLoad, chunkFn, sbkInner, pendEq⟩ :=
    firstProbePrefix_state p stdio hFile hFs hd1 hd2 hRsp io child
  have inputInner := inputFn remaining input
  have bcEq : WriteRequest.byteCount inner = WriteRequest.byteCount a.caller := by
    have b1 := WriteRequest.bufferedCount (c := inner) (k := .stdout) (by rw [WriteRequest.file, child.file.trans hFile]; exact stdioInner.staticOut)
    have b2 := WriteRequest.bufferedCount (c := a.caller) (k := .stdout) (by rw [WriteRequest.file, hFile]; exact stdio.staticOut)
    rw [WriteRequest.file, child.file.trans hFile] at b1
    rw [WriteRequest.file, hFile] at b2
    unfold WriteRequest.byteCount WriteRequest.count
    rw [b1, b2, pendEq, child.count]
  have hInnerBudget : Loop.pipeSpent a.launch inner.mem + (WriteRequest.count inner).toNat ≤ Spec.Llama2c.outMax := by
    unfold WriteRequest.count; rw [spentInner, child.count]; exact hBudget
  obtain ⟨_, stdioMid, inputMid, spentMid, succMid, _, sbkMid0⟩ :=
    stdoutPipeWrite_state pInner stdioInner inputInner (child.file.trans hFile) innerFs
      (d := d + 32) (by omega) (by omega) rspInner
      (bcEq.symm ▸ hPos) (bcEq.symm ▸ hSmall) hInnerBudget (hInnerScratch before m io inner child) wPost
  have stdioO := Loop.stdioAfterTimers stdioMid lastExp
  have inputO := Guide.windowAfterTimers lastExp inputMid
  have spentO : Loop.pipeSpent a.launch o.store ≤ Loop.pipeSpent a.launch a.caller.mem + (word a.caller.args 2).toNat := by
    rw [Guide.spentAfterTimers _ lastExp]
    unfold WriteRequest.count at spentMid
    rw [spentInner, child.count] at spentMid
    exact spentMid
  have chunkEq : WriteRequest.chunk inner.mem ⟨(word inner.args 6).toNat, (word inner.args 2).toNat⟩ =
      WriteRequest.chunk a.caller.mem ⟨(word a.caller.args 6).toNat, (word a.caller.args 2).toNat⟩ := by
    rw [child.source, child.count]; exact chunkFn hSrcAway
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
    have o56 : field inner.mem stdout 56 64 = field a.caller.mem stdout 56 64 :=
      prefLoad (by decide) (.inl ⟨by decide, by unfold NumDisjoint; decide, by unfold NumDisjoint; decide⟩)
    rw [pbEq, pendEq, o56]
    apply congrArg (Spec.Llama2c.pipeBytes { a.launch.initial with external := a.caller.mem } a.launch.ports.sink ++ ·)
    apply List.ext_getElem
    · simp [WriteRequest.chunk]
    · intro i hi1 _
      simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
      apply UInt8.toBitVec_inj.mp
      rcases stdio.staticOut.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · dsimp only at hb0 hp0
        unfold Musl.Stdio.pending at hi1; rw [hb0, hp0] at hi1; simp at hi1
      · dsimp only at wb1 wb2 wb3 wb4
        have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
        have hCap : FileKind.stdout.capacity = 1024 := rfl
        rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
        have hULim : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
        have hBasePend : (field a.caller.mem stdout 56 64).toNat + Musl.Stdio.pending a.caller.mem stdout ≤ Memory.userLimit := by
          unfold Musl.Stdio.pending; omega
        have aEq := toNat_add_ofNat hBasePend hi1
        unfold Musl.Stdio.pending at hi1
        have hOut72 : (stdout + 72).toNat + 8 ≤ 0x417c08 := by decide
        have hOut144 : (stdout + 144).toNat + 4 ≤ 0x417c08 := by decide
        have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
        exact prefLoad (by change _ + 1 ≤ _; omega)
          (.inl ⟨by change _ + 1 ≤ _; omega, .inr (by dsimp only; omega), .inr (by dsimp only; omega)⟩)
  have expQuiet : SuccessfulBytes (formatterSink a.launch) stdout [] mid.store o.store := by
    intro hClearO
    have flEq := memLoad_afterTimers_pw lastExp stdout 32
    refine ⟨by unfold clearFile at hClearO ⊢; rwa [← flEq], ?_⟩
    change pipeContents a.launch stdout o.store = pipeContents a.launch stdout mid.store ++ []
    rw [List.append_nil]; unfold pipeContents
    have pbEq : Spec.Llama2c.pipeBytes { a.launch.initial with external := o.store } a.launch.ports.sink =
        Spec.Llama2c.pipeBytes { a.launch.initial with external := mid.store } a.launch.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipes_afterTimers_pw lastExp]
    have e40 : field o.store stdout 40 64 = field mid.store stdout 40 64 := memLoad_afterTimers_pw lastExp (stdout + 40) 64
    have e56 : field o.store stdout 56 64 = field mid.store stdout 56 64 := memLoad_afterTimers_pw lastExp (stdout + 56) 64
    have pEq : Musl.Stdio.pending o.store stdout = Musl.Stdio.pending mid.store stdout := by
      unfold Musl.Stdio.pending; rw [e40, e56]
    rw [pbEq, pEq, e56]
    apply congrArg (Spec.Llama2c.pipeBytes { a.launch.initial with external := mid.store } a.launch.ports.sink ++ ·)
    apply List.ext_getElem
    · simp [WriteRequest.chunk]
    · intro i _ _
      simp only [WriteRequest.chunk, List.getElem_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      apply UInt8.eq_of_toBitVec_eq
      exact memLoad8_eq_of_memByte_eq (memByte_afterTimers_pw lastExp _)
  have succO : SuccessfulBytes (formatterSink a.launch) stdout
      (WriteRequest.chunk a.caller.mem ⟨(word a.caller.args 6).toNat, (word a.caller.args 2).toNat⟩)
      a.caller.mem o.store := by
    have h1 := prefQuiet.append (chunkEq ▸ succMid)
    have h2 := h1.append expQuiet
    simpa using h2
  have spInNat : inner.rsp.toNat = (mainBase entry + 968).toNat - (d + 32) := by
    rw [rspInner]; exact p.window.at_ (by omega)
  have sbkO : StdoutBytesKept entry a.caller.rsp a.caller.mem o.store :=
    (sbkInner.trans (sbkMid0.mono (by omega))).trans (fun x _ _ _ _ _ => memByte_afterTimers_pw lastExp x)
  have aboveO : ∀ x : Ptr, a.caller.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o.store x = memByte a.caller.mem x :=
    sbkO.above p (by omega)
  exact ⟨pO, stdioO, inputO, spentO, succO, aboveO, sbkO⟩

/-! ### Reset buffer facts after full `pipeWriteSpec` / `FirstProbe` return -/

/-- A full (non-zero) return from `pipeWriteSpec` leaves `stdout` reset to its
    empty 1024-byte buffer (`wpos = wbase = 0x417c08`, `wend = 0x417c08 + 1024`). -/
private theorem pipeWrite_reset_of_full {l entry c sp o rs}
    (p : ChatPersistent l entry c.mem)
    (repC : FileRep c.mem stdout .stdout)
    (repO : FileRep o.store stdout .stdout)
    (hFile : word c.args 7 = stdout)
    (hPost : PipeWrite.pipeWriteSpec.post ⟨c, 1, l.ports.sink, sp, l.tid⟩ o rs)
    (hNz : word o.values 0 ≠ 0) :
    field o.store stdout 40 64 = 0x417c08 ∧
    field o.store stdout 56 64 = 0x417c08 ∧
    field o.store stdout 32 64 = 0x417c08 + 1024 ∧
    Musl.Stdio.pending o.store stdout = 0 := by
  obtain ⟨_, _, _, _, resumed, v, mid, _, wPost, _, eqO, elapsed, _⟩ := hPost
  obtain ⟨mPre, frPre, _, _, hStore⟩ := wPost.returned.store
  have hNoErr : ¬ Musl.ErrorResult (word v 0) := by
    intro hErr
    have hRes := wPost.returned.result
    rw [ite_eq_left hErr] at hRes
    have hVal : word o.values 0 = word mid.values 0 := by rw [eqO]
    exact hNz (hVal.trans hRes)
  have hMidComp : mid.store = WriteRequest.completed c mPre := by
    rw [hStore, ite_eq_right hNoErr]
  obtain ⟨prior, hExpPre, hPhPre⟩ := wPost.entered
  have curPrior := hPhPre.current.symm.trans wPost.current
  have curKernel := wPost.effect.memory.1.trans wPost.current
  have mBefore := hPhPre.memory curPrior
  have mAfter := wPost.phase.memory curKernel
  have hEffSp : ∀ {k id bs rw n}, PipeWrite.Effect k id bs rw n → n.currentSpace? = k.currentSpace? := by
    intro k id bs rw n e; cases e <;> rfl
  have spPre : Memory.space mPre = Memory.space c.mem := by
    have h1 : Memory.space resumed = Memory.space (WriteRequest.prepared c) := by
      simp only [Memory.space, mAfter.1, hEffSp wPost.effect, mBefore.1, hExpPre.memory.1]
    exact frPre.space.trans (h1.trans (WriteRequest.frame c).space)
  have accPre : FileAccess mPre (WriteRequest.file c) := by
    unfold WriteRequest.file; rw [hFile]; exact WriteRequest.fileAccessOfSpace (p.stdoutAccess repC) spPre
  have cr := WriteRequest.completedReset accPre
  have h88 := WriteRequest.resetOther accPre (.inr hMidComp) 88 64 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))
  have h96 := WriteRequest.resetOther accPre (.inr hMidComp) 96 64 (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))
  unfold WriteRequest.file at cr h88 h96; rw [hFile] at cr h88 h96
  have e40 : field o.store stdout 40 64 = field mid.store stdout 40 64 := memLoad_afterTimers_pw elapsed (stdout + 40) 64
  have e56 : field o.store stdout 56 64 = field mid.store stdout 56 64 := memLoad_afterTimers_pw elapsed (stdout + 56) 64
  have e32 : field o.store stdout 32 64 = field mid.store stdout 32 64 := memLoad_afterTimers_pw elapsed (stdout + 32) 64
  have e88 : field o.store stdout 88 64 = field mid.store stdout 88 64 := memLoad_afterTimers_pw elapsed (stdout + 88) 64
  have e96 : field o.store stdout 96 64 = field mid.store stdout 96 64 := memLoad_afterTimers_pw elapsed (stdout + 96) 64
  have o88 : field o.store stdout 88 64 = 0x417c08 := by
    simpa [FileKind.buffer] using repO.buf
  have o96 : field o.store stdout 96 64 = 1024 := by
    simpa [FileKind.capacity, bufferBytes] using repO.size
  have f40 : field o.store stdout 40 64 = 0x417c08 := by
    rw [e40, hMidComp]; exact cr.pos.trans (h88.symm.trans (e88.symm.trans o88))
  have f56 : field o.store stdout 56 64 = 0x417c08 := by
    rw [e56, hMidComp]; exact cr.base.trans (h88.symm.trans (e88.symm.trans o88))
  have f32 : field o.store stdout 32 64 = 0x417c08 + 1024 := by
    rw [e32, hMidComp]
    have h1 := cr.end_.trans (by rw [← h96, ← h88, ← e96, ← e88, o96, o88])
    exact h1.trans (by decide)
  exact ⟨f40, f56, f32, by unfold Musl.Stdio.pending; rw [f40, f56, Nat.sub_self]⟩

private theorem firstProbe_reset_of_full {entry H} {a : FirstProbe.Context} {o rs}
    (p : ChatPersistent a.launch entry a.caller.mem)
    (stdio : PipeStdioInv a.launch (FileHeap.owns H) [] { a.launch.initial with external := a.caller.mem })
    (repO : FileRep o.store stdout .stdout)
    (hFile : word a.caller.args 7 = stdout) (hFs : word a.caller.args 53 = 0x418078)
    {d : Nat} (hd1 : 3352 ≤ d) (hd2 : d + 176 ≤ 32712)
    (hRsp : a.caller.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d)
    (hPost : FirstProbe.spec.post a o rs)
    (hNz : word o.values 0 ≠ 0) :
    field o.store stdout 40 64 = 0x417c08 ∧
    field o.store stdout 56 64 = 0x417c08 ∧
    field o.store stdout 32 64 = 0x417c08 + 1024 ∧
    Musl.Stdio.pending o.store stdout = 0 := by
  obtain ⟨_, _, before, m, inner, mid, _, _, _, _, io, child, wPost, hRax, lastExp, _, _⟩ := hPost
  obtain ⟨pInner, stdioInner, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    firstProbePrefix_state p stdio hFile hFs hd1 hd2 hRsp io child
  have repMid : FileRep mid.store stdout .stdout := by
    have rd {x n} (h : Readable o.store x n) : Readable mid.store x n :=
      ⟨h.1, Accessible.of_space' (by simp [Memory.space, lastExp.memory.1]) h.2⟩
    have wr {x n} (h : Writable Img.code o.store x n) : Writable Img.code mid.store x n :=
      ⟨h.1, Accessible.of_space' (by simp [Memory.space, lastExp.memory.1]) h.2.1,
       fun y hy => Apart.of_space' (by simp [Memory.space, lastExp.memory.1]) (h.2.2 y hy)⟩
    exact repO.words (rd repO.readable) (wr repO.writable) (rd repO.bufRead) (wr repO.bufWrite)
      (fun off bits _ => (memLoad_afterTimers_pw lastExp (stdout + BitVec.ofNat 64 off) bits).symm)
  obtain ⟨f40, f56, f32, hp⟩ :=
    pipeWrite_reset_of_full pInner stdioInner.staticOut repMid (child.file.trans hFile) wPost (hRax ▸ hNz)
  have e40 : field o.store stdout 40 64 = field mid.store stdout 40 64 := memLoad_afterTimers_pw lastExp (stdout + 40) 64
  have e56 : field o.store stdout 56 64 = field mid.store stdout 56 64 := memLoad_afterTimers_pw lastExp (stdout + 56) 64
  have e32 : field o.store stdout 32 64 = field mid.store stdout 32 64 := memLoad_afterTimers_pw lastExp (stdout + 32) 64
  exact ⟨e40.trans f40, e56.trans f56, e32.trans f32,
    by unfold Musl.Stdio.pending; rw [e40.trans f40, e56.trans f56, Nat.sub_self]⟩

/-! ### `Fwritex.setup` state helper and `stdoutFwritexUseFull` -/

private theorem setup_stdout_facts_pw {l entry H d remaining}
    (p : ChatPersistent l entry d.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := d.mem })
    (input : PipeInputWindow l { l.initial with external := d.mem } remaining)
    (hFile : Fwritex.fp d = stdout)
    (hEntry : Fwritex.Entry d)
    {off : Nat} (hoff1 : 3352 ≤ off) (hoff2 : off + 48 ≤ 32712)
    (hRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 off) :
    ChatPersistent l entry (Fwritex.setup d) ∧
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Fwritex.setup d } ∧
    PipeInputWindow l { l.initial with external := Fwritex.setup d } remaining ∧
    Loop.pipeSpent l (Fwritex.setup d) = Loop.pipeSpent l d.mem ∧
    (Fwritex.setup d).current = d.mem.current ∧
    (Fwritex.setup d).currentSpace? = d.mem.currentSpace? ∧
    (Fwritex.setup d).fileSystem = d.mem.fileSystem ∧
    StdoutBytesKept entry d.rsp d.mem (Fwritex.setup d) ∧
    SuccessfulBytes (formatterSink l) stdout [] d.mem (Fwritex.setup d) ∧
    (Fwritex.limit d = 0 → field (Fwritex.setup d) stdout 40 64 = 0x417c08 ∧
      field (Fwritex.setup d) stdout 56 64 = 0x417c08 ∧
      field (Fwritex.setup d) stdout 32 64 = 0x417c08 + 1024) := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have rspNat : d.rsp.toNat = (mainBase entry + 968).toNat - off := by rw [hRsp]; exact p.window.at_ (by omega)
  have wWin : Llama2c.Calls.Window d.mem d.rsp 48 8 :=
    hRsp ▸ subWindow_pw p.window (k := off) (b := 48) (a := 8) (by omega) (by omega)
  have setupFr := Fwritex.setupFrame d
  obtain ⟨_, eqSetup⟩ := setupFr.eq
  have curSetup : (Fwritex.setup d).current = d.mem.current := by rw [eqSetup]
  have spSetup : (Fwritex.setup d).currentSpace? = d.mem.currentSpace? := by rw [eqSetup]; rfl
  have fsSetup : (Fwritex.setup d).fileSystem = d.mem.fileSystem := by rw [eqSetup]
  have pipesSetup : (Fwritex.setup d).pipes = d.mem.pipes := by rw [eqSetup]
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    have hE : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
      rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega
    rw [hE]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have hW : ∀ w ∈ Fwritex.setupWrites d,
      StdoutWriteRange w ∧ ChatLocalWrite entry w ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
      NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      w.1.toNat + w.2 ≤ d.rsp.toNat := by
    intro w hw
    rcases List.mem_append.mp hw with hSp | hMo
    · unfold Fwritex.spills StackWords.ranges at hSp
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSp
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSp
      have hk1 : 1 ≤ k.val := by rcases hk with h | h | h | h | h <;> cases h <;> decide
      have ilt := k.isLt
      have sEq : StackWords.slot d k = (mainBase entry + 968) - BitVec.ofNat 64 (off + 8 * k.val) := by
        unfold StackWords.slot; rw [hRsp, bv_sub_sub_pw]
      have bf := p.belowChatSp_facts (w := (StackWords.slot d k, 8)) (k := off + 8 * k.val)
        (by omega) (by omega) (by dsimp only; omega) sEq
      have sNat : (StackWords.slot d k).toNat = d.rsp.toNat - 8 * k.val := wWin.at_ (by omega)
      exact ⟨.inl ⟨bf.2.2.2.1, bf.2.2.2.2⟩, bf.1, bf.2.1, bf.2.2.1, by dsimp only; omega⟩
    · by_cases hz : Fwritex.limit d = 0
      · rw [ite_eq_left hz] at hMo
        simp only [Fwritex.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hMo
        rcases hMo with rfl | hOut
        · have sEq : Fwritex.childSlot d = (mainBase entry + 968) - BitVec.ofNat 64 (off + 48) := by
            unfold Fwritex.childSlot StackWords.slot; rw [hRsp, bv_sub_sub_pw]; rfl
          have bf := p.belowChatSp_facts (w := (Fwritex.childSlot d, 8)) (k := off + 48)
            (by omega) (by omega) (by dsimp only; omega) sEq
          have sNat : (Fwritex.childSlot d).toNat = d.rsp.toNat - 48 := wWin.at_ (k := 48) (by decide)
          exact ⟨.inl ⟨bf.2.2.2.1, bf.2.2.2.2⟩, bf.1, bf.2.1, bf.2.2.1, by dsimp only; omega⟩
        · have hOutSub : Within w (stdout, Musl.Stdio.fileBytes) := by
            rcases hOut with rfl | rfl | rfl | rfl | rfl <;> (rw [hFile]; unfold Within; decide)
          have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
          have hW2 := hOutSub.2; dsimp only at hW2
          exact ⟨.inr (.inl hOutSub), .inr (.inr (.inl hOutSub)),
            NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hOutSub (by unfold NumDisjoint; decide),
            .inr (by dsimp only; omega), by omega⟩
      · rw [ite_eq_right hz] at hMo; cases hMo
  have rep := stdio.staticOut
  have hSetupRep : FileRep (Fwritex.setup d) stdout .stdout ∧
      Musl.Stdio.pending (Fwritex.setup d) stdout = Musl.Stdio.pending d.mem stdout ∧
      memLoad (Fwritex.setup d) stdout 32 = memLoad d.mem stdout 32 ∧
      (Fwritex.limit d = 0 → field (Fwritex.setup d) stdout 40 64 = 0x417c08 ∧
        field (Fwritex.setup d) stdout 56 64 = 0x417c08 ∧
        field (Fwritex.setup d) stdout 32 64 = 0x417c08 + 1024) := by
    have pushRep : FileRep (Fwritex.pushed d) stdout .stdout :=
      rep.words ((Fwritex.pushFrame d).readable rep.readable) ((Fwritex.pushFrame d).writable rep.writable)
        ((Fwritex.pushFrame d).readable rep.bufRead) ((Fwritex.pushFrame d).writable rep.bufWrite)
        (fun offW bitsW hm => by simpa [hFile] using Fwritex.pushedField hEntry offW bitsW (repWordsFit _ hm).1 (repWordsFit _ hm).2)
    have pushPend : Musl.Stdio.pending (Fwritex.pushed d) stdout = Musl.Stdio.pending d.mem stdout := by
      unfold Musl.Stdio.pending
      rw [show field (Fwritex.pushed d) stdout 40 64 = field d.mem stdout 40 64 by
            simpa [hFile] using Fwritex.pushedField hEntry 40 64 (by decide) (by decide),
          show field (Fwritex.pushed d) stdout 56 64 = field d.mem stdout 56 64 by
            simpa [hFile] using Fwritex.pushedField hEntry 56 64 (by decide) (by decide)]
    have pushFlag : memLoad (Fwritex.pushed d) stdout 32 = memLoad d.mem stdout 32 := by
      simpa [field, hFile] using Fwritex.pushedField hEntry 0 32 (by decide) (by decide)
    by_cases hz : Fwritex.limit d = 0
    · have plFr : KeptBytes (Fwritex.pushed d) (Fwritex.modeLink d (Fwritex.pushed d)) [(Fwritex.childSlot d, 8)] :=
        KeptBytes.store ..
      have pFr := Fwritex.pushFrame d
      have acc0 := hFile ▸ hEntry.file
      have plField (offW bitsW : Nat) (hpos : 0 < bitsW / 8) (hhi : offW + bitsW / 8 ≤ Musl.Stdio.fileBytes) :
          field (Fwritex.modeLink d (Fwritex.pushed d)) stdout offW bitsW = field (Fwritex.pushed d) stdout offW bitsW := by
        apply plFr.load ((WriteRequest.fileAccessOfSpace acc0 pFr.space).readAt offW _ hhi hpos).1
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        have ap := Apart.of_space' pFr.space (hFile ▸ hEntry.apart 6)
        exact ((WriteRequest.fileAccessOfSpace acc0 pFr.space).apartFrame ap offW _ hhi hpos).symm
      have plRep : FileRep (Fwritex.modeLink d (Fwritex.pushed d)) stdout .stdout :=
        pushRep.words (plFr.readable pushRep.readable) (plFr.writable pushRep.writable)
          (plFr.readable pushRep.bufRead) (plFr.writable pushRep.bufWrite)
          (fun offW bitsW hm => plField offW bitsW (repWordsFit _ hm).1 (repWordsFit _ hm).2)
      have accPl : FileAccess (Fwritex.modeLink d (Fwritex.pushed d)) stdout :=
        WriteRequest.fileAccessOfSpace acc0 (pFr.trans plFr).space
      have allowed : Towrite.denied (memLoad (Fwritex.pushed d) (Fwritex.fp d) 32) = false := by
        rw [hFile]; exact Fwritex.outputAllowed pushRep (.inl rfl)
      have eqSetup : Fwritex.setup d = Towrite.win (Fwritex.modeLink d (Fwritex.pushed d)) stdout := by
        unfold Fwritex.setup; rw [ite_eq_left hz]
        unfold Fwritex.modeMem; rw [ite_eq_right (by rw [allowed]; decide)]
        unfold Fwritex.opened Fwritex.marked Towrite.win; rw [hFile]
      have tw := Towrite.enabledRep accPl plRep
      let mm := Towrite.markMode (Fwritex.modeLink d (Fwritex.pushed d)) stdout
      have accMark : FileAccess mm stdout :=
        WriteRequest.fileAccessOfSpace accPl (Towrite.markFrame _ stdout).space
      have repMark : FileRep mm stdout .stdout := Towrite.markedRep accPl plRep
      have clearFr := KeptBytes.store mm (stdout + 8) (0 : BitVec 128)
      have tf : WriteRequest.Reset (Towrite.asWriter mm stdout) stdout (field mm stdout 88 64)
          (field mm stdout 96 64 + field mm stdout 88 64) :=
        WriteRequest.resetWindow (WriteRequest.fileAccessOfSpace accMark clearFr.space) _ _
      have flPl : memLoad (Fwritex.modeLink d (Fwritex.pushed d)) stdout 32 = memLoad d.mem stdout 32 := by
        have := plField 0 32 (by decide) (by decide)
        simpa [field] using this.trans pushFlag
      have flTw : memLoad (Towrite.win (Fwritex.modeLink d (Fwritex.pushed d)) stdout) stdout 32 =
          memLoad (Fwritex.modeLink d (Fwritex.pushed d)) stdout 32 := by
        have fr := Towrite.frame (Fwritex.modeLink d (Fwritex.pushed d)) stdout
        apply fr.load (by simpa only [BitVec.add_zero] using (accPl.readAt 0 4 (by decide) (by decide)).1)
        intro w hw
        simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · have h := accPl.apartAt 0 4 136 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
        · have h := accPl.apartAt 0 4 8 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
        · have h := accPl.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
        · have h := accPl.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
      have hPend0 : Musl.Stdio.pending d.mem stdout = 0 := by
        have hLim : field d.mem stdout 32 64 = 0 := by simpa [Fwritex.limit, hFile] using hz
        rcases rep.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, _⟩
        · unfold Musl.Stdio.pending; rw [hb0, hp0]; simp
        · rw [hLim] at wb3
          have hZ0 : (0 : BitVec 64).toNat = 0 := rfl
          rw [hZ0] at wb3
          have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
          rw [hBuf] at wb1
          omega
      rw [eqSetup]
      refine ⟨tw.1, tw.2.trans hPend0.symm, flTw.trans flPl, fun _ => ⟨?_, ?_, ?_⟩⟩
      · change field (Towrite.asWriter mm stdout) stdout 40 64 = 0x417c08
        rw [tf.pos, repMark.buf]; unfold FileKind.buffer; decide
      · change field (Towrite.asWriter mm stdout) stdout 56 64 = 0x417c08
        rw [tf.base, repMark.buf]; unfold FileKind.buffer; decide
      · change field (Towrite.asWriter mm stdout) stdout 32 64 = 0x417c08 + 1024
        rw [tf.end_, repMark.size, repMark.buf]; unfold FileKind.buffer FileKind.capacity; decide
    · have hEq : Fwritex.setup d = Fwritex.pushed d := by unfold Fwritex.setup; rw [ite_eq_right hz]
      rw [hEq]
      exact ⟨pushRep, pushPend, pushFlag, fun h => (hz h).elim⟩
  have hSetupRep0 := hSetupRep.1
  have hSetupPend := hSetupRep.2.1
  have hSetupFlag := hSetupRep.2.2.1
  have hSetupZero := hSetupRep.2.2.2
  have pSetup : ChatPersistent l entry (Fwritex.setup d) :=
    p.afterLocalWrites setupFr (fun w hw => (hW w hw).2.1) (fun w hw => (hW w hw).2.2.1) (fun w hw => (hW w hw).2.2.2.1)
  have inputSetup : PipeInputWindow l { l.initial with external := Fwritex.setup d } remaining :=
    pipeInputWindow_of_writes_pw p stdio.staticIn input spSetup
      (by simp only [KernelData.pipe?, pipesSetup]) (fun w hw => (hW w hw).1) setupFr.bytes
  have spentSetup : Loop.pipeSpent l (Fwritex.setup d) = Loop.pipeSpent l d.mem := by
    have errDisj : ∀ off ∈ [40, 56], field (Fwritex.setup d) stderr off 64 = field d.mem stderr off 64 := by
      intro off ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
      have hSub : Within (stderr + BitVec.ofNat 64 off, 8) (stderr, Musl.Stdio.fileBytes) := by
        rcases ho with rfl | rfl <;> (unfold Within; decide)
      apply setupFr.load (Nat.le_trans hLo (by decide))
      intro w hw
      rcases (hW w hw).1 with hSt | hO | hB | hE
      · exact p.window.injective.apart (Nat.le_trans hLo (by decide)) hSt.2 (.inl (by dsimp only; omega))
      · exact p.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hO.2 (by decide))
          (NumDisjoint.within hSub hO (by unfold NumDisjoint; decide))
      · exact p.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hB.2 (by decide))
          (NumDisjoint.within hSub hB (by unfold NumDisjoint; decide))
      · exact p.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hE.2 (by decide))
          (NumDisjoint.within hSub hE (by unfold NumDisjoint; decide))
    have errEq : Musl.Stdio.pending (Fwritex.setup d) stderr = Musl.Stdio.pending d.mem stderr := by
      unfold Musl.Stdio.pending; rw [errDisj 40 (by decide), errDisj 56 (by decide)]
    change (Spec.Llama2c.pipeBytes { l.initial with external := Fwritex.setup d } l.ports.sink).length +
      Musl.Stdio.pending (Fwritex.setup d) stdout + Musl.Stdio.pending (Fwritex.setup d) stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := d.mem } l.ports.sink).length +
      Musl.Stdio.pending d.mem stdout + Musl.Stdio.pending d.mem stderr
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesSetup, hSetupPend, errEq]
  have stdinSetup : StdinWindow l { l.initial with external := Fwritex.setup d } := by
    obtain ⟨n, hn⟩ := stdio.input
    exact ⟨n, pipeInputWindow_of_writes_pw p stdio.staticIn hn spSetup
      (by simp only [KernelData.pipe?, pipesSetup]) (fun w hw => (hW w hw).1) setupFr.bytes⟩
  have stdioSetup : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Fwritex.setup d } :=
    stdioInv_of_stdout_update stdio p spSetup (pipeFrame_of_kept_pw stdio.pipes setupFr)
      hSetupRep0 stdinSetup (by rw [spentSetup]; exact stdio.budget)
      (fun w hw => (hW w hw).1) setupFr.bytes
  have sbkSetup : StdoutBytesKept entry d.rsp d.mem (Fwritex.setup d) :=
    StdoutBytesKept.of_bytes p setupFr.bytes
      (fun w hw => StdoutBytesKept.of_local_stdout (hW w hw).2.1 (hW w hw).1 (hW w hw).2.2.2.2) (by omega)
  have setupQuiet : SuccessfulBytes (formatterSink l) stdout [] d.mem (Fwritex.setup d) := by
    intro hClearS
    refine ⟨by unfold clearFile at hClearS ⊢; rwa [hSetupFlag] at hClearS, ?_⟩
    change pipeContents l stdout (Fwritex.setup d) = pipeContents l stdout d.mem ++ []
    rw [List.append_nil]; unfold pipeContents
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := Fwritex.setup d } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := d.mem } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesSetup]
    rw [pbEq, hSetupPend]
    apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := d.mem } l.ports.sink ++ ·)
    by_cases hz : Fwritex.limit d = 0
    · have hp0 : Musl.Stdio.pending d.mem stdout = 0 := by
        have := hSetupZero hz
        have h1 : Musl.Stdio.pending (Fwritex.setup d) stdout = 0 := by unfold Musl.Stdio.pending; rw [this.1, this.2.1, Nat.sub_self]
        exact hSetupPend.symm.trans h1
      rw [hp0]; rfl
    · have hEq : Fwritex.setup d = Fwritex.pushed d := by unfold Fwritex.setup; rw [ite_eq_right hz]
      have baseEq : field (Fwritex.setup d) stdout 56 64 = field d.mem stdout 56 64 := by
        rw [hEq]; simpa [hFile] using Fwritex.pushedField hEntry 56 64 (by decide) (by decide)
      rw [baseEq]
      apply List.ext_getElem
      · simp [WriteRequest.chunk]
      · intro i hi1 _
        simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
        apply UInt8.toBitVec_inj.mp
        rcases rep.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
        · dsimp only at hb0 hp0
          unfold Musl.Stdio.pending at hi1; rw [hb0, hp0] at hi1; simp at hi1
        · dsimp only at wb1 wb2 wb3 wb4
          have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
          have hCap : FileKind.stdout.capacity = 1024 := rfl
          rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
          have hULim : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
          have hBasePend : (field d.mem stdout 56 64).toNat + Musl.Stdio.pending d.mem stdout ≤ Memory.userLimit := by
            unfold Musl.Stdio.pending; omega
          have aEq := toNat_add_ofNat hBasePend hi1
          have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x417c08 := by decide
          have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
          apply setupFr.load (by change _ + 1 ≤ _; omega)
          intro w hw
          have hWHi := (hW w hw).2.2.2.2
          apply p.window.injective.apart (by change _ + 1 ≤ _; omega) (by omega)
          rcases List.mem_append.mp hw with hSpW | hMoW
          · have hLoW : 0x419000 ≤ w.1.toNat := by
              rcases (hW w hw).1 with hSt | hO | hB | hE
              · exact hSt.1
              · exfalso
                unfold Fwritex.spills StackWords.ranges at hSpW
                simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSpW
                obtain ⟨⟨k, _⟩, _, rfl⟩ := hSpW
                have ilt := k.isLt; have sNat : (StackWords.slot d k).toNat = d.rsp.toNat - 8 * k.val := wWin.at_ (by omega)
                have h2 := hO.2; dsimp only at h2; omega
              · exfalso
                unfold Fwritex.spills StackWords.ranges at hSpW
                simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSpW
                obtain ⟨⟨k, _⟩, _, rfl⟩ := hSpW
                have ilt := k.isLt; have sNat : (StackWords.slot d k).toNat = d.rsp.toNat - 8 * k.val := wWin.at_ (by omega)
                have h2 := hB.2; dsimp only at h2
                have hBEnd : (0x417c00 : BitVec 64).toNat + 1032 ≤ 0x419000 := by decide
                omega
              · exfalso
                unfold Fwritex.spills StackWords.ranges at hSpW
                simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSpW
                obtain ⟨⟨k, _⟩, _, rfl⟩ := hSpW
                have ilt := k.isLt; have sNat : (StackWords.slot d k).toNat = d.rsp.toNat - 8 * k.val := wWin.at_ (by omega)
                have h2 := hE.2; dsimp only at h2
                have hEEnd : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
                omega
            exact .inl (by dsimp only; change (field d.mem stdout 56 64 + BitVec.ofNat 64 i).toNat + 1 ≤ w.1.toNat; unfold Musl.Stdio.pending at hi1; omega)
          · rw [ite_eq_right hz] at hMoW; cases hMoW
  exact ⟨pSetup, stdioSetup, inputSetup, spentSetup, curSetup, spSetup, fsSetup, sbkSetup, setupQuiet, hSetupZero⟩

private theorem writeRequest_footprint_bound_pw {l entry} {c0 : Call} {d0 bound : Nat}
    (p0 : ChatPersistent l entry c0.mem)
    (hBound : bound ≤ d0) (hd0' : d0 + 144 ≤ 32712)
    (hRsp0 : c0.rsp = (mainBase entry + 968) - BitVec.ofNat 64 d0)
    (hFile0 : word c0.args 7 = stdout) (hFs0 : word c0.args 53 = 0x418078) :
    ∀ rr ∈ WriteRequest.footprint c0, rr.1.toNat + rr.2 ≤ (mainBase entry + 968).toNat - bound := by
  have hLow := p0.window.low; have hHi := p0.window.high; have hSb := p0.layout.stackBase
  have rsp0Nat : c0.rsp.toNat = (mainBase entry + 968).toNat - d0 := by
    rw [hRsp0]; exact p0.window.at_ (by omega)
  have w0 : Llama2c.Calls.Window c0.mem c0.rsp 144 8 :=
    hRsp0 ▸ subWindow_pw p0.window (k := d0) (b := 144) (a := 8) (by omega) (by omega)
  intro rr hrr
  unfold WriteRequest.footprint at hrr
  rcases List.mem_append.mp hrr with h1 | hFileR
  · rcases List.mem_append.mp h1 with hSpill | hErr
    · unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hSpill
      simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hSpill
      obtain ⟨⟨k, _⟩, hk, rfl⟩ := hSpill
      have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
      have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
      dsimp only; omega
    · unfold WriteRequest.errnoRanges at hErr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hErr
      have a112 : (WriteRequest.linkSlot c0).toNat = c0.rsp.toNat - 112 := by
        have hEq : WriteRequest.linkSlot c0 = c0.rsp - BitVec.ofNat 64 112 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 112) (by decide)
      have a128 : (WriteRequest.linkSlot c0 - 16).toNat = c0.rsp.toNat - 128 := by
        have hEq : WriteRequest.linkSlot c0 - 16 = c0.rsp - BitVec.ofNat 64 128 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 128) (by decide)
      have a144 : (WriteRequest.linkSlot c0 - 32).toNat = c0.rsp.toNat - 144 := by
        have hEq : WriteRequest.linkSlot c0 - 32 = c0.rsp - BitVec.ofNat 64 144 := by unfold WriteRequest.linkSlot; bv_omega
        rw [hEq]; exact w0.at_ (k := 144) (by decide)
      rcases hErr with rfl | rfl | rfl | rfl
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · have errnoEq : Musl.errnoSlot (WriteRequest.prepared c0) (word c0.args 53) = 0x4180ac := by
          have prepFr := WriteRequest.frame c0
          have selfEq : memLoad (WriteRequest.prepared c0) 0x418078 64 = 0x418078 := by
            have eqL : memLoad (WriteRequest.prepared c0) 0x418078 64 = memLoad c0.mem 0x418078 64 := by
              apply prepFr.load_disj p0.window.injective (by decide)
              intro u hu
              unfold WriteRequest.spills WriteRequest.saved WriteRequest.vectors StackWords.ranges at hu
              simp only [List.mem_map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
              obtain ⟨⟨k, _⟩, hk, rfl⟩ := hu
              have hk1 : 1 ≤ k.val := by rcases hk with (h | h | h | h | h | h) | (h | h | h | h | h) <;> cases h <;> decide
              have ilt := k.isLt; have sNat : (StackWords.slot c0 k).toNat = c0.rsp.toNat - 8 * k.val := w0.at_ (by omega)
              have h8078 : (0x418078 : BitVec 64).toNat + 8 ≤ 0x419000 := by decide
              exact ⟨by dsimp only; omega, .inl (by dsimp only; omega)⟩
            exact eqL.trans p0.errno.2.1
          unfold Musl.errnoSlot; rw [hFs0, selfEq]; decide
        rw [errnoEq]
        have h80ac : (0x4180ac : BitVec 64).toNat + 4 ≤ 0x419000 := by decide
        dsimp only; omega
  · obtain rfl := List.mem_singleton.mp hFileR; rw [WriteRequest.file, hFile0]
    have hOut232 : stdout.toNat + 232 ≤ 0x419000 := by decide
    dsimp only; omega

private theorem pipeWrite_fail_flag_pw {l entry} {c0 : Call} {sp0 o0 rs0}
    (hF0 : word c0.args 7 = stdout) (hNz : word c0.args 2 ≠ 0)
    (rep0 : FileRep c0.mem stdout .stdout) (p0 : ChatPersistent l entry c0.mem)
    (post0 : PipeWrite.pipeWriteSpec.post ⟨c0, 1, l.ports.sink, sp0, l.tid⟩ o0 rs0)
    (hZ0 : word o0.values 0 = 0) :
    memLoad o0.store stdout 32 &&& 32#32 ≠ 0 := by
  obtain ⟨_, _, _, _, res0, v0, m0, _, wp0, _, eq0, el0, _⟩ := post0
  obtain ⟨mP0, fr0, _, _, st0⟩ := wp0.returned.store
  have hErr0 : Musl.ErrorResult (word v0 0) :=
    Classical.byContradiction fun hNo => by
      have hr0 := wp0.returned.result; rw [ite_eq_right hNo] at hr0
      have hv0 : word o0.values 0 = word m0.values 0 := by rw [eq0]
      exact hNz (hr0.symm.trans (hv0.symm.trans hZ0))
  have hFail0 : m0.store = WriteRequest.failed c0 mP0 := by rw [st0, ite_eq_left hErr0]
  obtain ⟨pr0, he0, hp0⟩ := wp0.entered
  have hEffSp0 : ∀ {k id bs rw n}, PipeWrite.Effect k id bs rw n → n.currentSpace? = k.currentSpace? := by
    intro _ _ _ _ _ e; cases e <;> rfl
  have spP0 : Memory.space mP0 = Memory.space c0.mem := by
    have h1 : Memory.space res0 = Memory.space (WriteRequest.prepared c0) := by
      simp only [Memory.space, (wp0.phase.memory (wp0.effect.memory.1.trans wp0.current)).1,
        hEffSp0 wp0.effect, (hp0.memory (hp0.current.symm.trans wp0.current)).1, he0.memory.1]
    exact fr0.space.trans (h1.trans (WriteRequest.frame c0).space)
  have accP0 : FileAccess mP0 (WriteRequest.file c0) := by
    unfold WriteRequest.file; rw [hF0]; exact WriteRequest.fileAccessOfSpace (p0.stdoutAccess rep0) spP0
  have hSet : memLoad (WriteRequest.failed c0 mP0) stdout 32 &&& 32#32 ≠ 0 := by
    unfold WriteRequest.failed
    have hWr0 : Writable Img.code mP0 stdout 4 := by
      have h := accP0.writeAt 0 4 (by decide) (by decide)
      unfold WriteRequest.file at h; rw [hF0, BitVec.add_zero] at h; exact h
    have hLk := memLoad_memStore_kernel Img.code mP0 stdout (by decide) (by decide)
      (memLoad mP0 stdout 32 ||| 32#32) hWr0
    have hKeep0 : memLoad (memStore (memStore (memStore mP0 stdout (memLoad mP0 stdout 32 ||| 32#32)) (stdout + 56) (0 : Ptr)) (stdout + 32) (0 : BitVec 128)) stdout 32 =
        memLoad (memStore mP0 stdout (memLoad mP0 stdout 32 ||| 32#32)) stdout 32 := by
      have frK := (KeptBytes.store (memStore mP0 stdout (memLoad mP0 stdout 32 ||| 32#32)) (stdout + 56) (0 : Ptr)).trans
        (KeptBytes.store _ (stdout + 32) (0 : BitVec 128))
      have rd0 := accP0.readAt 0 4 (by decide) (by decide); unfold WriteRequest.file at rd0; rw [hF0, BitVec.add_zero] at rd0
      apply frK.load rd0.1
      intro w hw; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · have h := accP0.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
        unfold WriteRequest.file at h; rw [hF0, BitVec.add_zero] at h; exact Apart.of_space' (KeptBytes.store ..).space h
      · have h := accP0.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
        unfold WriteRequest.file at h; rw [hF0, BitVec.add_zero] at h; exact Apart.of_space' (KeptBytes.store ..).space h
    unfold WriteRequest.file; dsimp only; rw [hF0]
    change memLoad (memStore (memStore (memStore mP0 stdout (memLoad mP0 stdout 32 ||| 32#32)) (stdout + 56) (0 : Ptr)) (stdout + 32) (0 : BitVec 128)) stdout 32 &&& 32#32 ≠ 0
    rw [hKeep0, hLk]
    intro hEq0
    have hB5 := congrArg (fun x : BitVec 32 => x.getLsbD 5) hEq0
    simp at hB5
  rw [memLoad_afterTimers_pw el0 stdout 32, hFail0]; exact hSet

private theorem stdoutWriterSpecFull_alone_aux {l : Launch} {key : Fwritex.stdoutWriterSpecFull.Ctx}
    {o : Musl.Fmt.Print.Output} {rs}
    (hPost : Fwritex.stdoutWriterSpecFull.post key o rs)
    (hL : match key with
      | .inl (.inl _) => True
      | .inl (.inr a) => a.launch = l
      | .inr a => a.launch = l)
    (hAl : TaskAlone (match key with
      | .inl (.inl c) => c.mem
      | .inl (.inr a) => a.caller.mem
      | .inr a => a.caller.mem) l.tid) :
    TaskAlone o.store l.tid := by
  rcases key with (c | a) | a
  · obtain ⟨_, _, native, hFit, _, elapsed⟩ := hPost
    obtain ⟨_, eq⟩ := hFit.frame.eq
    exact taskAlone_afterTimers_pw elapsed (fun u' tk' hu' => by rw [eq] at hu'; exact hAl u' tk' hu')
  · subst hL
    obtain ⟨_, _, _, inner, ch, body⟩ := hPost
    obtain ⟨_, eqS⟩ := (Fwritex.setupFrame a.caller).eq
    have hInAl : TaskAlone inner.mem a.launch.tid := fun u' tk' hu' => by rw [ch.memory, eqS] at hu'; exact hAl u' tk' hu'
    cases hf : a.first with
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at body
      exact (pipeWrite_cur_sp_pw body).2.2.2.1 hInAl
    | true =>
      simp only [hf, ↓reduceIte] at body
      exact (firstProbe_cur_sp_pw body).2.2.2.1 hInAl
  · subst hL
    obtain ⟨_, _, _, _, inner, mid, native, _, _, ch, body, res, _, elapsed⟩ := hPost
    obtain ⟨_, eqS⟩ := (Fwritex.setupFrame a.caller).eq
    obtain ⟨_, eqL⟩ := (KeptBytes.store (Fwritex.setup a.caller) (Fwritex.childSlot a.caller) Fwritex.linePC).eq
    have hInAl : TaskAlone inner.mem a.launch.tid := fun u' tk' hu' => by rw [ch.memory, eqL, eqS] at hu'; exact hAl u' tk' hu'
    have hMidAl : TaskAlone mid.store a.launch.tid := by
      cases hf : a.first with
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at body
        exact (pipeWrite_cur_sp_pw body).2.2.2.1 hInAl
      | true =>
        simp only [hf, ↓reduceIte] at body
        exact (firstProbe_cur_sp_pw body).2.2.2.1 hInAl
    apply taskAlone_afterTimers_pw elapsed
    cases res with
    | failed _ _ hStore => rw [hStore]; exact hMidAl
    | sent _ hCopy => obtain ⟨_, eqC⟩ := hCopy.frame.eq; exact fun u' tk' hu' => by rw [eqC] at hu'; exact hMidAl u' tk' hu'

private theorem stdoutWriterSpecFull_proc_aux {key : Fwritex.stdoutWriterSpecFull.Ctx}
    {o : Musl.Fmt.Print.Output} {rs}
    (hPost : Fwritex.stdoutWriterSpecFull.post key o rs) :
    o.store.currentProcess? = (match key with
      | .inl (.inl c) => c.mem
      | .inl (.inr a) => a.caller.mem
      | .inr a => a.caller.mem).currentProcess? := by
  rcases key with (c | a) | a
  · obtain ⟨_, _, native, hFit, _, elapsed⟩ := hPost
    exact (currentProcess_afterTimers_pw elapsed).trans (currentProcess_of_kept_pw hFit.frame)
  · obtain ⟨_, _, _, inner, ch, body⟩ := hPost
    have hInP : inner.mem.currentProcess? = a.caller.mem.currentProcess? :=
      ch.memory ▸ currentProcess_of_kept_pw (Fwritex.setupFrame a.caller)
    cases hf : a.first with
    | false =>
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at body
      exact (pipeWrite_cur_sp_pw body).2.2.2.2.trans hInP
    | true =>
      simp only [hf, ↓reduceIte] at body
      exact (firstProbe_cur_sp_pw body).2.2.2.2.trans hInP
  · obtain ⟨_, _, _, _, inner, mid, native, _, _, ch, body, res, _, elapsed⟩ := hPost
    have hInP : inner.mem.currentProcess? = a.caller.mem.currentProcess? :=
      ch.memory ▸ (currentProcess_of_kept_pw (KeptBytes.store (Fwritex.setup a.caller) (Fwritex.childSlot a.caller) Fwritex.linePC)).trans
        (currentProcess_of_kept_pw (Fwritex.setupFrame a.caller))
    have hMidP : mid.store.currentProcess? = a.caller.mem.currentProcess? := by
      cases hf : a.first with
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at body
        exact (pipeWrite_cur_sp_pw body).2.2.2.2.trans hInP
      | true =>
        simp only [hf, ↓reduceIte] at body
        exact (firstProbe_cur_sp_pw body).2.2.2.2.trans hInP
    refine (currentProcess_afterTimers_pw elapsed).trans ?_
    cases res with
    | failed _ _ hStore => rw [hStore]; exact hMidP
    | sent _ hCopy => exact (currentProcess_of_kept_pw hCopy.frame).trans hMidP

/-- Complete writer selector for `Fwritex.stdoutWriterSpecFull`, handling
    fitting writes, direct overflows, and line-buffered LF splits. -/
noncomputable def stdoutWriterChoiceFull (l : Launch) (sp : AddressSpace) (limit : Nat) :
    WriterChoice (formatterSink l) Fwritex.stdoutWriterSpecFull where
  limit := limit
  context
    | .direct => fun d =>
        if (field (Fwritex.setup d) stdout 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat < (Fwritex.count d).toNat then
          .inl (.inr ⟨decide (field (Fwritex.setup d) stdout 72 64 = Img.link "__stdout_write"), d, l, sp, Fwritex.setup d⟩)
        else if (Fwritex.lineMode d (Fwritex.setup d)).msb = false ∧ Fwritex.lineCount d ≠ 0 then
          .inr ⟨decide (field (Fwritex.setup d) stdout 72 64 = Img.link "__stdout_write"), d, l, sp,
            memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC⟩
        else
          .inl (.inl d)
    | .padZero => fun c => ⟨c, fun d => .inl (.inl d), limit⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2400000 in
/-- Build `Musl.Fmt.Print.WriterUse` for ANY `stdout` `__fwritex` call (`bs.length ≤ limit`,
    `limit ≤ 3072`, with or without `'\n'`) whose source satisfies `PieceSrcAway`. -/
theorem stdoutFwritexUseFull {l entry H sp limit before d bs remaining}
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
    (hFs : word d.args 53 = 0x418078)
    (hDf : d.args[22].get 1 = 0)
    (hRet : d.Returnable)
    {off : Nat} (hoff1 : 3352 ≤ off) (hoff2 : off + 224 ≤ 32712)
    (hRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 off)
    (hSrcRead : Readable d.mem (Fwritex.src d) bs.length)
    (hSrcAway : PieceSrcAway entry d.rsp (Fwritex.src d) bs.length)
    (hBudget : Loop.pipeSpent l d.mem + bs.length ≤ Spec.Llama2c.outMax)
    (hQuiet : SuccessfulBytes (formatterSink l) stdout [] before d.mem)
    (hCont : ∀ o, StdoutWriterPost l entry H d remaining o →
      (TaskAlone d.mem l.tid → TaskAlone o.store l.tid) →
      o.store.currentProcess? = d.mem.currentProcess? → after_ o) :
    WriterUse (stdoutWriterChoiceFull l sp limit) .direct before d stdout bs after_ := by
  have hCntNat : (Fwritex.count d).toNat = bs.length := by
    rw [hCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have rspNat : d.rsp.toNat = (mainBase entry + 968).toNat - off := by
    rw [hRsp]; exact p.window.at_ (by omega)
  have wWin : Llama2c.Calls.Window d.mem d.rsp 224 8 :=
    hRsp ▸ subWindow_pw p.window (k := off) (b := 224) (a := 8) (by omega) (by omega)
  have rep : FileRep d.mem stdout .stdout := stdio.staticOut
  have acc := p.stdoutAccess rep
  have hEntry : Fwritex.Entry d := by
    refine ⟨hFile.symm ▸ acc, ⟨fun i => wWin.readAt (k := 8 * i.val) (by have := i.isLt; omega) (by have := i.isLt; omega),
      fun i hi0 => wWin.writeAt (k := 8 * i.val) (by have := i.isLt; omega)
        (by have := i.isLt; have : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h)); omega),
      fun i j hij => wWin.apartAt (k := 8 * i.val) (k' := 8 * j.val)
        (by have := i.isLt; omega) (by have := j.isLt; omega)
        (by have := i.isLt; omega) (by have := j.isLt; omega)
        (by have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega)⟩, fun i => ?_⟩
    have hi := i.isLt
    have sNat : (StackWords.slot d i).toNat = d.rsp.toNat - 8 * i.val := wWin.at_ (by omega)
    rw [hFile]
    have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  have hAllowed : Towrite.denied (memLoad d.mem (Fwritex.fp d) 32) = false := by
    rw [hFile]; exact Fwritex.outputAllowed rep (.inl rfl)
  obtain ⟨pSetup, stdioSetup, inputSetup, spentSetup, curSetup, spSetup, fsSetup, sbkSetup, setupQuiet, _⟩ :=
    setup_stdout_facts_pw p stdio input hFile hEntry hoff1 (by omega) hRsp
  have setupFr := Fwritex.setupFrame d
  have setupRep : FileRep (Fwritex.setup d) stdout .stdout := stdioSetup.staticOut
  have hSrcChunkEq : WriteRequest.chunk d.mem ⟨(Fwritex.src d).toNat, (Fwritex.count d).toNat⟩ = bs := by
    rw [hCntNat, ← hChunk]
    apply List.ext_getElem
    · simp [Musl.Fmt.Print.chunk, WriteRequest.chunk]
    · intro i hi1 _
      simp [Musl.Fmt.Print.chunk, WriteRequest.chunk, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have setupSrcChunk : WriteRequest.chunk (Fwritex.setup d) ⟨(Fwritex.src d).toNat, (Fwritex.count d).toNat⟩ = bs := by
    rw [← hSrcChunkEq, hCntNat]
    apply List.ext_getElem
    · simp [WriteRequest.chunk]
    · intro i hi1 _
      simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
      apply UInt8.eq_of_toBitVec_eq
      exact memLoad8_eq_of_memByte_eq (hSrcAway.bytes_kept sbkSetup i hi1)
  let first := decide (field (Fwritex.setup d) stdout 72 64 = Img.link "__stdout_write")
  have hTarget : field (Fwritex.setup d) (Fwritex.fp d) 72 64 = Img.link (Fwritex.writer first) := by
    rw [hFile]
    rcases setupRep.callbacks.2.2.2 with h1 | h2
    · have h1L : field (Fwritex.setup d) stdout 72 64 = Img.link "__stdout_write" := h1.trans (by decide)
      have hf : first = true := decide_eq_true h1L
      rw [hf]; exact h1L
    · have h2L : field (Fwritex.setup d) stdout 72 64 = Img.link "__stdio_write" := h2.trans (by decide)
      have hf : first = false := decide_eq_false (by rw [h2]; decide)
      rw [hf]; exact h2L
  -- Helper: `CopyRoom` for copying `len` bytes from `srcPtr` into `stdout`'s buffer at `dstPtr`
  have copyGeomOf {m : KernelData} (pM : ChatPersistent l entry m) (repM : FileRep m stdout .stdout)
      (hView : Memory.space m = Memory.space d.mem)
      {srcPtr : Ptr} {len : Nat}
      (hSrcM : Readable m srcPtr len)
      (hSrcAwayM : PieceSrcAway entry d.rsp srcPtr len)
      (hFitsM : len ≤ (field m stdout 32 64 - Fwritex.writePos d m).toNat) :
      Fwritex.CopyRoom d m (Fwritex.writePos d m) srcPtr len ∧
      Apart m (Fwritex.writePos d m) len (Fwritex.fp d) Musl.Stdio.fileBytes ∧
      (∀ i : Fwritex.Slot, Apart m (StackWords.slot d i) 8 (Fwritex.writePos d m) len) := by
    have hBufEq : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
    have hCapEq : FileKind.stdout.capacity = 1024 := rfl
    have hDstRange : (0x417c08 ≤ (Fwritex.writePos d m).toNat ∧ (Fwritex.writePos d m).toNat + len ≤ 0x417c08 + 1024) ∨ len = 0 := by
      rcases repM.writeBounds with ⟨hb0, hp0, he0⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · right
        have h1 : Fwritex.writePos d m = 0 := by unfold Fwritex.writePos; rw [hFile]; exact hp0
        rw [he0, h1, BitVec.sub_self] at hFitsM; simp at hFitsM; exact hFitsM
      · left
        rw [hBufEq] at wb1; rw [hBufEq, hCapEq] at wb4
        have hSub : (field m stdout 32 64 - Fwritex.writePos d m).toNat =
            (field m stdout 32 64).toNat - (Fwritex.writePos d m).toNat := by
          unfold Fwritex.writePos; rw [hFile]
          exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr wb3)
        rw [hSub] at hFitsM
        unfold Fwritex.writePos at *
        rw [hFile] at *
        omega
    have hPosWr : Writable Img.code m (Fwritex.writePos d m) len := by
      rcases hDstRange with ⟨h1, h2⟩ | rfl
      · exact repM.bufWrite.sub (by rw [hBufEq]; omega) (by rw [hBufEq, hCapEq]; omega)
      · have hLowPos : (Fwritex.writePos d m).toNat + 0 ≤ Memory.userLimit := by
          rcases repM.writeBounds with ⟨_, hp0, _⟩ | ⟨_, _, wb3, wb4⟩
          · unfold Fwritex.writePos; rw [hFile, hp0]; decide
          · unfold Fwritex.writePos; rw [hFile]; rw [hBufEq, hCapEq] at wb4
            have hUL : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
            omega
        exact ⟨hLowPos, fun _ h => by omega, fun _ _ _ h => by omega⟩
    have hDisjBuf (w : Range) (hw : Within w (0x417c00, 1032)) (hLenPos : 0 < len) :
        Within (Fwritex.writePos d m, len) (0x417c00, 1032) := by
      rcases hDstRange with ⟨h1, h2⟩ | rfl
      · unfold Within; dsimp only; have : (0x417c00 : BitVec 64).toNat = 0x417c00 := rfl; exact ⟨by omega, by omega⟩
      · omega
    have hAptFile : Apart m (Fwritex.writePos d m) len (Fwritex.fp d) Musl.Stdio.fileBytes := by
      by_cases h0 : len = 0
      · subst h0; intro _ h; omega
      · have hW : Within (Fwritex.writePos d m, len) (0x417c00, 1032) := hDisjBuf (0x417c00, 1032) ⟨Nat.le_refl _, Nat.le_refl _⟩ (Nat.pos_of_ne_zero h0)
        rw [hFile]
        exact pM.window.injective.apart hPosWr.1 (by decide)
          (NumDisjoint.within hW ⟨Nat.le_refl _, Nat.le_refl _⟩ (by unfold NumDisjoint; decide))
    have hAptStack : ∀ i : Fwritex.Slot, Apart m (StackWords.slot d i) 8 (Fwritex.writePos d m) len := by
      intro i
      by_cases h0 : len = 0
      · subst h0; intro _ _ _ h; omega
      · have hW : Within (Fwritex.writePos d m, len) (0x417c00, 1032) := hDisjBuf (0x417c00, 1032) ⟨Nat.le_refl _, Nat.le_refl _⟩ (Nat.pos_of_ne_zero h0)
        have hi := i.isLt
        have sNat : (StackWords.slot d i).toNat = d.rsp.toNat - 8 * i.val := wWin.at_ (by omega)
        have hBufEnd : (0x417c00 : BitVec 64).toNat + 1032 ≤ 0x419000 := by decide
        have hW2 := hW.2; dsimp only at hW2
        exact pM.window.injective.apart (by omega) hPosWr.1 (.inr (by dsimp only; omega))
    have hCopy : Fwritex.CopyRoom d m (Fwritex.writePos d m) srcPtr len := by
      have hLinkEq : Fwritex.childSlot d = (mainBase entry + 968) - BitVec.ofNat 64 (off + 48) := by
        unfold Fwritex.childSlot StackWords.slot; rw [hRsp, bv_sub_sub_pw]; rfl
      have a48 : (Fwritex.childSlot d).toNat = d.rsp.toNat - 48 := wWin.at_ (k := 48) (by decide)
      refine {
        injective := pM.window.injective
        linkRead := by rw [hLinkEq]; exact pM.window.readAt (by omega) (by omega)
        linkWrite := by rw [hLinkEq]; exact pM.window.writeAt (by omega) (by omega)
        source := hSrcM
        dest := hPosWr
        separate := by
          by_cases h0 : len = 0
          · subst h0
            rcases Nat.le_total srcPtr.toNat (Fwritex.writePos d m).toNat with h | h
            · exact .inl (by dsimp only; omega)
            · exact .inr (by dsimp only; omega)
          · have hW := hDisjBuf (0x417c00, 1032) ⟨Nat.le_refl _, Nat.le_refl _⟩ (Nat.pos_of_ne_zero h0)
            exact NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hW hSrcAwayM.2.2.2.1
        linkDest := by
          by_cases h0 : len = 0
          · subst h0
            have hWposBound : (Fwritex.writePos d m).toNat ≤ 0x417c08 + 1024 := by
              rcases repM.writeBounds with ⟨_, hp0, _⟩ | ⟨_, _, wb3, wb4⟩
              · unfold Fwritex.writePos; rw [hFile, hp0]; decide
              · unfold Fwritex.writePos; rw [hFile]; rw [hBufEq, hCapEq] at wb4; omega
            have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
            exact .inr (by dsimp only; omega)
          · have hW := hDisjBuf (0x417c00, 1032) ⟨Nat.le_refl _, Nat.le_refl _⟩ (Nat.pos_of_ne_zero h0)
            have hBufEnd : (0x417c00 : BitVec 64).toNat + 1032 ≤ 0x419000 := by decide
            have hW2 := hW.2; dsimp only at hW2
            exact .inr (by dsimp only; omega)
        linkSource := by
          apply pM.window.injective.apart (by omega) hSrcM.1
          exact (hSrcAwayM.disj_of_stdoutWrite (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)).symm
      }
    exact ⟨hCopy, hAptFile, hAptStack⟩
  -- Branch 1: direct overflow
  by_cases hOv : (field (Fwritex.setup d) stdout 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat < (Fwritex.count d).toNat
  · have hPosCnt : 0 < bs.length := by omega
    let dc : Fwritex.DirectContext := ⟨first, d, l, sp, Fwritex.setup d⟩
    have hCtx : (stdoutWriterChoiceFull l sp limit).context .direct d = .inl (.inr dc) := by
      simp only [stdoutWriterChoiceFull, hOv, ↓reduceIte, dc, first]; rfl
    have innerInfo (inner : Call) (ch : Fwritex.TailChild d inner (Fwritex.setup d)) :
        word inner.args 53 = 0x418078 ∧ inner.Returnable ∧
        Readable inner.mem (word inner.args 6) (word inner.args 2).toNat ∧
        PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat ∧
        (word inner.args 2).toNat ≤ 3072 ∧
        Loop.pipeSpent l inner.mem + (word inner.args 2).toNat ≤ Spec.Llama2c.outMax ∧
        0 < WriteRequest.byteCount inner ∧ WriteRequest.byteCount inner ≤ 4096 := by
      have inFs : word inner.args 53 = 0x418078 := by
        have hEq := congrArg Prod.fst ch.saved.2.2.2.2.2.2; simpa [word, savedControls] using hEq.trans hFs
      have ex := hEntry.exitSetup hRet
      have inRetEq : inner.ret = d.ret := by
        unfold Call.ret; rw [ch.memory, ch.stack]
        simpa [Fwritex.spills, StackWords.readSaved, StackWords.slot] using ex.saved 0 (by decide)
      have inRet : inner.Returnable := ⟨by rw [ch.memory, ch.stack]; exact setupFr.readable hRet.1, by rw [inRetEq]; exact hRet.2⟩
      have inPendLe : Musl.Stdio.pending (Fwritex.setup d) stdout ≤ 1024 := by
        rcases setupRep.writeBounds with ⟨hb, hp, _⟩ | ⟨wb1, _, _, wb4⟩
        · unfold Musl.Stdio.pending; rw [hb, hp]; simp
        · have hCap : FileKind.stdout.capacity = 1024 := rfl; rw [hCap] at wb4; unfold Musl.Stdio.pending; omega
      have inBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending (Fwritex.setup d) stdout := by
        have b := WriteRequest.bufferedCount (c := inner) (k := .stdout) (by rw [ch.memory, WriteRequest.file, ch.file.trans hFile]; exact setupRep)
        rwa [ch.memory, WriteRequest.file, ch.file.trans hFile] at b
      have inBc : WriteRequest.byteCount inner = Musl.Stdio.pending (Fwritex.setup d) stdout + bs.length := by
        unfold WriteRequest.byteCount WriteRequest.count; rw [inBufCnt, ch.count, hCntNat]
      refine ⟨inFs, inRet,
        by rw [ch.memory, ch.source, ch.count, hCntNat]; exact setupFr.readable hSrcRead,
        by rw [ch.stack, ch.source, ch.count, hCntNat]; exact hSrcAway,
        by rw [ch.count, hCntNat]; omega,
        by rw [ch.memory, spentSetup, ch.count, hCntNat]; exact hBudget,
        by rw [inBc]; omega, by rw [inBc]; omega⟩
    have hReady : Output.Fwritex.DirectReady dc := by
      refine ⟨hEntry, hRet, hAllowed, hFile ▸ hOv, hTarget, cur, ?_⟩
      intro inner ch
      obtain ⟨inFs, inRet, inRd, inAway, inCnt, inBud, _, _⟩ := innerInfo inner ch
      cases hf : first with
      | false =>
        simp only [dc, hf, Bool.false_eq_true, ↓reduceIte]
        exact (ch.memory ▸ pSetup).writerEntryAway (ch.memory ▸ stdioSetup) (ch.memory ▸ curSetup.trans cur)
          (ch.memory ▸ spSetup.trans hSp) (ch.file.trans hFile) inFs hoff1 (by omega)
          (ch.stack.trans hRsp) inRet.2 inRd inAway inCnt inBud
      | true =>
        simp only [dc, hf, ↓reduceIte]
        have r := (ch.memory ▸ pSetup).firstProbeRoomAway (ch.memory ▸ stdioSetup) (ch.memory ▸ curSetup.trans cur)
          (ch.memory ▸ spSetup.trans hSp) (ch.file.trans hFile) inFs hoff1 (by omega)
          (ch.stack.trans hRsp) inRet inRd inAway inCnt inBud
        have hCtxEq : dc.firstCtx inner = ⟨inner, l, sp, inner.mem⟩ := by
          unfold Fwritex.DirectContext.firstCtx; dsimp only [dc]; rw [ch.memory]
        change FirstProbe.Room (dc.firstCtx inner); rw [hCtxEq]; exact r
    refine ⟨hQuiet, by rw [hCtx]; exact ⟨⟨rfl, rfl⟩, hReady⟩, by rw [hCtx]; change 0 ≤ limit; exact Nat.zero_le _, ?_⟩
    intro o rs hPost
    rw [hCtx] at hPost
    have hPost0 := hPost
    obtain ⟨hAbi, df, _, inner, ch, body⟩ := hPost
    obtain ⟨inFs, _, _, inAway, _, inBud, inPos, inSmall⟩ := innerInfo inner ch
    have hState : StdoutWriterPost l entry H d remaining o ∧ SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
      cases hf : first with
      | false =>
        simp only [dc, hf, Bool.false_eq_true, ↓reduceIte] at body
        have hScr := (ch.memory ▸ pSetup).writerScratch inFs hoff1 (by omega) (ch.stack.trans hRsp)
        obtain ⟨pO, stdioO, inputO, spentO, succIn, aboveIn, sbkIn⟩ :=
          stdoutPipeWrite_state (ch.memory ▸ pSetup) (ch.memory ▸ stdioSetup) (ch.memory ▸ inputSetup)
            (ch.file.trans hFile) inFs hoff1 (by omega) (ch.stack.trans hRsp)
            inPos inSmall inBud hScr body
        have hSucc : SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
          simpa using setupQuiet.append (by rw [ch.memory, ch.source, ch.count, setupSrcChunk] at succIn; exact succIn)
        obtain ⟨curO, spO, fsO, _, _⟩ := pipeWrite_cur_sp_pw body
        refine ⟨⟨pO, stdioO, inputO,
          by rw [ch.memory, spentSetup] at spentO; unfold WriteRequest.count at spentO; rw [ch.count] at spentO; exact spentO,
          fun x hge hlt => (aboveIn x (by rw [ch.stack]; exact hge) hlt).trans (ch.memory ▸ sbkSetup.above p (by omega) x hge hlt),
          curO.trans cur.symm, spO.trans (by rw [ch.memory]; exact spSetup),
          fun hz => by rw [hz] at hCntNat; simp at hCntNat; omega,
          sbkSetup.trans (ch.stack ▸ ch.memory ▸ sbkIn), fsO.trans (by rw [ch.memory]; exact fsSetup)⟩, hSucc⟩
      | true =>
        simp only [dc, hf, ↓reduceIte] at body
        have hInScr : ∀ before m, FirstProbe.Probed (dc.firstCtx inner) before m →
            ∀ inner2, StdoutWrite.Child inner LinuxUser.Syscalls.Errno.ENOTTY.result m inner2 → WriteRequest.Scratch inner2 := by
          intro before m io inner2 ch2
          obtain ⟨pIn2, _, _, _, _, rspIn2, in2Fs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := dc.firstCtx inner) (ch.memory ▸ pSetup) (ch.memory ▸ stdioSetup)
              (ch.file.trans hFile) inFs hoff1 (by omega) (ch.stack.trans hRsp) io ch2
          exact pIn2.writerScratch in2Fs (d := off + 32) (by omega) (by omega) rspIn2
        obtain ⟨pO, stdioO, inputO, spentO, succIn, aboveIn, sbkIn⟩ :=
          stdoutFirstProbe_state_away (a := dc.firstCtx inner) (ch.memory ▸ pSetup) (ch.memory ▸ stdioSetup)
            (ch.memory ▸ inputSetup) (ch.file.trans hFile) inFs hoff1 (by omega) (ch.stack.trans hRsp)
            inAway inPos inSmall inBud hInScr body
        have hSucc : SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
          dsimp only [Fwritex.DirectContext.firstCtx, dc] at succIn
          simpa using setupQuiet.append (by rw [ch.memory, ch.source, ch.count, setupSrcChunk] at succIn; exact succIn)
        obtain ⟨curO, spO, fsO, _, _⟩ := firstProbe_cur_sp_pw body
        have spIn : (dc.firstCtx inner).caller.mem.currentSpace? = d.mem.currentSpace? := by
          change inner.mem.currentSpace? = _; rw [ch.memory]; exact spSetup
        have fsIn : (dc.firstCtx inner).caller.mem.fileSystem = d.mem.fileSystem := by
          change inner.mem.fileSystem = _; rw [ch.memory]; exact fsSetup
        refine ⟨⟨pO, stdioO, inputO,
          by dsimp only [Fwritex.DirectContext.firstCtx, dc] at spentO; rw [ch.memory, spentSetup, ch.count] at spentO; exact spentO,
          fun x hge hlt => by
            dsimp only [Fwritex.DirectContext.firstCtx, dc] at aboveIn
            exact (aboveIn x (by rw [ch.stack]; exact hge) hlt).trans (ch.memory ▸ sbkSetup.above p (by omega) x hge hlt),
          curO.trans cur.symm,
          spO.trans spIn,
          fun hz => by rw [hz] at hCntNat; simp at hCntNat; omega,
          sbkSetup.trans (by dsimp only [Fwritex.DirectContext.firstCtx, dc] at sbkIn; rw [ch.stack, ch.memory] at sbkIn; exact sbkIn),
          fsO.trans fsIn⟩, hSucc⟩
    exact ⟨hAbi, df, hState.2, hCont o hState.1 (fun hAl =>
      stdoutWriterSpecFull_alone_aux (key := .inl (.inr dc)) hPost0 rfl hAl)
      (stdoutWriterSpecFull_proc_aux (key := .inl (.inr dc)) hPost0)⟩
  -- Non-overflow: `bs.length ≤ (wend - wpos).toNat`
  have hFits : (Fwritex.count d).toNat ≤ (field (Fwritex.setup d) (Fwritex.fp d) 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat := by
    rw [hFile]; omega
  have hFitting : Fwritex.Fitting d := by
    refine ⟨hEntry, hAllowed, hFits, hCntNat ▸ hSrcRead, fun w hw => ?_⟩
    have hSetupR : (((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ d.rsp.toNat) ∨
        Within w (stdout, Musl.Stdio.fileBytes) ∨ Within w (0x417c00, 1032) ∨ Within w (0x4180ac, 4)) ∧
        w.1.toNat + w.2 ≤ d.rsp.toNat := by
      rcases List.mem_append.mp hw with hSpW | hMoW
      · unfold Fwritex.spills StackWords.ranges at hSpW
        simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hSpW
        obtain ⟨⟨i, _⟩, hi, rfl⟩ := hSpW
        have hb : 1 ≤ i.val := by rcases hi with h | h | h | h | h <;> cases h <;> decide
        have ilt := i.isLt
        have sNat : (StackWords.slot d i).toNat = d.rsp.toNat - 8 * i.val := wWin.at_ (by omega)
        exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
      · split at hMoW
        · simp only [Fwritex.modeWrites, List.mem_cons, List.not_mem_nil, or_false] at hMoW
          rcases hMoW with rfl | rfl | rfl | rfl | rfl | rfl
          · have a48 : (Fwritex.childSlot d).toNat = d.rsp.toNat - 48 := wWin.at_ (k := 48) (by decide)
            exact ⟨.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
          all_goals
            rw [hFile]
            exact ⟨.inr (.inl (by unfold Within; decide)),
              Nat.le_trans (m := 0x419000) (by decide) (by omega)⟩
        · cases hMoW
    have hWLim : w.1.toNat + w.2 ≤ Memory.userLimit := Nat.le_trans hSetupR.2 (by omega)
    have hDisj : NumDisjoint (Fwritex.src d, (Fwritex.count d).toNat) w := by
      rw [hCntNat]; exact hSrcAway.disj_of_stdoutWrite hSetupR.1
    exact p.window.injective.apart hWLim (hCntNat ▸ hSrcRead.1) hDisj.symm
  -- Branch 2: line-buffered LF split
  by_cases hLine : (Fwritex.lineMode d (Fwritex.setup d)).msb = false ∧ Fwritex.lineCount d ≠ 0
  · have hLineLe : Fwritex.lineCount d ≤ bs.length := by
      rw [← hCntNat]; exact Fwritex.throughLF_le d d.mem (Fwritex.count d).toNat
    have hPosCnt : 0 < bs.length := by omega
    let dc : Fwritex.DirectContext := ⟨first, d, l, sp, memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC⟩
    have hCtx : (stdoutWriterChoiceFull l sp limit).context .direct d = .inr dc := by
      simp only [stdoutWriterChoiceFull, hOv, ↓reduceIte, dc, first]
      exact ite_eq_left hLine
    -- Helper facts about `inner` at `Fwritex.LineChild d (lineLength d) v (setup d) inner`
    have childSlotEq : Fwritex.childSlot d = (mainBase entry + 968) - BitVec.ofNat 64 (off + 48) := by
      unfold Fwritex.childSlot StackWords.slot; rw [hRsp, bv_sub_sub_pw]; rfl
    have childSlotNat : (Fwritex.childSlot d).toNat = (mainBase entry + 968).toNat - (off + 48) := by
      rw [childSlotEq]; exact p.window.at_ (by omega)
    have linkFr : KeptBytes (Fwritex.setup d) (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) [(Fwritex.childSlot d, 8)] :=
      KeptBytes.store ..
    have bfLink := pSetup.belowChatSp_facts (w := (Fwritex.childSlot d, 8)) (k := off + 48)
      (by omega) (by omega) (by dsimp only; omega) childSlotEq
    have pLink : ChatPersistent l entry (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) :=
      pSetup.afterLocalWrites linkFr (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact bfLink.1)
        (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact bfLink.2.1)
        (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact bfLink.2.2.1)
    obtain ⟨_, eqLink⟩ := linkFr.eq
    have spLink : (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC).currentSpace? = (Fwritex.setup d).currentSpace? := by
      rw [eqLink]; rfl
    have curLink : (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC).current = (Fwritex.setup d).current := by
      rw [eqLink]
    have fsLink : (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC).fileSystem = (Fwritex.setup d).fileSystem := by
      rw [eqLink]
    have pipesLink : (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC).pipes = (Fwritex.setup d).pipes := by
      rw [eqLink]
    have loadLinkLo {x : Ptr} {bits : Nat} (hLo : x.toNat + bits / 8 ≤ 0x419000) :
        memLoad (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) x bits =
        memLoad (Fwritex.setup d) x bits := by
      apply linkFr.load (Nat.le_trans hLo (by decide))
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact pSetup.window.injective.apart (Nat.le_trans hLo (by decide)) bfLink.2.2.2.2 (.inl (by dsimp only; omega))
    have repLink : FileRep (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stdout .stdout :=
      setupRep.words (linkFr.readable setupRep.readable) (linkFr.writable setupRep.writable)
        (linkFr.readable setupRep.bufRead) (linkFr.writable setupRep.bufWrite)
        (fun offW bitsW hm => by
          have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
          have fit := repWordsFit _ hm
          have aEq := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (Nat.le_trans hOutHi (by decide)) (by omega : offW < Musl.Stdio.fileBytes)
          exact loadLinkLo (by rw [aEq]; have := fit.2; omega))
    have spentLink : Loop.pipeSpent l (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) = Loop.pipeSpent l (Fwritex.setup d) := by
      have o40 : field (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stdout 40 64 = field (Fwritex.setup d) stdout 40 64 := loadLinkLo (by decide)
      have o56 : field (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stdout 56 64 = field (Fwritex.setup d) stdout 56 64 := loadLinkLo (by decide)
      have e40 : field (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stderr 40 64 = field (Fwritex.setup d) stderr 40 64 := loadLinkLo (by decide)
      have e56 : field (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stderr 56 64 = field (Fwritex.setup d) stderr 56 64 := loadLinkLo (by decide)
      change (Spec.Llama2c.pipeBytes { l.initial with external := _ } l.ports.sink).length +
        Musl.Stdio.pending _ stdout + Musl.Stdio.pending _ stderr =
        (Spec.Llama2c.pipeBytes { l.initial with external := Fwritex.setup d } l.ports.sink).length +
        Musl.Stdio.pending (Fwritex.setup d) stdout + Musl.Stdio.pending (Fwritex.setup d) stderr
      unfold Musl.Stdio.pending; simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesLink, o40, o56, e40, e56]
    have inputLink : PipeInputWindow l { l.initial with external := memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC } remaining :=
      pipeInputWindow_of_writes_pw pSetup stdioSetup.staticIn inputSetup spLink
        (by simp only [KernelData.pipe?, pipesLink])
        (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact .inl ⟨bfLink.2.2.2.1, bfLink.2.2.2.2⟩) linkFr.bytes
    have stdinLink : StdinWindow l { l.initial with external := memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC } := by
      obtain ⟨n, hn⟩ := stdioSetup.input
      exact ⟨n, pipeInputWindow_of_writes_pw pSetup stdioSetup.staticIn hn spLink
        (by simp only [KernelData.pipe?, pipesLink])
        (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact .inl ⟨bfLink.2.2.2.1, bfLink.2.2.2.2⟩) linkFr.bytes⟩
    have stdioLink : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC } :=
      stdioInv_of_stdout_update stdioSetup pSetup spLink (pipeFrame_of_kept_pw stdioSetup.pipes linkFr)
        repLink stdinLink (by rw [spentLink]; exact stdioSetup.budget)
        (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact .inl ⟨bfLink.2.2.2.1, bfLink.2.2.2.2⟩) linkFr.bytes
    have sbkLink : StdoutBytesKept entry d.rsp (Fwritex.setup d) (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) :=
      StdoutBytesKept.of_bytes pSetup linkFr.bytes
        (fun w hw => by obtain rfl := List.mem_singleton.mp hw; exact .inl ⟨by dsimp only; omega, by dsimp only; omega⟩) (by omega)
    have linkQuiet : SuccessfulBytes (formatterSink l) stdout [] (Fwritex.setup d) (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) := by
      intro hClearL
      have flEq : memLoad (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stdout 32 = memLoad (Fwritex.setup d) stdout 32 := loadLinkLo (by decide)
      refine ⟨by unfold clearFile at hClearL ⊢; rwa [flEq] at hClearL, ?_⟩
      change pipeContents l stdout _ = pipeContents l stdout (Fwritex.setup d) ++ []
      rw [List.append_nil]; unfold pipeContents
      have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC } l.ports.sink =
          Spec.Llama2c.pipeBytes { l.initial with external := Fwritex.setup d } l.ports.sink := by
        simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesLink]
      have o40 : field (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stdout 40 64 = field (Fwritex.setup d) stdout 40 64 := loadLinkLo (by decide)
      have o56 : field (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stdout 56 64 = field (Fwritex.setup d) stdout 56 64 := loadLinkLo (by decide)
      have pEq : Musl.Stdio.pending (memStore (Fwritex.setup d) (Fwritex.childSlot d) Fwritex.linePC) stdout = Musl.Stdio.pending (Fwritex.setup d) stdout := by
        unfold Musl.Stdio.pending; rw [o40, o56]
      rw [pbEq, pEq, o56]
      apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := Fwritex.setup d } l.ports.sink ++ ·)
      apply List.ext_getElem
      · simp [WriteRequest.chunk]
      · intro i hi1 _
        simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
        apply UInt8.toBitVec_inj.mp
        rcases setupRep.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
        · unfold Musl.Stdio.pending at hi1; rw [hb0, hp0] at hi1; simp at hi1
        · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
          have hCap : FileKind.stdout.capacity = 1024 := rfl
          rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
          have hULim : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
          have hBasePend : (field (Fwritex.setup d) stdout 56 64).toNat + Musl.Stdio.pending (Fwritex.setup d) stdout ≤ Memory.userLimit := by
            unfold Musl.Stdio.pending; omega
          have aEq := toNat_add_ofNat hBasePend hi1
          unfold Musl.Stdio.pending at hi1
          have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
          exact loadLinkLo (by change _ + 1 ≤ _; omega)
    have lineInnerInfo (v : Regs) (inner : Call) (r : Fwritex.Registers d v)
        (ch : Fwritex.LineChild d (Fwritex.lineLength d) v (Fwritex.setup d) inner) :
        word inner.args 53 = 0x418078 ∧ inner.Returnable ∧
        Readable inner.mem (word inner.args 6) (word inner.args 2).toNat ∧
        PieceSrcAway entry inner.rsp (word inner.args 6) (word inner.args 2).toNat ∧
        (word inner.args 2).toNat ≤ 3072 ∧
        Loop.pipeSpent l inner.mem + (word inner.args 2).toNat ≤ Spec.Llama2c.outMax ∧
        0 < WriteRequest.byteCount inner ∧ WriteRequest.byteCount inner ≤ 4096 := by
      have inFs : word inner.args 53 = 0x418078 := by
        have hEq := congrArg Prod.fst (ch.saved.2.2.2.2.2.2.trans r.ctrl)
        simpa [word, savedControls] using hEq.trans hFs
      have wr6 := setupFr.writable (hEntry.room.write 6 (by decide))
      have inRetEq : inner.ret = Fwritex.linePC := by
        unfold Call.ret; rw [ch.memory, ch.stack]
        exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr6
      have inRet : inner.Returnable :=
        ⟨by rw [ch.memory, ch.stack]; exact linkFr.readable (setupFr.readable (hEntry.room.read 6)),
         by rw [inRetEq]; decide⟩
      have inCntNat : (word inner.args 2).toNat = Fwritex.lineCount d := by
        rw [ch.count, Output.Fwritex.lineNat]
      have inPendLe : Musl.Stdio.pending inner.mem stdout ≤ 1024 := by
        rw [ch.memory]
        rcases repLink.writeBounds with ⟨hb, hp, _⟩ | ⟨wb1, _, _, wb4⟩
        · unfold Musl.Stdio.pending; rw [hb, hp]; simp
        · have hCap : FileKind.stdout.capacity = 1024 := rfl; rw [hCap] at wb4; unfold Musl.Stdio.pending; omega
      have inBufCnt : (WriteRequest.buffered inner).toNat = Musl.Stdio.pending inner.mem stdout := by
        have b := WriteRequest.bufferedCount (c := inner) (k := .stdout) (by rw [WriteRequest.file, ch.file.trans hFile, ch.memory]; exact repLink)
        rwa [WriteRequest.file, ch.file.trans hFile] at b
      have inBc : WriteRequest.byteCount inner = Musl.Stdio.pending inner.mem stdout + Fwritex.lineCount d := by
        unfold WriteRequest.byteCount WriteRequest.count; rw [inBufCnt, inCntNat]
      refine ⟨inFs, inRet,
        by rw [ch.memory, ch.source, inCntNat]
           exact linkFr.readable (setupFr.readable (hSrcRead.sub (Nat.le_refl _) (by omega))),
        by rw [ch.stack, ch.source, inCntNat]
           have hSub0 := (hSrcAway.sub (off := 0) (k := Fwritex.lineCount d) (by omega)).mono_rsp (by rw [childSlotNat]; omega)
           rwa [show Fwritex.src d + BitVec.ofNat 64 0 = Fwritex.src d by bv_omega] at hSub0,
        by rw [inCntNat]; omega,
        by rw [ch.memory, spentLink, spentSetup, inCntNat]; omega,
        by rw [inBc]; have := hLine.2; omega, by rw [inBc]; omega⟩
    have linePostState {v inner mid rs} (r : Fwritex.Registers d v)
        (ch : Fwritex.LineChild d (Fwritex.lineLength d) v (Fwritex.setup d) inner)
        (body : if first then FirstProbe.spec.post (dc.firstCtx inner) mid rs
                else PipeWrite.pipeWriteSpec.post (dc.regularCtx inner) mid rs) :
        ChatPersistent l entry mid.store ∧
        PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mid.store } ∧
        PipeInputWindow l { l.initial with external := mid.store } remaining ∧
        Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l d.mem + Fwritex.lineCount d ∧
        SuccessfulBytes (formatterSink l) stdout (bs.take (Fwritex.lineCount d)) d.mem mid.store ∧
        StdoutBytesKept entry d.rsp d.mem mid.store ∧
        mid.store.current = d.mem.current ∧
        mid.store.currentSpace? = d.mem.currentSpace? ∧
        mid.store.fileSystem = d.mem.fileSystem ∧
        (word mid.values 0 = Fwritex.lineLength d →
          field mid.store stdout 40 64 = 0x417c08 ∧
          field mid.store stdout 56 64 = 0x417c08 ∧
          field mid.store stdout 32 64 = 0x417c08 + 1024 ∧
          Musl.Stdio.pending mid.store stdout = 0) := by
      obtain ⟨inFs, _, _, inAway, _, inBud, inPos, inSmall⟩ := lineInnerInfo v inner r ch
      have pIn : ChatPersistent l entry inner.mem := ch.memory ▸ pLink
      have stdioIn : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } := ch.memory ▸ stdioLink
      have inputIn : PipeInputWindow l { l.initial with external := inner.mem } remaining := ch.memory ▸ inputLink
      have inCntNat : (word inner.args 2).toNat = Fwritex.lineCount d := by rw [ch.count, Output.Fwritex.lineNat]
      have inChunk : WriteRequest.chunk inner.mem ⟨(word inner.args 6).toNat, (word inner.args 2).toNat⟩ = bs.take (Fwritex.lineCount d) := by
        rw [ch.source, inCntNat, ← hSrcChunkEq, hCntNat]
        apply List.ext_getElem
        · simp [WriteRequest.chunk, Nat.min_eq_left hLineLe]
        · intro i hi1 _
          simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, List.getElem_take, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
          rw [ch.memory]
          apply UInt8.eq_of_toBitVec_eq
          exact memLoad8_eq_of_memByte_eq (hSrcAway.bytes_kept (sbkSetup.trans sbkLink) i (Nat.lt_of_lt_of_le hi1 hLineLe))
      have hLineNz : Fwritex.lineLength d ≠ 0 := by
        intro hz
        have := congrArg BitVec.toNat hz
        rw [Output.Fwritex.lineNat] at this; exact hLine.2 this
      cases hf : first with
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at body
        have hScr := pIn.writerScratch inFs (d := off + 48) (by omega) (by omega) (ch.stack.trans childSlotEq)
        obtain ⟨pM, stdioM, inputM, spentM, succM, _, sbkM⟩ :=
          stdoutPipeWrite_state pIn stdioIn inputIn
            (ch.file.trans hFile) inFs (d := off + 48) (by omega) (by omega) (ch.stack.trans childSlotEq)
            inPos inSmall inBud hScr body
        obtain ⟨curM, spM, fsM, _, _⟩ := pipeWrite_cur_sp_pw body
        have hSucc : SuccessfulBytes (formatterSink l) stdout (bs.take (Fwritex.lineCount d)) d.mem mid.store := by
          have h1 := (setupQuiet.append linkQuiet).append (ch.memory ▸ (inChunk ▸ succM))
          simpa using h1
        have hSbk : StdoutBytesKept entry d.rsp d.mem mid.store :=
          (sbkSetup.trans sbkLink).trans (by
            have hMono := sbkM.mono (sp2 := d.rsp) (by rw [ch.stack, childSlotNat]; omega)
            rw [ch.memory] at hMono; exact hMono)
        refine ⟨pM, stdioM, inputM,
          by rw [ch.memory, spentLink, spentSetup] at spentM; unfold WriteRequest.count at spentM; rw [inCntNat] at spentM; exact spentM,
          hSucc, hSbk, curM.trans cur.symm, spM.trans (by rw [ch.memory]; exact spLink.trans spSetup),
          fsM.trans (by rw [ch.memory]; exact fsLink.trans fsSetup), fun hFull => ?_⟩
        exact pipeWrite_reset_of_full pIn stdioIn.staticOut stdioM.staticOut
          (ch.file.trans hFile) body (hFull.symm ▸ hLineNz)
      | true =>
        simp only [hf, ↓reduceIte] at body
        have hInScr : ∀ before m, FirstProbe.Probed (dc.firstCtx inner) before m →
            ∀ inner2, StdoutWrite.Child inner LinuxUser.Syscalls.Errno.ENOTTY.result m inner2 → WriteRequest.Scratch inner2 := by
          intro before m io inner2 ch2
          obtain ⟨pIn2, _, _, _, _, rspIn2, in2Fs, _, _, _, _, _, _⟩ :=
            firstProbePrefix_state (a := dc.firstCtx inner) pIn stdioIn
              (ch.file.trans hFile) inFs (d := off + 48) (by omega) (by omega) (ch.stack.trans childSlotEq) io ch2
          exact pIn2.writerScratch in2Fs (d := off + 48 + 32) (by omega) (by omega) rspIn2
        obtain ⟨pM, stdioM, inputM, spentM, succM, _, sbkM⟩ :=
          stdoutFirstProbe_state_away (a := dc.firstCtx inner) pIn stdioIn
            inputIn (ch.file.trans hFile) inFs (d := off + 48) (by omega) (by omega)
            (ch.stack.trans childSlotEq) inAway inPos inSmall inBud hInScr body
        obtain ⟨curM, spM, fsM, _, _⟩ := firstProbe_cur_sp_pw body
        have spIn : (dc.firstCtx inner).caller.mem.currentSpace? = d.mem.currentSpace? := by
          change inner.mem.currentSpace? = _; rw [ch.memory]; exact spLink.trans spSetup
        have fsIn : (dc.firstCtx inner).caller.mem.fileSystem = d.mem.fileSystem := by
          change inner.mem.fileSystem = _; rw [ch.memory]; exact fsLink.trans fsSetup
        have hSucc : SuccessfulBytes (formatterSink l) stdout (bs.take (Fwritex.lineCount d)) d.mem mid.store := by
          dsimp only [Fwritex.DirectContext.firstCtx, dc] at succM
          have h1 := (setupQuiet.append linkQuiet).append (ch.memory ▸ (inChunk ▸ succM))
          simpa using h1
        have hSbk : StdoutBytesKept entry d.rsp d.mem mid.store :=
          (sbkSetup.trans sbkLink).trans (by
            dsimp only [Fwritex.DirectContext.firstCtx, dc] at sbkM
            have hMono := sbkM.mono (sp2 := d.rsp) (by rw [ch.stack, childSlotNat]; omega)
            rw [ch.memory] at hMono; exact hMono)
        refine ⟨pM, stdioM, inputM,
          by dsimp only [Fwritex.DirectContext.firstCtx, dc] at spentM; rw [ch.memory, spentLink, spentSetup, inCntNat] at spentM; exact spentM,
          hSucc, hSbk, curM.trans cur.symm,
          spM.trans spIn, fsM.trans fsIn, fun hFull => ?_⟩
        exact firstProbe_reset_of_full (a := dc.firstCtx inner) pIn stdioIn stdioM.staticOut
          (ch.file.trans hFile) inFs (d := off + 48) (by omega) (by omega) (ch.stack.trans childSlotEq) body (hFull.symm ▸ hLineNz)
    have hLineReady : Fwritex.LineReady dc := by
      refine ⟨hFitting, hLine.1, hLine.2, hRet, hDf, hTarget, cur, ?_, ?_, ?_⟩
      · intro v inner r ch
        obtain ⟨inFs, inRet, inRd, inAway, inCnt, inBud, _, _⟩ := lineInnerInfo v inner r ch
        have pIn : ChatPersistent l entry inner.mem := ch.memory ▸ pLink
        have stdioIn : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } := ch.memory ▸ stdioLink
        cases hf : first with
        | false =>
          simp only [dc, hf, Bool.false_eq_true, ↓reduceIte]
          exact pIn.writerEntryAway stdioIn (ch.memory ▸ curLink.trans (curSetup.trans cur))
            (ch.memory ▸ spLink.trans (spSetup.trans hSp)) (ch.file.trans hFile) inFs (d := off + 48) (by omega) (by omega)
            (ch.stack.trans childSlotEq) inRet.2 inRd inAway inCnt inBud
        | true =>
          simp only [dc, hf, ↓reduceIte]
          have rm := pIn.firstProbeRoomAway stdioIn (ch.memory ▸ curLink.trans (curSetup.trans cur))
            (ch.memory ▸ spLink.trans (spSetup.trans hSp)) (ch.file.trans hFile) inFs (d := off + 48) (by omega) (by omega)
            (ch.stack.trans childSlotEq) inRet inRd inAway inCnt inBud
          have hCtxEq : dc.firstCtx inner = ⟨inner, l, sp, inner.mem⟩ := by
            unfold Fwritex.DirectContext.firstCtx; dsimp only [dc]; rw [ch.memory]
          change FirstProbe.Room (dc.firstCtx inner); rw [hCtxEq]; exact rm
      · intro v inner r ch
        obtain ⟨inFs, _, _, _, _, _, _, _⟩ := lineInnerInfo v inner r ch
        have pIn : ChatPersistent l entry inner.mem := ch.memory ▸ pLink
        have stdioIn : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } := ch.memory ▸ stdioLink
        cases hf : first with
        | false =>
          simp only [dc, hf, Bool.false_eq_true, ↓reduceIte]
          intro i hi rr hrr
          have sNat : (StackWords.slot d i).toNat = d.rsp.toNat - 8 * i.val := wWin.at_ (by omega)
          have hB := writeRequest_footprint_bound_pw pIn (Nat.le_refl (off + 48)) (by omega)
            (ch.stack.trans childSlotEq) (ch.file.trans hFile) inFs rr hrr
          exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
        | true =>
          simp only [dc, hf, ↓reduceIte]
          intro probeBefore m0 deep io sub i hi rr hrr
          have sNat : (StackWords.slot d i).toNat = d.rsp.toNat - 8 * i.val := wWin.at_ (by omega)
          rcases List.mem_append.mp hrr with hSw | hDeep
          · have wf := stdoutWrites_facts_pw pIn (ch.file.trans hFile) (d := off + 48) (by omega) (by omega) (ch.stack.trans childSlotEq) rr hSw
            apply pIn.window.injective.apart (by omega) wf.2.2
            rcases wf.2.1 with ⟨_, hHiR⟩ | hO
            · rw [ch.stack, childSlotNat] at hHiR; exact .inr (by dsimp only; omega)
            · have : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
              have := hO.2; dsimp only at this; exact .inr (by dsimp only; omega)
          · obtain ⟨pDeep, _, _, _, _, rspDeep, deepFs, _, _, _, _, _, _⟩ :=
              firstProbePrefix_state (a := dc.firstCtx inner) pIn stdioIn
                (ch.file.trans hFile) inFs (d := off + 48) (by omega) (by omega) (ch.stack.trans childSlotEq) io sub
            have hB := writeRequest_footprint_bound_pw pDeep (by omega : off + 48 ≤ off + 48 + 32) (by omega)
              rspDeep (sub.file.trans (ch.file.trans hFile)) deepFs rr hDeep
            exact pIn.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
      · intro v inner mid rs r ch body hFull
        obtain ⟨pM, stdioM, _, _, _, _, _, spM, _, hReset⟩ := linePostState r ch body
        obtain ⟨f40, f56, f32, _⟩ := hReset hFull
        have viewM : Memory.space mid.store = Memory.space d.mem := by simp [Memory.space, spM]
        have leftEq : (Fwritex.lineLeft d).toNat = bs.length - Fwritex.lineCount d := by
          rw [Output.Fwritex.leftNat, hCntNat]
        have hAfterEq : Fwritex.lineAfter d = Fwritex.src d + BitVec.ofNat 64 (Fwritex.lineCount d) := by
          unfold Fwritex.lineAfter Fwritex.lineLength; rfl
        have hFitsRest : (Fwritex.lineLeft d).toNat ≤ (field mid.store stdout 32 64 - Fwritex.writePos d mid.store).toNat := by
          rw [leftEq, f32, show Fwritex.writePos d mid.store = 0x417c08 by unfold Fwritex.writePos; rw [hFile]; exact f40]
          have : ((0x417c08 + 1024 : BitVec 64) - 0x417c08).toNat = 1024 := by decide
          rw [this]
          have hCap1024 : (field (Fwritex.setup d) stdout 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat ≤ 1024 := by
            rcases setupRep.writeBounds with ⟨hb0, hp0, he0⟩ | ⟨wb1, wb2, wb3, wb4⟩
            · have : Fwritex.writePos d (Fwritex.setup d) = 0 := by unfold Fwritex.writePos; rw [hFile]; exact hp0
              rw [he0, this, BitVec.sub_self]; simp
            · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
              have hCap : FileKind.stdout.capacity = 1024 := rfl
              rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
              have hSub : (field (Fwritex.setup d) stdout 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat =
                  (field (Fwritex.setup d) stdout 32 64).toNat - (Fwritex.writePos d (Fwritex.setup d)).toNat := by
                unfold Fwritex.writePos; rw [hFile]; exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr wb3)
              unfold Fwritex.writePos at hSub ⊢; rw [hFile] at hSub ⊢; omega
          omega
        have hSrcRestRd : Readable mid.store (Fwritex.lineAfter d) (Fwritex.lineLeft d).toNat := by
          rw [hAfterEq, leftEq]
          have hULim : Memory.userLimit < 2 ^ 64 := by decide
          have hAddNat : (Fwritex.src d + BitVec.ofNat 64 (Fwritex.lineCount d)).toNat =
              (Fwritex.src d).toNat + Fwritex.lineCount d := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have h1 := hSrcRead.1
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hSubRd : Readable d.mem (Fwritex.src d + BitVec.ofNat 64 (Fwritex.lineCount d)) (bs.length - Fwritex.lineCount d) :=
            hSrcRead.sub (by rw [hAddNat]; omega) (by rw [hAddNat]; omega)
          exact ⟨hSubRd.1, Accessible.of_space' viewM hSubRd.2⟩
        have hSrcRestAway : PieceSrcAway entry d.rsp (Fwritex.lineAfter d) (Fwritex.lineLeft d).toNat := by
          rw [hAfterEq, leftEq]; exact hSrcAway.sub (by omega)
        obtain ⟨hCp, hBf, hSt⟩ := copyGeomOf pM stdioM.staticOut viewM hSrcRestRd hSrcRestAway hFitsRest
        exact ⟨hCp, hBf, hSt⟩
    refine ⟨hQuiet, by rw [hCtx]; exact ⟨⟨rfl, rfl⟩, hLineReady⟩,
      by rw [hCtx]; change (Fwritex.count d).toNat ≤ limit; rw [hCntNat]; exact hLen, ?_⟩
    intro o rs hPost
    rw [hCtx] at hPost
    have hPost0 := hPost
    obtain ⟨hAbi, df, _, v, inner, mid, native, r, _, ch, body, res, eqO, elapsed⟩ := hPost
    obtain ⟨pM, stdioM, inputM, spentM, succM, sbkM, curM, spM, fsM, hResetM⟩ := linePostState r ch body
    have hState : StdoutWriterPost l entry H d remaining o ∧ SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
      cases res with
      | failed hZeroMid _ hStoreNative =>
        have hClearFalse : ¬ clearFile stdout o.store := by
          intro hClearO
          have hClearM : clearFile stdout mid.store := by
            unfold clearFile at hClearO ⊢
            rwa [memLoad_afterTimers_pw elapsed stdout 32, hStoreNative] at hClearO
          have hFailBit : memLoad mid.store stdout 32 &&& 32#32 ≠ 0 := by
            have hLineNz : Fwritex.lineLength d ≠ 0 := fun hz =>
              hLine.2 (by have := congrArg BitVec.toNat hz; rwa [Output.Fwritex.lineNat] at this)
            have pIn : ChatPersistent l entry inner.mem := ch.memory ▸ pLink
            have stdioIn : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := inner.mem } := ch.memory ▸ stdioLink
            cases hf : first with
            | false =>
              simp only [dc, hf, Bool.false_eq_true, ↓reduceIte] at body
              exact pipeWrite_fail_flag_pw (ch.file.trans hFile) (ch.count.symm ▸ hLineNz) stdioIn.staticOut pIn body hZeroMid
            | true =>
              simp only [dc, hf, ↓reduceIte] at body
              obtain ⟨_, _, _, _, inner2, mid2, _, _, _, _, io2, ch2, wp2, hRax2, el2, _, _⟩ := body
              obtain ⟨inFs, _, _, _, _, _, _, _⟩ := lineInnerInfo v inner r ch
              obtain ⟨pIn2, stdioIn2, _, _, _, _, _, _, _, _, _, _, _⟩ :=
                firstProbePrefix_state (a := dc.firstCtx inner) pIn stdioIn
                  (ch.file.trans hFile) inFs (d := off + 48) (by omega) (by omega) (ch.stack.trans childSlotEq) io2 ch2
              rw [memLoad_afterTimers_pw el2 stdout 32]
              exact pipeWrite_fail_flag_pw (ch2.file.trans (ch.file.trans hFile)) ((ch2.count.trans ch.count).symm ▸ hLineNz) stdioIn2.staticOut pIn2 wp2 (hRax2 ▸ hZeroMid)
          exact hFailBit hClearM
        have hSuccFail : SuccessfulBytes (formatterSink l) stdout bs d.mem o.store :=
          fun hClearO => (hClearFalse hClearO).elim
        have pO := (hStoreNative.symm ▸ pM).afterTimers elapsed
        have stdioO := Loop.stdioAfterTimers (hStoreNative.symm ▸ stdioM) elapsed
        have inputO := Guide.windowAfterTimers elapsed (hStoreNative.symm ▸ inputM)
        have spentO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l d.mem + (Fwritex.count d).toNat := by
          rw [Guide.spentAfterTimers l elapsed, hStoreNative, hCntNat]; omega
        have sbkO : StdoutBytesKept entry d.rsp d.mem o.store :=
          (hStoreNative.symm ▸ sbkM).trans (fun x _ _ _ _ _ => memByte_afterTimers_pw elapsed x)
        refine ⟨⟨pO, stdioO, inputO, spentO, sbkO.above p (by omega),
          (current_afterTimers_pw elapsed).trans (hStoreNative.symm ▸ curM),
          elapsed.memory.1.trans (hStoreNative.symm ▸ spM),
          fun hz => by rw [hz] at hCntNat; simp at hCntNat; omega,
          sbkO, (fs_afterTimers_pw elapsed).trans (hStoreNative.symm ▸ fsM)⟩, hSuccFail⟩
      | sent hFull hCopy =>
        dsimp only [dc] at hCopy
        obtain ⟨f40, f56, f32, hPendM0⟩ := hResetM hFull
        have leftEq : (Fwritex.lineLeft d).toNat = bs.length - Fwritex.lineCount d := by
          rw [Output.Fwritex.leftNat, hCntNat]
        have hAfterEq : Fwritex.lineAfter d = Fwritex.src d + BitVec.ofNat 64 (Fwritex.lineCount d) := by
          unfold Fwritex.lineAfter Fwritex.lineLength; rfl
        have hWposM : Fwritex.writePos d mid.store = 0x417c08 := by
          unfold Fwritex.writePos; rw [hFile]; exact f40
        have hLeftLe1024 : (Fwritex.lineLeft d).toNat ≤ 1024 := by
          have hCap1024 : (field (Fwritex.setup d) stdout 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat ≤ 1024 := by
            rcases setupRep.writeBounds with ⟨_, hp0, he0⟩ | ⟨wb1, _, wb3, wb4⟩
            · have : Fwritex.writePos d (Fwritex.setup d) = 0 := by unfold Fwritex.writePos; rw [hFile]; exact hp0
              rw [he0, this, BitVec.sub_self]; simp
            · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
              have hCap : FileKind.stdout.capacity = 1024 := rfl
              rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
              have hSub : (field (Fwritex.setup d) stdout 32 64 - Fwritex.writePos d (Fwritex.setup d)).toNat =
                  (field (Fwritex.setup d) stdout 32 64).toNat - (Fwritex.writePos d (Fwritex.setup d)).toNat := by
                unfold Fwritex.writePos; rw [hFile]; exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr wb3)
              unfold Fwritex.writePos at hSub ⊢; rw [hFile] at hSub ⊢; omega
          omega
        have hFitsCp : (Fwritex.lineLeft d).toNat ≤ (field mid.store (Fwritex.fp d) 32 64 - Fwritex.writePos d mid.store).toNat := by
          rw [hFile, f32, hWposM, show ((0x417c08 + 1024 : BitVec 64) - 0x417c08).toNat = 1024 by decide]
          exact hLeftLe1024
        have hLinkAp : Apart mid.store (Fwritex.childSlot d) 8 (Fwritex.fp d) Musl.Stdio.fileBytes := by
          rw [hFile]
          have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
          exact pM.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
        have hBufAp : Apart mid.store (Fwritex.writePos d mid.store) (Fwritex.lineLeft d).toNat (Fwritex.fp d) Musl.Stdio.fileBytes := by
          rw [hFile, hWposM]
          have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ (0x417c08 : BitVec 64).toNat := by decide
          have hULim : (0x417c08 : BitVec 64).toNat + 1024 ≤ Memory.userLimit := by decide
          exact pM.window.injective.apart (by change (0x417c08 : BitVec 64).toNat + _ ≤ _; omega) (by decide)
            (.inr (by dsimp only; exact hOutEnd))
        have hStream := hCopy.stream (hFile.symm ▸ pM.stdoutAccess stdioM.staticOut) hLinkAp hBufAp
          (hFile.symm ▸ stdioM.staticOut) (.inl rfl) hFitsCp
        rw [hFile] at hStream
        have hCpFr := hCopy.frame
        obtain ⟨_, eqCp⟩ := hCpFr.eq
        have spCp : native.store.currentSpace? = mid.store.currentSpace? := by rw [eqCp]; rfl
        have curCp : native.store.current = mid.store.current := by rw [eqCp]
        have fsCp : native.store.fileSystem = mid.store.fileSystem := by rw [eqCp]
        have pipesCp : native.store.pipes = mid.store.pipes := by rw [eqCp]
        have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
          have hE : Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
            rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega
          rw [hE]; exact p.window.at_ (by decide : 2185 ≤ 32712)
        have hCpW : ∀ w ∈ Fwritex.copyTailWrites d (Fwritex.writePos d mid.store) (Fwritex.lineLeft d),
            StdoutWriteRange w ∧ ChatLocalWrite entry w ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
            NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧ w.1.toNat + w.2 ≤ d.rsp.toNat := by
          intro w hw
          simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · have bf := pM.belowChatSp_facts (w := (Fwritex.childSlot d, 8)) (k := off + 48) (by omega) (by omega) (by dsimp only; omega) childSlotEq
            exact ⟨.inl ⟨bf.2.2.2.1, bf.2.2.2.2⟩, bf.1, bf.2.1, bf.2.2.1, by dsimp only; omega⟩
          · rw [hWposM]
            have hInBuf : Within (0x417c08, (Fwritex.lineLeft d).toNat) (0x417c00, 1032) := by
              unfold Within; dsimp only; have : (0x417c00 : BitVec 64).toNat = 0x417c00 := rfl
              have : (0x417c08 : BitVec 64).toNat = 0x417c08 := rfl; omega
            have hBufEnd : (0x417c00 : BitVec 64).toNat + 1032 ≤ 0x419000 := by decide
            have hW2 := hInBuf.2; dsimp only at hW2
            exact ⟨.inr (.inr (.inl hInBuf)), .inr (.inr (.inr (.inr (.inr (.inl hInBuf))))),
              NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInBuf (by unfold NumDisjoint; decide),
              .inr (by dsimp only; omega), by dsimp only; omega⟩
          · rw [hFile]
            have hInOut : Within (stdout + 40, 8) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
            have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
            have hW2 := hInOut.2; dsimp only at hW2
            exact ⟨.inr (.inl hInOut), .inr (.inr (.inl hInOut)),
              NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hInOut (by unfold NumDisjoint; decide),
              .inr (by dsimp only; omega), by dsimp only; omega⟩
        have pNat : ChatPersistent l entry native.store :=
          pM.afterLocalWrites hCpFr (fun w hw => (hCpW w hw).2.1) (fun w hw => (hCpW w hw).2.2.1) (fun w hw => (hCpW w hw).2.2.2.1)
        have inputNat : PipeInputWindow l { l.initial with external := native.store } remaining :=
          pipeInputWindow_of_writes_pw pM stdioM.staticIn inputM spCp
            (by simp only [KernelData.pipe?, pipesCp]) (fun w hw => (hCpW w hw).1) hCpFr.bytes
        have errEqCp : Musl.Stdio.pending native.store stderr = Musl.Stdio.pending mid.store stderr := by
          have errDisj : ∀ offE ∈ [40, 56], field native.store stderr offE 64 = field mid.store stderr offE 64 := by
            intro offE ho
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
            have hLo : (stderr + BitVec.ofNat 64 offE).toNat + 8 ≤ 0x419000 := by rcases ho with rfl | rfl <;> decide
            have hSub : Within (stderr + BitVec.ofNat 64 offE, 8) (stderr, Musl.Stdio.fileBytes) := by
              rcases ho with rfl | rfl <;> (unfold Within; decide)
            apply hCpFr.load (Nat.le_trans hLo (by decide))
            intro w hw
            rcases (hCpW w hw).1 with hSt | hO | hB | hE
            · exact pM.window.injective.apart (Nat.le_trans hLo (by decide)) hSt.2 (.inl (by dsimp only; omega))
            · exact pM.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hO.2 (by decide))
                (NumDisjoint.within hSub hO (by unfold NumDisjoint; decide))
            · exact pM.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hB.2 (by decide))
                (NumDisjoint.within hSub hB (by unfold NumDisjoint; decide))
            · exact pM.window.injective.apart (Nat.le_trans hLo (by decide)) (Nat.le_trans hE.2 (by decide))
                (NumDisjoint.within hSub hE (by unfold NumDisjoint; decide))
          unfold Musl.Stdio.pending; rw [errDisj 40 (by decide), errDisj 56 (by decide)]
        have spentNat : Loop.pipeSpent l native.store = Loop.pipeSpent l mid.store + (Fwritex.lineLeft d).toNat := by
          change (Spec.Llama2c.pipeBytes { l.initial with external := native.store } l.ports.sink).length +
            Musl.Stdio.pending native.store stdout + Musl.Stdio.pending native.store stderr =
            (Spec.Llama2c.pipeBytes { l.initial with external := mid.store } l.ports.sink).length +
            Musl.Stdio.pending mid.store stdout + Musl.Stdio.pending mid.store stderr + (Fwritex.lineLeft d).toNat
          simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesCp, hStream.2, errEqCp]; omega
        have spentNatLe : Loop.pipeSpent l native.store ≤ Loop.pipeSpent l d.mem + bs.length := by
          rw [spentNat, leftEq]; omega
        have stdinNat : StdinWindow l { l.initial with external := native.store } := by
          obtain ⟨n, hn⟩ := stdioM.input
          exact ⟨n, pipeInputWindow_of_writes_pw pM stdioM.staticIn hn spCp
            (by simp only [KernelData.pipe?, pipesCp]) (fun w hw => (hCpW w hw).1) hCpFr.bytes⟩
        have stdioNat : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := native.store } :=
          stdioInv_of_stdout_update stdioM pM spCp (pipeFrame_of_kept_pw stdioM.pipes hCpFr)
            hStream.1 stdinNat (by change Loop.pipeSpent l native.store ≤ Spec.Llama2c.outMax; omega)
            (fun w hw => (hCpW w hw).1) hCpFr.bytes
        have sbkCp : StdoutBytesKept entry d.rsp mid.store native.store :=
          StdoutBytesKept.of_bytes pM hCpFr.bytes
            (fun w hw => StdoutBytesKept.of_local_stdout (hCpW w hw).2.1 (hCpW w hw).1 (hCpW w hw).2.2.2.2) (by omega)
        -- `SuccessfulBytes` for the copied suffix (`bs.drop (lineCount d)`)
        have succCp : SuccessfulBytes (formatterSink l) stdout (bs.drop (Fwritex.lineCount d)) mid.store native.store := by
          intro hClearN
          have flEq : memLoad native.store stdout 32 = memLoad mid.store stdout 32 := by
            apply hCpFr.load (by decide)
            intro w hw
            rcases (hCpW w hw).1 with hSt | hO | hB | hE
            · have hOut4 : stdout.toNat + 4 ≤ 0x419000 := by decide
              exact pM.window.injective.apart (by decide) hSt.2 (.inl (by dsimp only; omega))
            · simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl
              · have hOutEnd : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
                have := hO.2; dsimp only at this; omega
              · rw [hWposM] at hO; have := hO.2; dsimp only at this
                have hOutLt : stdout.toNat + Musl.Stdio.fileBytes < (0x417c08 : BitVec 64).toNat := by decide
                omega
              · rw [hFile]; exact pM.window.injective.apart (by decide) (by decide) (.inl (by decide))
            · exact pM.window.injective.apart (by decide) (Nat.le_trans hB.2 (by decide))
                (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hB (by unfold NumDisjoint; decide))
            · exact pM.window.injective.apart (by decide) (Nat.le_trans hE.2 (by decide))
                (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hE (by unfold NumDisjoint; decide))
          refine ⟨by unfold clearFile at hClearN ⊢; rwa [flEq] at hClearN, ?_⟩
          change pipeContents l stdout native.store = pipeContents l stdout mid.store ++ bs.drop (Fwritex.lineCount d)
          unfold pipeContents
          have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := native.store } l.ports.sink =
              Spec.Llama2c.pipeBytes { l.initial with external := mid.store } l.ports.sink := by
            simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesCp]
          have b56 : field native.store stdout 56 64 = 0x417c08 := by
            have hEq56 : field native.store stdout 56 64 = field mid.store stdout 56 64 := by
              apply hCpFr.load (by decide)
              intro w hw
              simp only [Fwritex.copyTailWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl | rfl
              · have h56Lo : (stdout + BitVec.ofNat 64 56).toNat + 8 ≤ 0x419000 := by decide
                exact pM.window.injective.apart (by decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
              · rw [hWposM]
                have hBufLim : (0x417c08 : BitVec 64).toNat + 1024 ≤ Memory.userLimit := by decide
                have h56Buf : (stdout + BitVec.ofNat 64 56).toNat + 8 ≤ (0x417c08 : BitVec 64).toNat := by decide
                exact pM.window.injective.apart (by decide) (by dsimp only; omega) (.inl (by dsimp only; omega))
              · rw [hFile]; exact pM.window.injective.apart (by decide) (by decide) (.inr (by decide))
            exact hEq56.trans f56
          rw [pbEq, hStream.2, hPendM0, Nat.zero_add, b56]
          simp only [WriteRequest.chunk, List.ofFn_zero, List.append_nil]
          apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := mid.store } l.ports.sink ++ ·)
          apply List.ext_getElem
          · simp only [List.length_ofFn, List.length_drop]; exact leftEq
          · intro i hi1 hi2
            have hiL : i < (Fwritex.lineLeft d).toNat := by simpa only [List.length_ofFn] using hi1
            simp only [List.getElem_ofFn, List.getElem_drop, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            have hCpB := hCopy.bytes i hiL
            rw [hWposM, hAfterEq] at hCpB
            have hAtMid : memByte mid.store (Fwritex.src d + BitVec.ofNat 64 (Fwritex.lineCount d) + BitVec.ofNat 64 i) =
                memByte d.mem (Fwritex.src d + BitVec.ofNat 64 (Fwritex.lineCount d + i)) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              exact hSrcAway.bytes_kept sbkM (Fwritex.lineCount d + i) (by rw [leftEq] at hiL; omega)
            have hiBs : Fwritex.lineCount d + i < bs.length := by rw [leftEq] at hiL; omega
            have hGet := congrArg (fun xs : List UInt8 => xs[Fwritex.lineCount d + i]?) hSrcChunkEq
            rw [List.getElem?_eq_getElem hiBs] at hGet
            simp only [WriteRequest.chunk, hCntNat, List.getElem?_ofFn, hiBs, ↓reduceDIte,
              BitVec.ofNat_toNat, BitVec.setWidth_eq, Option.some.injEq] at hGet
            rw [← hGet]
            apply UInt8.eq_of_toBitVec_eq
            exact memLoad8_eq_of_memByte_eq (hCpB.trans hAtMid)
        have expQuiet : SuccessfulBytes (formatterSink l) stdout [] native.store o.store := by
          intro hClearO
          have flEq := memLoad_afterTimers_pw elapsed stdout 32
          refine ⟨by unfold clearFile at hClearO ⊢; rwa [← flEq], ?_⟩
          change pipeContents l stdout o.store = pipeContents l stdout native.store ++ []
          rw [List.append_nil]; unfold pipeContents
          have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.sink =
              Spec.Llama2c.pipeBytes { l.initial with external := native.store } l.ports.sink := by
            simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipes_afterTimers_pw elapsed]
          have e40 : field o.store stdout 40 64 = field native.store stdout 40 64 := memLoad_afterTimers_pw elapsed (stdout + 40) 64
          have e56 : field o.store stdout 56 64 = field native.store stdout 56 64 := memLoad_afterTimers_pw elapsed (stdout + 56) 64
          have pEq : Musl.Stdio.pending o.store stdout = Musl.Stdio.pending native.store stdout := by
            unfold Musl.Stdio.pending; rw [e40, e56]
          rw [pbEq, pEq, e56]
          apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := native.store } l.ports.sink ++ ·)
          apply List.ext_getElem
          · simp [WriteRequest.chunk]
          · intro i _ _
            simp only [WriteRequest.chunk, List.getElem_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
            apply UInt8.eq_of_toBitVec_eq
            exact memLoad8_eq_of_memByte_eq (memByte_afterTimers_pw elapsed _)
        have hSuccAll : SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
          have h1 := (succM.append succCp).append expQuiet
          simpa [List.take_append_drop] using h1
        have sbkO : StdoutBytesKept entry d.rsp d.mem o.store :=
          (sbkM.trans sbkCp).trans (fun x _ _ _ _ _ => memByte_afterTimers_pw elapsed x)
        refine ⟨⟨pNat.afterTimers elapsed, Loop.stdioAfterTimers stdioNat elapsed,
          Guide.windowAfterTimers elapsed inputNat,
          by rw [Guide.spentAfterTimers l elapsed, hCntNat]; exact spentNatLe,
          sbkO.above p (by omega),
          (current_afterTimers_pw elapsed).trans (curCp.trans curM),
          elapsed.memory.1.trans (spCp.trans spM),
          fun hz => by rw [hz] at hCntNat; simp at hCntNat; omega,
          sbkO, (fs_afterTimers_pw elapsed).trans (fsCp.trans fsM)⟩, hSuccAll⟩
    exact ⟨hAbi, df, hState.2, hCont o hState.1 (fun hAl =>
      stdoutWriterSpecFull_alone_aux (key := .inr dc) hPost0 rfl hAl)
      (stdoutWriterSpecFull_proc_aux (key := .inr dc) hPost0)⟩
  -- Branch 3: pure fitting buffered write (`¬ hOv ∧ ¬ hLine`)
  · have hCtx : (stdoutWriterChoiceFull l sp limit).context .direct d = .inl (.inl d) := by
      simp only [stdoutWriterChoiceFull, hOv, hLine, ↓reduceIte]; rfl
    have hSrcSetupRd : Readable (Fwritex.setup d) (Fwritex.src d) (Fwritex.count d).toNat :=
      hCntNat ▸ setupFr.readable hSrcRead
    obtain ⟨hCpS, hBfS, hStS⟩ := copyGeomOf pSetup setupRep setupFr.space hSrcSetupRd
      (hCntNat ▸ hSrcAway) (hFile ▸ hFits)
    have hFitRoom : Fwritex.FittingRoom d := by
      refine ⟨hFitting, hLine, hRet, hDf, ?_, ?_, ?_⟩
      · exact ⟨p.window.injective,
          ⟨hCpS.linkRead.1, Accessible.of_space' setupFr.space.symm hCpS.linkRead.2⟩,
          ⟨hCpS.linkWrite.1, Accessible.of_space' setupFr.space.symm hCpS.linkWrite.2.1,
            fun y hy => Apart.of_space' setupFr.space.symm (hCpS.linkWrite.2.2 y hy)⟩,
          hCntNat ▸ hSrcRead,
          ⟨hCpS.dest.1, Accessible.of_space' setupFr.space.symm hCpS.dest.2.1,
            fun y hy => Apart.of_space' setupFr.space.symm (hCpS.dest.2.2 y hy)⟩,
          hCpS.separate, hCpS.linkDest, Apart.of_space' setupFr.space.symm hCpS.linkSource⟩
      · exact Apart.of_space' setupFr.space.symm hBfS
      · intro i; exact Apart.of_space' setupFr.space.symm (hStS i)
    refine ⟨hQuiet, by rw [hCtx]; exact ⟨⟨rfl, rfl⟩, hFitRoom⟩,
      by rw [hCtx]; change (Fwritex.count d).toNat ≤ limit; rw [hCntNat]; exact hLen, ?_⟩
    intro o rs hPost
    rw [hCtx] at hPost
    have hPost0 := hPost
    obtain ⟨_, df, native, hFitPost, eqO, elapsed⟩ := hPost
    obtain ⟨pN, stdioN, inputN, spentN, flagN, pipeN, _, sbkN⟩ :=
      stdoutFitting_state p stdio input hFile hoff1 (by omega) hRsp hFitRoom hFitPost (by rw [hCntNat]; exact hBudget)
    have hAbi : d.Returns o := eqO ▸ hFitPost.abi
    have sbkO : StdoutBytesKept entry d.rsp d.mem o.store :=
      sbkN.trans (fun x _ _ _ _ _ => memByte_afterTimers_pw elapsed x)
    obtain ⟨_, eqFit⟩ := hFitPost.frame.eq
    have curO : o.store.current = d.mem.current :=
      (current_afterTimers_pw elapsed).trans (by rw [eqFit])
    have spO : o.store.currentSpace? = d.mem.currentSpace? :=
      elapsed.memory.1.trans (by rw [eqFit]; rfl)
    have fsO : o.store.fileSystem = d.mem.fileSystem :=
      (fs_afterTimers_pw elapsed).trans (by rw [eqFit])
    have hSucc : SuccessfulBytes (formatterSink l) stdout bs d.mem o.store := by
      intro hClearO
      have flO : memLoad o.store stdout 32 = memLoad d.mem stdout 32 :=
        (memLoad_afterTimers_pw elapsed stdout 32).trans flagN
      refine ⟨by unfold clearFile at hClearO ⊢; rwa [flO] at hClearO, ?_⟩
      change pipeContents l stdout o.store = pipeContents l stdout d.mem ++ bs
      have pipeEl : pipeContents l stdout o.store = pipeContents l stdout native.store := by
        unfold pipeContents
        have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := o.store } l.ports.sink =
            Spec.Llama2c.pipeBytes { l.initial with external := native.store } l.ports.sink := by
          simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipes_afterTimers_pw elapsed]
        have e40 : field o.store stdout 40 64 = field native.store stdout 40 64 := memLoad_afterTimers_pw elapsed (stdout + 40) 64
        have e56 : field o.store stdout 56 64 = field native.store stdout 56 64 := memLoad_afterTimers_pw elapsed (stdout + 56) 64
        have pEq : Musl.Stdio.pending o.store stdout = Musl.Stdio.pending native.store stdout := by
          unfold Musl.Stdio.pending; rw [e40, e56]
        rw [pbEq, pEq, e56]
        apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := native.store } l.ports.sink ++ ·)
        apply List.ext_getElem
        · simp [WriteRequest.chunk]
        · intro i _ _
          simp only [WriteRequest.chunk, List.getElem_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          apply UInt8.eq_of_toBitVec_eq
          exact memLoad8_eq_of_memByte_eq (memByte_afterTimers_pw elapsed _)
      rw [pipeEl, pipeN, hSrcChunkEq]
    have hPostO : StdoutWriterPost l entry H d remaining o :=
      ⟨pN.afterTimers elapsed, Loop.stdioAfterTimers stdioN elapsed, Guide.windowAfterTimers elapsed inputN,
       by rw [Guide.spentAfterTimers l elapsed, spentN]; exact Nat.le_refl _,
       sbkO.above p (by omega), curO, spO,
       fun _ => (memLoad_afterTimers_pw elapsed stdout 32).trans flagN, sbkO, fsO⟩
    exact ⟨hAbi, df, hSucc, hCont o hPostO (fun hAl =>
      stdoutWriterSpecFull_alone_aux (key := .inl (.inl d)) hPost0 trivial hAl)
      (stdoutWriterSpecFull_proc_aux (key := .inl (.inl d)) hPost0)⟩

/-- Any `Fwritex.stdoutWriterSpecFull` execution preserves `TaskAlone _ l.tid`. -/
theorem stdoutWriterSpecFull_alone {l : Launch} {key : Fwritex.stdoutWriterSpecFull.Ctx}
    {o : Musl.Fmt.Print.Output} {rs}
    (hPost : Fwritex.stdoutWriterSpecFull.post key o rs)
    (hL : match key with
      | .inl (.inl _) => True
      | .inl (.inr a) => a.launch = l
      | .inr a => a.launch = l)
    (hAl : TaskAlone (match key with
      | .inl (.inl c) => c.mem
      | .inl (.inr a) => a.caller.mem
      | .inr a => a.caller.mem) l.tid) :
    TaskAlone o.store l.tid :=
  stdoutWriterSpecFull_alone_aux hPost hL hAl

/-- Any `Fwritex.stdoutWriterSpecFull` execution preserves `currentProcess?`. -/
theorem stdoutWriterSpecFull_proc {key : Fwritex.stdoutWriterSpecFull.Ctx}
    {o : Musl.Fmt.Print.Output} {rs}
    (hPost : Fwritex.stdoutWriterSpecFull.post key o rs) :
    o.store.currentProcess? = (match key with
      | .inl (.inl c) => c.mem
      | .inl (.inr a) => a.caller.mem
      | .inr a => a.caller.mem).currentProcess? :=
  stdoutWriterSpecFull_proc_aux hPost

end ProvableZdr.Llama2c.ChatLoop

