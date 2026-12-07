import ProvableZdr.Llama2c.ChatLoop.StdoutWriter
import ProvableZdr.Llama2c.ChatLoop.Output.PrintDirectionTimers
import ProvableZdr.Llama2c.ChatLoop.Prompt.GuideEntry
import ProvableZdr.Llama2c.ChatLoop.Prompt.PipeGuide
import ProvableZdr.Llama2c.ChatLoop.Assistant.Print
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeSelect
import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitTimers
import ProvableZdr.Llama2c.Musl.Fmt.Print.StringScan
import ProvableZdr.Llama2c.Musl.Stdio.PrintArgs
import ProvableZdr.Llama2c.Musl.Stdio.PrintPublicTimers

/-! timer-aware `printf` driver for chat's four stdout prompt/assistant guides:
    - rodata `CString` and `printf_core` table witnesses from `RodataAtLaunch`;
    - `ReturnTrace` → `Public.history.holds` and empty `exit`/`fault` lemmas for
      `Fwritex.stdoutWriterSpec`;
    - unified `stdoutPrintf` for `.assistant` (`"Assistant: "`) and
      `.piece ptr bs` (`"%s"`, `site.literal` / `site.bytes`) using
      `Formatter.directedPrintfWithTimers` + `Fmt.Print.dryWithin` +
      `Fmt.Print.emitContractWithTimers` + `Fwritex.stdoutWriterContract` +
      `stdoutFwritexUse`;
    - exported `guideToReadLoop` (`Guide.start` → `Fgets.block 17` with `PipeGateway`)
      and `assistantToCount` (`Assistant.guide` → `Assistant.count`). -/

namespace ProvableZdr.Llama2c.ChatLoop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Mallocng Musl.Stdio Musl.Stdio.Formats Llama2c.Calls Output
open Musl.Fmt (FileSink)
open Musl.Fmt.Print (WriterChoice WriterUse SuccessfulBytes clearFile EmitContext EmitEntry
  EmitReady LiteralInput LiteralUse LiteralSite LiteralFooter OperandReady PrefixSite PrefixUse
  PrefixFooter DataReady PayloadInput PayloadSite PayloadUse EndMemory StringArgInput
  DirectiveInput PopInput StringGeometry DryMemory DryText DryTable DryResult
  coreBase u32 u64 intMax signPtr stateWord conversionWord stringOutput parserWrites
  argumentWrites stringChanges scanScratch)

attribute [local irreducible] X86Proofs.memStore

/-! ### Small bitvector & memory utilities -/

private theorem sub_sub_ofNat_eqG (x : BitVec 64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  rw [BitVec.ofNat_add]; bv_omega

private theorem memByte_afterTimersG {k m : KernelData} (t : TimersExpired k m) (x : Ptr) :
    memByte m x = memByte k x := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem memLoad_afterTimersG {k m : KernelData} (t : TimersExpired k m) (a : Ptr) (n : Nat) :
    memLoad m a n = memLoad k a n := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem memLoad32_eq_setWidth_memLoad128 (m : KernelData) (a : Ptr) :
    memLoad m a 32 = (memLoad m a 128).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [memLoad, List.range, List.range.loop, hi]

private theorem clear8_of_32 {k : KernelData} (h : memLoad k stdout 32 &&& 32#32 = 0) :
    memLoad k stdout 8 &&& 32#8 = 0 := by
  have h8 : memLoad k stdout 8 = (memLoad k stdout 32).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [memLoad, List.range, List.range.loop, hi]
  have h32b : ∀ j < 8, (32#8).getLsbD j = (32#32).getLsbD j := by decide
  rw [h8]
  generalize memLoad k stdout 32 = v at h ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun x : BitVec 32 => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at this ⊢
  rw [h32b i hi]; exact this

private theorem memLoad32_of_memLoad128 {m m' : KernelData} {a b : Ptr}
    (h : memLoad m' b 128 = memLoad m a 128) : memLoad m' b 32 = memLoad m a 32 := by
  rw [memLoad32_eq_setWidth_memLoad128, memLoad32_eq_setWidth_memLoad128, h]

private theorem load_from_above_nat {m m' : KernelData} {lo : Nat} {a : Ptr} {bits : Nat}
    (hKeep : ∀ x : Ptr, lo ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x)
    (hLow : a.toNat + bits / 8 ≤ Memory.userLimit) (hGe : lo ≤ a.toNat) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr
  intro i hi
  have addr := toNat_add_ofNat hLow hi
  exact hKeep (a + BitVec.ofNat 64 i) (by omega) (by omega)

private theorem load_from_above {m m' : KernelData} {lo a : Ptr} {bits : Nat}
    (hKeep : ∀ x : Ptr, lo.toNat ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x)
    (hLow : a.toNat + bits / 8 ≤ Memory.userLimit) (hGe : lo.toNat ≤ a.toNat) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr
  intro i hi
  have addr := toNat_add_ofNat hLow hi
  exact hKeep (a + BitVec.ofNat 64 i) (by omega) (by omega)

private theorem load_from_above_except {m m' : KernelData} {lo ex a : Ptr} {exN bits : Nat}
    (hKeep : ∀ x : Ptr, lo.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      NumDisjoint (x, 1) (ex, exN) → memByte m' x = memByte m x)
    (hLow : a.toNat + bits / 8 ≤ Memory.userLimit) (hGe : lo.toNat ≤ a.toNat)
    (hDisj : NumDisjoint (a, bits / 8) (ex, exN)) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr
  intro i hi
  have addr := toNat_add_ofNat hLow hi
  apply hKeep (a + BitVec.ofNat 64 i) (by omega) (by omega)
  rcases hDisj with d1 | d2
  · exact .inl (by dsimp only at d1 ⊢; omega)
  · exact .inr (by dsimp only at d2 ⊢; omega)

private theorem mainBase_usrSent_eqG (entry : KernelState) :
    Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 := by
  rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega

private theorem bv_sub_sub (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  bv_omega

private theorem bv_sub_add (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  bv_omega

private theorem subWindowG {m : KernelData} {rsp : Ptr} {below above k b a : Nat}
    (w : Llama2c.Calls.Window m rsp below above)
    (hk : k + b ≤ below) (ha : a ≤ k + above) :
    Llama2c.Calls.Window m (rsp - BitVec.ofNat 64 k) b a := by
  have hLow := w.low
  have hHi := w.high
  have baseNat : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := w.at_ (by omega)
  have loEq : (rsp - BitVec.ofNat 64 k) - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (k + b) :=
    sub_sub_ofNat_eqG rsp k b
  refine ⟨by omega, by omega, ?_, ?_, w.injective⟩
  · rw [loEq]; exact w.readAt hk (by omega)
  · rw [loEq]; exact w.writeAt hk (by omega)

private theorem regionAt_of_window {m : KernelData} {rsp : Ptr} {below above k n : Nat}
    (w : Llama2c.Calls.Window m rsp below above) (hk : k ≤ below) (hn : n ≤ k) :
    Musl.Fmt.Region m (rsp - BitVec.ofNat 64 k) n :=
  ⟨w.readAt hk (by omega), w.writeAt hk hn, fun a b _ _ => w.injective a b trivial trivial⟩

private theorem savedFrame_of_load {c : Call} {B : Ptr} {m m' : KernelData}
    (s : Musl.Fmt.Print.SavedFrame c B m) (fr' : Musl.Fmt.Region m' B 336)
    (hLoad : ∀ off : Nat, 280 ≤ off → off + 8 ≤ 336 →
      memLoad m' (B + BitVec.ofNat 64 off) 64 = memLoad m (B + BitVec.ofNat 64 off) 64) :
    Musl.Fmt.Print.SavedFrame c B m' :=
  ⟨fr', s.sp,
   (hLoad 328 (by decide) (by decide)).trans s.ret,
   (hLoad 280 (by decide) (by decide)).trans s.rbx,
   (hLoad 288 (by decide) (by decide)).trans s.r12,
   (hLoad 296 (by decide) (by decide)).trans s.r13,
   (hLoad 304 (by decide) (by decide)).trans s.r14,
   (hLoad 312 (by decide) (by decide)).trans s.r15,
   (hLoad 320 (by decide) (by decide)).trans s.rbp⟩

/-! ### Rodata C-string and `printf_core` table witnesses -/

private theorem rodataCString {m : KernelData} (ro : RodataAtLaunch m)
    (ptr : Ptr) (bs : List UInt8) (n : Nat) (hLen : bs.length + 1 = n)
    (hNoZero : (0 : UInt8) ∉ bs)
    (hLo : 0x413000 ≤ ptr.toNat)
    (hHi : ptr.toNat + n ≤ 0x415de8)
    (hBytes : ∀ i : Fin n, romByte (ptr.toNat + i.val) = (bs ++ [0]).getD i.val 0) :
    CString m ptr bs := by
  refine ⟨hNoZero, ro.access ptr (bs.length + 1) hLo (hLen ▸ hHi), ?_⟩
  intro i hi
  have hi' : i < n := by simp at hi; omega
  have addr : (ptr + BitVec.ofNat 64 i).toNat = ptr.toNat + i :=
    toNat_add_ofNat (Nat.le_trans hHi (by decide)) hi'
  have byte := ro.byte (ptr + BitVec.ofNat 64 i) (by omega) (by omega)
  rw [addr, hBytes ⟨i, hi'⟩, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at byte
  simpa [memLoad] using congrArg UInt8.toBitVec byte

private theorem pieceFormatBytes : ∀ i : Fin 3,
    romByte ((0x41309d : BitVec 64).toNat + i.val) = (PrintTemplate.piece.bytes ++ [0]).getD i.val 0 := by
  decide +kernel

private theorem assistantBytes : ∀ i : Fin 12,
    romByte ((0x4130b4 : BitVec 64).toNat + i.val) = (PrintTemplate.assistant.bytes ++ [0]).getD i.val 0 := by
  decide +kernel

private theorem systemGuideBytes : ∀ i : Fin 33,
    romByte ((0x4131d8 : BitVec 64).toNat + i.val) = (systemGuide ++ [0]).getD i.val 0 := by
  decide +kernel

private theorem userGuideBytes : ∀ i : Fin 7,
    romByte ((0x4130c0 : BitVec 64).toNat + i.val) = (userGuide ++ [0]).getD i.val 0 := by
  decide +kernel

theorem pieceFormatCString {m : KernelData} (ro : RodataAtLaunch m) :
    CString m 0x41309d PrintTemplate.piece.bytes :=
  rodataCString ro 0x41309d PrintTemplate.piece.bytes 3 (by decide +kernel) (by decide +kernel) (by decide) (by decide) pieceFormatBytes

theorem assistantCString {m : KernelData} (ro : RodataAtLaunch m) :
    CString m 0x4130b4 PrintTemplate.assistant.bytes :=
  rodataCString ro 0x4130b4 PrintTemplate.assistant.bytes 12 (by decide +kernel) (by decide +kernel) (by decide) (by decide) assistantBytes

theorem guideSiteCString {m : KernelData} (ro : RodataAtLaunch m) (s : Guide.Site) :
    CString m s.literal s.bytes := by
  cases s with
  | system => exact rodataCString ro 0x4131d8 systemGuide 33 (by decide +kernel) (by decide +kernel) (by decide) (by decide) systemGuideBytes
  | first => exact rodataCString ro 0x4130c0 userGuide 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide) userGuideBytes
  | again => exact rodataCString ro 0x4130c0 userGuide 7 (by decide +kernel) (by decide +kernel) (by decide) (by decide) userGuideBytes

private theorem pointerTableLoads {m : KernelData} (ro : RodataAtLaunch m) :
    Readable m (stateWord .pointer).addr 1 ∧
      memLoad m (stateWord .pointer).addr 8 = BitVec.ofNat 8 ArgKind.pointer.code ∧
      Readable m ArgKind.pointer.entry 4 ∧
      memLoad m ArgKind.pointer.entry 32 = ArgKind.pointer.displacement ∧
      Readable m (conversionWord .pointer).addr 4 ∧
      memLoad m (conversionWord .pointer).addr 32 = (conversionWord .pointer).value := by
  have h1 : romLoad (stateWord .pointer).addr.toNat 8 = BitVec.ofNat 8 ArgKind.pointer.code := by decide +kernel
  have h2 : romLoad ArgKind.pointer.entry.toNat 32 = ArgKind.pointer.displacement := by decide +kernel
  have h3 : romLoad (conversionWord .pointer).addr.toNat 32 = (conversionWord .pointer).value := by
    unfold conversionWord Musl.Fmt.Print.ElfWord.value; decide +kernel
  exact ⟨ro.access _ 1 (by decide) (by decide),
    (ro.load _ 8 (by decide) (by decide)).trans h1,
    ro.access _ 4 (by decide) (by decide),
    (ro.load _ 32 (by decide) (by decide)).trans h2,
    ro.access _ 4 (by decide) (by decide),
    (ro.load _ 32 (by decide) (by decide)).trans h3⟩

/-! ### `ReturnTrace` history and empty `exit`/`fault` for `Fwritex.stdoutWriterSpec` -/

theorem writerTrace_replyRule {l : Launch} {f : BitVec 64} {sent : List Bytes} {rs}
    (tr : Musl.Fmt.Print.WriterTrace (formatterSink l) Fwritex.stdoutWriterSpec f sent rs) :
    ∀ r ∈ rs, replyRule r := by
  induction tr with
  | nil => intro _ h; cases h
  | @cons kind ctx d bs o log chunks rest _ _ post _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · cases kind with
      | direct => exact Fwritex.stdoutWriterHistory post r h1
      | padZero =>
        obtain ⟨_, _, _, _, wPost, _⟩ := post
        exact Fwritex.stdoutWriterHistory wPost r h1
    · exact ih r h2

theorem returnTrace_replyRule {l : Launch} {f : BitVec 64} {chunks : List Bytes} {o rs}
    (tr : Musl.Fmt.Print.ReturnTrace (formatterSink l) Fwritex.stdoutWriterSpec f chunks o rs) :
    Public.history.holds rs := by
  obtain ⟨_, _, _, wt, _⟩ := tr
  exact writerTrace_replyRule wt

theorem emitSpecWithTimers_exit_false {l : Launch} {t a tid u rs} :
    ¬ (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t).exit a tid u rs := by
  rintro ⟨kind, ctx, d, bs, prior, log, _, _, _, hExit, _⟩
  cases kind with
  | direct =>
    cases ctx with
    | inl c => exact hExit
    | inr dc => exact hExit
  | padZero =>
    obtain ⟨d', _, hE⟩ := hExit
    cases hCtx : ctx.write d' <;> simp only [hCtx] at hE
    · exact hE
    · exact hE

theorem emitSpecWithTimers_fault_false {K : Knows} {l : Launch} {t a tid u rs} :
    ¬ (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t).fault K a tid u rs := by
  rintro ⟨kind, ctx, d, bs, prior, log, _, _, _, hFault, _⟩
  cases kind with
  | direct =>
    cases ctx with
    | inl c => exact hFault
    | inr dc => exact hFault
  | padZero =>
    obtain ⟨d', _, hF⟩ := hFault
    cases hCtx : ctx.write d' <;> simp only [hCtx] at hF
    · exact hF
    · exact hF

theorem emitCoreDirection (l : Launch) (t : PrintTemplate) :
    Formatter.CoreDirection (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t) := by
  intro a v m o rs pre post
  obtain ⟨⟨rfl, rfl⟩, _, _⟩ := pre
  obtain ⟨_, _, end_, _⟩ := post
  exact end_.2.2

/-! ### Reusable stack-local and `vfprintf` state transport -/

/-- Transport `ChatPersistent`, `PipeStdioInv`, `PipeInputWindow`, `pipeSpent`,
    `SuccessfulBytes` (empty), and caller memory across any `KeptBytes` whose
    writes lie inside `[mainBase + 968 - 32712, Alloc.sp (chatCaller entry))`. -/
private theorem afterStackLocalWrites {l entry H m m' remaining} {W : List Range}
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : PipeInputWindow l { l.initial with external := m } remaining)
    (fr : KeptBytes m m' W)
    (hW : ∀ w ∈ W, (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat) :
    ChatPersistent l entry m' ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } ∧
      PipeInputWindow l { l.initial with external := m' } remaining ∧
      Loop.pipeSpent l m' = Loop.pipeSpent l m ∧
      (∀ x : Ptr, (Alloc.sp (chatCaller entry)).toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte m' x = memByte m x) ∧
      (∀ a : Ptr, ∀ bits : Nat, a.toNat + bits / 8 ≤ 0x419000 →
        memLoad m' a bits = memLoad m a bits) ∧
      SuccessfulBytes (formatterSink l) stdout [] m m' := by
  have hLow := p.window.low
  have hHi := p.window.high
  have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have tokNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
    rw [show Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3344 by
      rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega]
    exact p.window.at_ (by decide : 3344 ≤ 32712)
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [mainBase_usrSent_eqG entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have hWAll : ∀ w ∈ W, StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧ NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw
    obtain ⟨w1, w2⟩ := hW w hw
    have hInLim : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    exact ⟨.inl ⟨by omega, by omega⟩,
      .inl ⟨32712, 3352, by decide, by decide, w1, by omega, .inl (by dsimp only; omega)⟩,
      .inl (by dsimp only; omega), .inr (by dsimp only; omega), by omega, by omega⟩
  have spEq : m'.currentSpace? = m.currentSpace? := by obtain ⟨_, eq⟩ := fr.eq; rw [eq]; rfl
  have pipesEq : m'.pipes = m.pipes := by obtain ⟨_, eq⟩ := fr.eq; rw [eq]
  have view : Memory.space m' = Memory.space m := fr.space
  have loadLo : ∀ a : Ptr, ∀ bits : Nat, a.toNat + bits / 8 ≤ 0x419000 → memLoad m' a bits = memLoad m a bits := by
    intro a bits hle
    apply fr.load (Nat.le_trans hle (by decide))
    intro w hw
    have wa := hWAll w hw
    exact p.window.injective.apart (Nat.le_trans hle (by decide)) wa.2.2.2.2.2 (.inl (by dsimp only; omega))
  have oldOut : FileRep m stdout .stdout := stdio.staticOut
  have outRep' : FileRep m' stdout .stdout :=
    oldOut.words (fr.readable oldOut.readable) (fr.writable oldOut.writable)
      (fr.readable oldOut.bufRead) (fr.writable oldOut.bufWrite)
      (fun off bits hm => by
        have fit := repWordsFit _ hm
        have hOut : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        have aEq := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (Nat.le_trans hOut (by decide)) (by omega : off < Musl.Stdio.fileBytes)
        exact loadLo _ _ (by rw [aEq]; omega))
  have inputOf {rem : List UInt8} (inp : PipeInputWindow l { l.initial with external := m } rem) :
      PipeInputWindow l { l.initial with external := m' } rem := by
    have inRep : FileRep m stdin .stdin := stdio.staticIn
    have h8 : field m' stdin 8 64 = field m stdin 8 64 := loadLo _ _ (by decide)
    have h16 : field m' stdin 16 64 = field m stdin 16 64 := loadLo _ _ (by decide)
    obtain ⟨xs, bytes, queue⟩ := inp
    refine ⟨xs, ⟨?_, ?_, ?_⟩, ?_⟩
    · change (field m' stdin 16 64).toNat = (field m' stdin 8 64).toNat + xs.length
      rw [h8, h16]; exact bytes.extent
    · intro ne; change Readable m' (field m' stdin 8 64) xs.length; rw [h8]
      exact fr.readable (bytes.readable ne)
    · intro i hi; change memLoad m' (field m' stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
      have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := bytes.extent
      have hB := ChatPersistent.stdinLiveByteBound inRep (by omega : (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat)
      exact (loadLo _ 8 hB).trans (bytes.bytes i hi)
    · simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq] using queue
  have spentEq : Loop.pipeSpent l m' = Loop.pipeSpent l m := by
    have o40 : field m' stdout 40 64 = field m stdout 40 64 := loadLo _ _ (by decide)
    have o56 : field m' stdout 56 64 = field m stdout 56 64 := loadLo _ _ (by decide)
    have e40 : field m' stderr 40 64 = field m stderr 40 64 := loadLo _ _ (by decide)
    have e56 : field m' stderr 56 64 = field m stderr 56 64 := loadLo _ _ (by decide)
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
    change (Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.sink).length +
      Musl.Stdio.pending m' stdout + Musl.Stdio.pending m' stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
      Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
    unfold Musl.Stdio.pending; rw [pbEq, o40, o56, e40, e56]
  have pf' : PipeFrame l { l.initial with external := m' } := by
    obtain ⟨_, eq⟩ := fr.eq; rw [eq]
    exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have stdin' : StdinWindow l { l.initial with external := m' } := by
    obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, inputOf hn⟩
  have stdio' : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } :=
    stdioInv_of_stdout_update stdio p spEq pf' outRep' stdin' (by rw [spentEq]; exact stdio.budget)
      (fun w hw => (hWAll w hw).1) fr.bytes
  have p' : ChatPersistent l entry m' :=
    p.afterLocalWrites fr (fun w hw => (hWAll w hw).2.1) (fun w hw => (hWAll w hw).2.2.1) (fun w hw => (hWAll w hw).2.2.2.1)
  have above : ∀ x : Ptr, (Alloc.sp (chatCaller entry)).toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte m' x = memByte m x := by
    intro x hge hlt
    apply fr.bytes x hlt
    intro w hw
    have wa := hWAll w hw
    have wb := (hW w hw).2
    exact p.window.injective.apart (by omega) wa.2.2.2.2.2 (.inr (by dsimp only; omega))
  have quiet : SuccessfulBytes (formatterSink l) stdout [] m m' := by
    intro hCl
    have flEq : memLoad m' stdout 32 = memLoad m stdout 32 := loadLo _ _ (by decide)
    refine ⟨by unfold clearFile at hCl ⊢; rwa [flEq] at hCl, ?_⟩
    change pipeContents l stdout m' = pipeContents l stdout m ++ []
    rw [List.append_nil]; unfold pipeContents
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
    have o40 : field m' stdout 40 64 = field m stdout 40 64 := loadLo _ _ (by decide)
    have o56 : field m' stdout 56 64 = field m stdout 56 64 := loadLo _ _ (by decide)
    have pendEq : Musl.Stdio.pending m' stdout = Musl.Stdio.pending m stdout := by unfold Musl.Stdio.pending; rw [o40, o56]
    rw [pbEq, o56, pendEq]
    apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink ++ ·)
    apply List.ext_getElem
    · simp [WriteRequest.chunk]
    · intro i hi1 _
      simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
      apply UInt8.toBitVec_inj.mp
      rcases oldOut.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, wb4⟩
      · unfold Musl.Stdio.pending at hi1; rw [hb0, hp0] at hi1; simp at hi1
      · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
        have hCap : FileKind.stdout.capacity = 1024 := rfl
        rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
        have hBufUser : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
        have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
        have hLowB : (field m stdout 56 64).toNat + Musl.Stdio.pending m stdout ≤ Memory.userLimit := by
          unfold Musl.Stdio.pending; omega
        have aEq := toNat_add_ofNat hLowB hi1
        exact loadLo _ 8 (by change _ + 1 ≤ _; unfold Musl.Stdio.pending at hi1; omega)
  exact ⟨p', stdio', inputOf input, spentEq, above, loadLo, quiet⟩

/-- Transport `ChatPersistent`, `PipeStdioInv`, `PipeInputWindow`, and `Loop.pipeSpent`
    across a `stdout` flags-word store `memStore m stdout val` preserving `val &&& ~~~48`. -/
private theorem afterStdoutFlags {l entry H m remaining}
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : PipeInputWindow l { l.initial with external := m } remaining)
    (val : BitVec 32)
    (mask : val &&& ~~~48 = memLoad m stdout 32 &&& ~~~48) :
    let m' := memStore m stdout val
    ChatPersistent l entry m' ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } ∧
      PipeInputWindow l { l.initial with external := m' } remaining ∧
      Loop.pipeSpent l m' = Loop.pipeSpent l m ∧
      (∀ x : Ptr, 0x419000 ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x) := by
  dsimp only
  have fr := KeptBytes.store m stdout val
  have rep : FileRep m stdout .stdout := stdio.staticOut
  have acc := p.stdoutAccess rep
  obtain ⟨outRep', pendEq⟩ := stdoutFileRep_of_flags rep acc val mask
  have hW : ∀ w ∈ [(stdout, 4)], StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧ NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w := by
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have hLow := p.window.low; have hSb := p.layout.stackBase
    have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [mainBase_usrSent_eqG entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
    have hSub : Within (stdout, 4) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
    have hOutHi : stdout.toNat + 4 ≤ 0x419000 := by decide
    exact ⟨.inr (.inl hSub), .inr (.inr (.inl hSub)), by unfold NumDisjoint; decide, .inr (by dsimp only; omega)⟩
  have spEq : (memStore m stdout val).currentSpace? = m.currentSpace? := by obtain ⟨_, eq⟩ := fr.eq; rw [eq]; rfl
  have pipesEq : (memStore m stdout val).pipes = m.pipes := by obtain ⟨_, eq⟩ := fr.eq; rw [eq]
  have pf' : PipeFrame l { l.initial with external := memStore m stdout val } := by
    obtain ⟨_, eq⟩ := fr.eq; rw [eq]
    exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have errEq : Musl.Stdio.pending (memStore m stdout val) stderr = Musl.Stdio.pending m stderr := by
    have k (off : Nat) (ho : off = 40 ∨ off = 56) : field (memStore m stdout val) stderr off 64 = field m stderr off 64 := by
      have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by rcases ho with rfl | rfl <;> decide
      apply fr.load hLo
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact p.window.injective.apart hLo (by decide) (by rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide))
    unfold Musl.Stdio.pending; rw [k 40 (.inl rfl), k 56 (.inr rfl)]
  have spentEq : Loop.pipeSpent l (memStore m stdout val) = Loop.pipeSpent l m := by
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := memStore m stdout val } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
    change (Spec.Llama2c.pipeBytes _ _).length + Musl.Stdio.pending _ stdout + Musl.Stdio.pending _ stderr =
      (Spec.Llama2c.pipeBytes _ _).length + Musl.Stdio.pending _ stdout + Musl.Stdio.pending _ stderr
    rw [pbEq, pendEq, errEq]
  have inputOf {rem : List UInt8} (inp : PipeInputWindow l { l.initial with external := m } rem) :
      PipeInputWindow l { l.initial with external := memStore m stdout val } rem := by
    have inRep : FileRep m stdin .stdin := stdio.staticIn
    have h8 : field (memStore m stdout val) stdin 8 64 = field m stdin 8 64 := by
      apply fr.load (by decide); intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact p.window.injective.apart (by decide) (by decide) (by unfold NumDisjoint; decide)
    have h16 : field (memStore m stdout val) stdin 16 64 = field m stdin 16 64 := by
      apply fr.load (by decide); intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact p.window.injective.apart (by decide) (by decide) (by unfold NumDisjoint; decide)
    obtain ⟨xs, bytes, queue⟩ := inp
    refine ⟨xs, ⟨?_, ?_, ?_⟩, ?_⟩
    · change (field _ stdin 16 64).toNat = (field _ stdin 8 64).toNat + xs.length; rw [h8, h16]; exact bytes.extent
    · intro ne; change Readable _ (field _ stdin 8 64) xs.length; rw [h8]; exact fr.readable (bytes.readable ne)
    · intro i hi; change memLoad _ (field _ stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
      have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := bytes.extent
      have hlt : (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat := by omega
      have hB := ChatPersistent.stdinLiveByteBound inRep hlt
      have hEq : memLoad (memStore m stdout val) (field m stdin 8 64 + BitVec.ofNat 64 i) 8 =
          memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 := by
        apply fr.load (Nat.le_trans hB (by decide))
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        rcases inRep.readBounds with ⟨z0, z1⟩ | ⟨r1, r2, r3⟩
        · rw [z0, z1] at hlt; simp at hlt
        · have rd := bytes.readable (by intro e; simp [e] at hi)
          have aEq : (field m stdin 8 64 + BitVec.ofNat 64 i).toNat = (field m stdin 8 64).toNat + i :=
            toNat_add_ofNat rd.1 hi
          have hBufEq : (FileKind.buffer stdin .stdin).toNat = 0x4177e8 := by unfold FileKind.buffer; decide
          have hCapEq : FileKind.stdin.capacity = 1024 := rfl
          rw [hBufEq] at r1; rw [hBufEq, hCapEq] at r3
          have hSep : stdout.toNat + 4 ≤ 0x4177e8 := by decide
          exact p.window.injective.apart (Nat.le_trans hB (by decide)) (by decide) (.inr (by dsimp only; omega))
      exact hEq.trans (bytes.bytes i hi)
    · simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq] using queue
  have stdin' : StdinWindow l { l.initial with external := memStore m stdout val } := by
    obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, inputOf hn⟩
  have stdio' := stdioInv_of_stdout_update stdio p spEq pf' outRep' stdin' (by rw [spentEq]; exact stdio.budget)
    (fun w hw => (hW w hw).1) fr.bytes
  have p' := p.afterLocalWrites fr (fun w hw => (hW w hw).2.1) (fun w hw => (hW w hw).2.2.1) (fun w hw => (hW w hw).2.2.2)
  have above : ∀ x : Ptr, 0x419000 ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte (memStore m stdout val) x = memByte m x := by
    intro x hge hlt
    apply fr.bytes x hlt
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have hOutHi : stdout.toNat + 4 ≤ 0x419000 := by decide
    exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  exact ⟨p', stdio', inputOf input, spentEq, above⟩

/-- Transport `ChatPersistent`, `PipeStdioInv`, `PipeInputWindow`, and `Loop.pipeSpent`
    across `Towrite.win m stdout` when `field m stdout 32 64 = 0` (so `Musl.Stdio.pending = 0`). -/
private theorem afterTowriteWin {l entry H m remaining}
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : PipeInputWindow l { l.initial with external := m } remaining)
    (hZero : field m stdout 32 64 = 0) :
    let m' := Towrite.win m stdout
    ChatPersistent l entry m' ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m' } ∧
      PipeInputWindow l { l.initial with external := m' } remaining ∧
      Loop.pipeSpent l m' = Loop.pipeSpent l m ∧
      memLoad m' stdout 32 = memLoad m stdout 32 ∧
      (∀ x : Ptr, 0x419000 ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x) := by
  dsimp only
  have fr := Towrite.frame m stdout
  have rep : FileRep m stdout .stdout := stdio.staticOut
  have acc := p.stdoutAccess rep
  have hPend0 : Musl.Stdio.pending m stdout = 0 := by
    rcases rep.writeBounds with ⟨hb, hp, _⟩ | ⟨h1, _, h3, _⟩
    · unfold Musl.Stdio.pending; rw [hb, hp]; simp
    · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
      rw [hBuf] at h1; rw [hZero, show (0 : BitVec 64).toNat = 0 from rfl] at h3; omega
  obtain ⟨outRep', pend0'⟩ := Towrite.enabledRep acc rep
  have hLow := p.window.low; have hSb := p.layout.stackBase
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [mainBase_usrSent_eqG entry]; exact p.window.at_ (by decide : 2185 ≤ 32712)
  have hW : ∀ w ∈ Towrite.writes stdout, StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧ NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      w.1.toNat + w.2 ≤ 0x419000 := by
    intro w hw
    have outSub (hSub : Within w (stdout, Musl.Stdio.fileBytes)) :
        StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
          NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧ NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
          w.1.toNat + w.2 ≤ 0x419000 := by
      have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      have h2 := hSub.2; dsimp only at h2
      exact ⟨.inr (.inl hSub), .inr (.inr (.inl hSub)),
        NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub (by unfold NumDisjoint; decide),
        .inr (by dsimp only; omega), by omega⟩
    simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    all_goals exact outSub (by unfold Within; decide)
  have spEq : (Towrite.win m stdout).currentSpace? = m.currentSpace? := by obtain ⟨_, eq⟩ := fr.eq; rw [eq]; rfl
  have pipesEq : (Towrite.win m stdout).pipes = m.pipes := by obtain ⟨_, eq⟩ := fr.eq; rw [eq]
  have pf' : PipeFrame l { l.initial with external := Towrite.win m stdout } := by
    obtain ⟨_, eq⟩ := fr.eq; rw [eq]
    exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have errEq : Musl.Stdio.pending (Towrite.win m stdout) stderr = Musl.Stdio.pending m stderr := by
    have k (off : Nat) (ho : off = 40 ∨ off = 56) : field (Towrite.win m stdout) stderr off 64 = field m stderr off 64 := by
      have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by rcases ho with rfl | rfl <;> decide
      apply fr.load hLo
      intro w hw
      have hSub : Within w (stdout, Musl.Stdio.fileBytes) := by
        simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> (unfold Within; decide)
      exact p.window.injective.apart hLo (Nat.le_trans (hW w hw).2.2.2.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub (by rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)))
    unfold Musl.Stdio.pending; rw [k 40 (.inl rfl), k 56 (.inr rfl)]
  have spentEq : Loop.pipeSpent l (Towrite.win m stdout) = Loop.pipeSpent l m := by
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := Towrite.win m stdout } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
    change (Spec.Llama2c.pipeBytes _ _).length + Musl.Stdio.pending _ stdout + Musl.Stdio.pending _ stderr =
      (Spec.Llama2c.pipeBytes _ _).length + Musl.Stdio.pending _ stdout + Musl.Stdio.pending _ stderr
    rw [pbEq, pend0', hPend0, errEq]
  have flagEq : memLoad (Towrite.win m stdout) stdout 32 = memLoad m stdout 32 := by
    apply fr.load (by decide)
    intro w hw
    simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · have h := acc.apartAt 0 4 136 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
    · have h := acc.apartAt 0 4 8 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
    · have h := acc.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
    · have h := acc.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
  have inputOf {rem : List UInt8} (inp : PipeInputWindow l { l.initial with external := m } rem) :
      PipeInputWindow l { l.initial with external := Towrite.win m stdout } rem := by
    have inRep : FileRep m stdin .stdin := stdio.staticIn
    have kIn (off : Nat) (ho : off = 8 ∨ off = 16) : field (Towrite.win m stdout) stdin off 64 = field m stdin off 64 := by
      have hLo : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by rcases ho with rfl | rfl <;> decide
      apply fr.load hLo
      intro w hw
      have hSub : Within w (stdout, Musl.Stdio.fileBytes) := by
        simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> (unfold Within; decide)
      exact p.window.injective.apart hLo (Nat.le_trans (hW w hw).2.2.2.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub (by rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)))
    have h8 := kIn 8 (.inl rfl); have h16 := kIn 16 (.inr rfl)
    obtain ⟨xs, bytes, queue⟩ := inp
    refine ⟨xs, ⟨?_, ?_, ?_⟩, ?_⟩
    · change (field _ stdin 16 64).toNat = (field _ stdin 8 64).toNat + xs.length; rw [h8, h16]; exact bytes.extent
    · intro ne; change Readable _ (field _ stdin 8 64) xs.length; rw [h8]; exact fr.readable (bytes.readable ne)
    · intro i hi; change memLoad _ (field _ stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
      have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := bytes.extent
      have hlt : (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat := by omega
      have hB := ChatPersistent.stdinLiveByteBound inRep hlt
      have hEq : memLoad (Towrite.win m stdout) (field m stdin 8 64 + BitVec.ofNat 64 i) 8 =
          memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 := by
        apply fr.load (Nat.le_trans hB (by decide))
        intro w hw
        have hSub : Within w (stdout, Musl.Stdio.fileBytes) := by
          simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> (unfold Within; decide)
        rcases inRep.readBounds with ⟨z0, z1⟩ | ⟨r1, r2, r3⟩
        · rw [z0, z1] at hlt; simp at hlt
        · have rd := bytes.readable (by intro e; simp [e] at hi)
          have aEq : (field m stdin 8 64 + BitVec.ofNat 64 i).toNat = (field m stdin 8 64).toNat + i :=
            toNat_add_ofNat rd.1 hi
          have hBufEq : (FileKind.buffer stdin .stdin).toNat = 0x4177e8 := by unfold FileKind.buffer; decide
          have hCapEq : FileKind.stdin.capacity = 1024 := rfl
          rw [hBufEq] at r1; rw [hBufEq, hCapEq] at r3
          have hSep : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x4177e8 := by decide
          have h2 := hSub.2; dsimp only at h2
          exact p.window.injective.apart (Nat.le_trans hB (by decide)) (Nat.le_trans (hW w hw).2.2.2.2 (by decide))
            (.inr (by dsimp only; omega))
      exact hEq.trans (bytes.bytes i hi)
    · simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq] using queue
  have stdin' : StdinWindow l { l.initial with external := Towrite.win m stdout } := by
    obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, inputOf hn⟩
  have stdio' := stdioInv_of_stdout_update stdio p spEq pf' outRep' stdin' (by rw [spentEq]; exact stdio.budget)
    (fun w hw => (hW w hw).1) fr.bytes
  have p' := p.afterLocalWrites fr (fun w hw => (hW w hw).2.1) (fun w hw => (hW w hw).2.2.1) (fun w hw => (hW w hw).2.2.2.1)
  have above : ∀ x : Ptr, 0x419000 ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte (Towrite.win m stdout) x = memByte m x := by
    intro x hge hlt
    apply fr.bytes x hlt
    intro w hw
    have wb := (hW w hw).2.2.2.2
    exact p.window.injective.apart (by omega) (Nat.le_trans wb (by decide)) (.inr (by dsimp only; omega))
  exact ⟨p', stdio', inputOf input, spentEq, flagEq, above⟩

/-! ### `printf` → `vfprintf` stack-write and `va_list` helpers -/

private theorem printfExplicitWrite {c : Call} {x : Range} (hx : x ∈ Print.writes c false) :
    ∃ k : Nat, 144 ≤ k ∧ k ≤ 224 ∧ x.2 ≤ 8 ∧ x.1 = c.rsp - BitVec.ofNat 64 k := by
  rcases List.mem_append.mp hx with spill | hdr
  · obtain ⟨⟨i, z⟩, member, rfl⟩ := List.mem_map.mp spill
    refine ⟨8 * i.val, ?_, by have := i.isLt; omega, Nat.le_refl _, rfl⟩
    simp only [Print.registerSpills, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h <;> cases h <;> decide
  · simp only [Print.headerWrites, List.mem_cons, List.not_mem_nil, or_false] at hdr
    rcases hdr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨208, by decide, by decide, by dsimp only; decide, rfl⟩
    · exact ⟨200, by decide, by decide, by dsimp only; decide, rfl⟩
    · exact ⟨204, by decide, by decide, by dsimp only; decide, by change c.rsp - 208 + 4 = c.rsp - 204; bv_omega⟩
    · exact ⟨192, by decide, by decide, by dsimp only; decide, rfl⟩
    · exact ⟨224, by decide, by decide, by dsimp only; decide, rfl⟩

private theorem printfFirstArg {c inner : Call} (entry : Print.Entry c) (h : Print.Child c false inner) :
    memLoad inner.mem (Print.saveArea c + 8) 64 = word c.args 6 := by
  have addr : Print.saveArea c + 8 = StackWords.slot c (22 : Print.Slot) := by
    change c.rsp - 184 + 8 = c.rsp - 176; bv_omega
  rw [addr, h.memory]
  have initial := StackWords.save_load c entry.room (22 : Print.Slot) (Print.registerSpills c false) c.mem rfl (by
    intro x hx; simp [Print.registerSpills] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide)
  apply Eq.trans _ (show memLoad (Print.pushed c false) (StackWords.slot c (22 : Print.Slot)) 64 = word c.args 6 from initial)
  apply (Print.headerFrame c false).load (entry.room.read 22).1
  intro x hx
  have sp := (StackWords.save_kept c (Print.registerSpills c false) c.mem).space
  apply Apart.of_space' sp
  simp only [Print.headerWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (entry.firstApart 22 (by decide)).symm
  · exact entry.room.apart 22 25 (by decide)
  · exact (entry.secondApart 22 (by decide)).symm
  · exact entry.room.apart 22 24 (by decide)
  · exact entry.room.apart 22 28 (by decide)

private theorem printfDryRoom {outer c : Call} {above : Nat} (child : Print.Child outer false c)
    (w : Llama2c.Calls.Window c.mem c.rsp 1984 (above + 320))
    (hAlign : c.rsp.toNat % 16 = 8) : Vfprintf.DryRoom c := by
  have first : Vfprintf.types c = c.rsp - 344 := by unfold Vfprintf.types Vfprintf.base; bv_omega
  have second : Vfprintf.base c + 80 = c.rsp - 328 := by unfold Vfprintf.base; bv_omega
  have copyAt : Vfprintf.copy c = c.rsp - 368 := by unfold Vfprintf.copy Vfprintf.base; bv_omega
  have src : Vfprintf.source c = c.rsp + 16 := by
    rw [Vfprintf.source, child.varargs, child.stack]; change outer.rsp - 208 = outer.rsp - 224 + 16; bv_omega
  have sn : (Vfprintf.source c).toNat = c.rsp.toNat + 16 := by
    rw [src]; exact toNat_add_ofNat w.high (by omega : 16 < above + 320)
  have tail : (Vfprintf.source c + 16).toNat = c.rsp.toNat + 32 := by
    rw [src, BitVec.add_assoc]; exact toNat_add_ofNat w.high (by omega : 32 < above + 320)
  have headRead : Readable c.mem (Vfprintf.source c) 16 := w.read.sub (by rw [w.base, sn]; omega)
    (by rw [w.base, sn]; have := w.low; omega)
  have tailRead : Readable c.mem (Vfprintf.source c + 16) 8 := w.read.sub (by rw [w.base, tail]; omega)
    (by rw [w.base, tail]; have := w.low; omega)
  have away (x : Range) (last : x.1.toNat + x.2 ≤ c.rsp.toNat) :
      Apart c.mem (Vfprintf.source c) 16 x.1 x.2 ∧ Apart c.mem (Vfprintf.source c + 16) 8 x.1 x.2 := by
    have limit : x.1.toNat + x.2 ≤ Memory.userLimit := Nat.le_trans last (Nat.le_trans (Nat.le_add_right ..) w.high)
    exact ⟨w.injective.apart headRead.1 limit (.inr (by change x.1.toNat + x.2 ≤ (Vfprintf.source c).toNat; omega)),
      w.injective.apart tailRead.1 limit (.inr (by change x.1.toNat + x.2 ≤ (Vfprintf.source c + 16).toNat; omega))⟩
  have below (k n : Nat) (h : k ≤ 1984) (size : n ≤ k) : (c.rsp - BitVec.ofNat 64 k).toNat + n ≤ c.rsp.toNat := by
    rw [w.at_ h]; have := w.low; omega
  refine ⟨w.room c rfl rfl (by decide) (by omega), ?_, ?_, first ▸ w.writeAt (k := 344) (by decide) (by decide),
    second ▸ w.writeAt (k := 328) (by decide) (by decide), copyAt ▸ w.writeAt (k := 368) (by decide) (by decide),
    headRead, tailRead, ?_, ?_⟩
  · have atFirst : (Vfprintf.types c).toNat = c.rsp.toNat - 344 := (congrArg BitVec.toNat first).trans (w.at_ (k := 344) (by decide))
    rw [atFirst]; have := w.low; have := w.high; omega
  · have atSecond : (Vfprintf.base c + 80).toNat = c.rsp.toNat - 328 := (congrArg BitVec.toNat second).trans (w.at_ (k := 328) (by decide))
    rw [atSecond]; have := w.low; have := w.high; omega
  · intro x member; apply away
    rcases List.mem_append.mp member with reg | local_
    · obtain ⟨⟨i, z⟩, mem, rfl⟩ := List.mem_map.mp reg
      apply below (8 * i.val) 8 (by have := i.isLt; omega)
      simp only [Vfprintf.spills, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h | h | h | h <;> cases h <;> decide
    · simp only [Vfprintf.typeWrites, List.mem_cons, List.not_mem_nil, or_false] at local_
      rcases local_ with rfl | rfl | rfl
      · change (Vfprintf.types c).toNat + 16 ≤ _; rw [first]; exact below 344 16 (by decide) (by decide)
      · change (Vfprintf.base c + 96).toNat + 8 ≤ _; rw [show Vfprintf.base c + 96 = c.rsp - 312 by unfold Vfprintf.base; bv_omega]
        exact below 312 8 (by decide) (by decide)
      · change (Vfprintf.base c + 80).toNat + 16 ≤ _; rw [second]; exact below 328 16 (by decide) (by decide)
  · apply (away (Vfprintf.copy c, 16) _).2
    change (Vfprintf.copy c).toNat + 16 ≤ _; rw [copyAt]; exact below 368 16 (by decide) (by decide)

/-! ### `EmitEntry` builders for `.assistant` and `.piece` -/

private theorem sbk_of_stackWrites {l entry m m' W} (p : ChatPersistent l entry m)
    (fr : KeptBytes m m' W)
    (hW : ∀ w ∈ W, (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry) - 8).toNat) :
    StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) m m' ∧
    m'.currentSpace? = m.currentSpace? ∧ m'.fileSystem = m.fileSystem := by
  have hLow := p.window.low; have hHi := p.window.high
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨_, eq⟩ := fr.eq
  exact ⟨StdoutBytesKept.of_bytes p fr.bytes (fun w hw => .inl (hW w hw)) (by omega),
    by rw [eq]; rfl, by rw [eq]⟩

/-- Postcondition carried out of `printf_core` (`emitSpecWithTimers`) back to `vfprintf`:
    preserves `ChatPersistent`, `PipeStdioInv`, `PipeInputWindow`, `pipeSpent ≤ cap`,
    every byte at or above `lo` outside `(ex, exN)`, `StdoutBytesKept` outside chat's frame,
    `currentSpace?`, and `fileSystem`. -/
private def CorePost (l : Launch) (entry : KernelState) (H : HeapState)
    (lo ex : Ptr) (exN : Nat) (remaining : List UInt8) (cap : Nat) (startMem k : KernelData) : Prop :=
  ChatPersistent l entry k ∧
  PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := k } ∧
  PipeInputWindow l { l.initial with external := k } remaining ∧
  Loop.pipeSpent l k ≤ cap ∧
  (∀ x : Ptr, lo.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
    NumDisjoint (x, 1) (ex, exN) → memByte k x = memByte startMem x) ∧
  StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) startMem k ∧
  k.current = some l.tid ∧
  k.currentSpace? = startMem.currentSpace? ∧
  k.fileSystem = startMem.fileSystem

private theorem assistantEmitEntry {l entry H sp limit actual remaining}
    (p : ChatPersistent l entry actual.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := actual.mem })
    (input : PipeInputWindow l { l.initial with external := actual.mem } remaining)
    (cur : actual.mem.current = some l.tid)
    (hSp : actual.mem.currentSpace? = some sp)
    (hFile : word actual.args 7 = stdout)
    (hFmt : word actual.args 6 = 0x4130b4)
    (hFs : word actual.args 53 = 0x418078)
    (hDf : actual.args[22].get 1 = 0)
    (hRet : actual.Returnable)
    (hClear : memLoad actual.mem stdout 32 &&& 32#32 = 0)
    (hRsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000)
    (hLim1 : 11 ≤ limit) (hLim2 : limit ≤ 3072)
    (hBudget : Loop.pipeSpent l actual.mem + 11 ≤ Spec.Llama2c.outMax) :
    EmitEntry .assistant
      ⟨actual, [], [.literal assistantGuide],
        CorePost l entry H actual.rsp actual.rsp 0 remaining (Loop.pipeSpent l actual.mem + 11) actual.mem,
        stdoutWriterChoice l sp limit⟩ := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [hRsp]; exact p.window.at_ (by decide : 4000 ≤ 32712)
  have bEq : coreBase actual = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
    unfold coreBase; rw [hRsp]; exact bv_sub_sub _ 4000 328
  have bNat : (coreBase actual).toNat = (mainBase entry + 968).toNat - 4328 := by
    rw [bEq]; exact p.window.at_ (by decide : 4328 ≤ 32712)
  have bSub8 : coreBase actual - 8#64 = (mainBase entry + 968) - BitVec.ofNat 64 4336 := by
    rw [bEq]; exact bv_sub_sub _ 4328 8
  have bSub8Nat : (coreBase actual - 8#64).toNat = (mainBase entry + 968).toNat - 4336 := by
    rw [bSub8]; exact p.window.at_ (by decide : 4336 ≤ 32712)
  have hBind : Musl.Fmt.Print.Binds (Musl.Fmt.Print.segments .assistant) [] [.literal assistantGuide] := by
    change Musl.Fmt.Print.Binds [.lit (ascii "Assistant: ")] [] [.literal assistantGuide]
    have hEq : ascii "Assistant: " = assistantGuide := by decide +kernel
    rw [hEq]; exact .literal assistantGuide .nil
  have hRoom : Musl.Fmt.Region actual.mem (coreBase actual) 336 := by
    rw [bEq]; exact regionAt_of_window p.window (k := 4328) (n := 336) (by decide) (by decide)
  refine ⟨rfl, hBind, hRet, hRoom, ?_⟩
  intro m hSaved hKept hFileSlot _
  obtain ⟨pM, stdioM, inputM, spentM, aboveM, loadLoM, quietM⟩ :=
    afterStackLocalWrites p stdio input hKept (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  have hClearM : memLoad m stdout 8 &&& 32#8 = 0 := by
    apply clear8_of_32; rw [loadLoM _ _ (by decide)]; exact hClear
  have hFmtBytes : PrintTemplate.assistant.bytes = assistantGuide := by decide +kernel
  have hCstrM : CString m 0x4130b4 (assistantGuide ++ []) := by
    rw [List.append_nil, ← hFmtBytes]; exact assistantCString pM.rodata
  have hLen11 : assistantGuide.length = 11 := by decide +kernel
  have hTotal11 : (EmitContext.bytes (s := formatterSink l) (writer := Fwritex.stdoutWriterSpec)
      ⟨actual, [], [.literal assistantGuide],
        CorePost l entry H actual.rsp actual.rsp 0 remaining (Loop.pipeSpent l actual.mem + 11) actual.mem,
        stdoutWriterChoice l sp limit⟩ .assistant).length = 11 := by
    change (Musl.Fmt.renderTemplate .assistant []).length = 11; decide +kernel
  have hLitIn : LiteralInput m (coreBase actual) 0x4130b4 stdout assistantGuide [] := by
    have outRepM : FileRep m stdout .stdout := stdioM.staticOut
    have hBHi : (coreBase actual).toNat + 328 ≤ Memory.userLimit := by omega
    have hRegM : Musl.Fmt.Region m (coreBase actual) 336 := by
      rw [bEq]; exact regionAt_of_window pM.window (k := 4328) (n := 336) (by decide) (by decide)
    have hPushM : Writable Img.code m (coreBase actual - 8#64) 8 := by
      rw [bSub8]; exact pM.window.writeAt (k := 4336) (n := 8) (by decide) (by decide)
    have hOut1 : stdout.toNat + 1 ≤ 0x419000 := by decide
    refine ⟨hRegM, hPushM, hCstrM, ?_, by decide +kernel, by decide +kernel, .inl rfl,
      hFileSlot.trans hFile, by decide, outRepM.readable.sub (Nat.le_refl _) (by decide),
      hClearM, pM.window.injective.apart (by decide) hBHi (.inl (by dsimp only; omega))⟩
    intro w hw
    simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hLoSrc : (0x4130b4 : BitVec 64).toNat + assistantGuide.length ≤ 0x419000 := by decide +kernel
    rcases hw with rfl | rfl
    · exact pM.window.injective.apart (Nat.le_trans hLoSrc (by decide)) hBHi (.inl (by dsimp only; omega))
    · exact pM.window.injective.apart (Nat.le_trans hLoSrc (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
  refine ⟨by change SuccessfulBytes (formatterSink l) (word actual.args 7) [] actual.mem m; rw [hFile]; exact quietM, ?_⟩
  change EmitReady (stdoutWriterChoice l sp limit) actual (coreBase actual) (word actual.args 7)
    _ _ [.literal assistantGuide] (word actual.args 6) 0 0 m
  rw [hFile, hFmt, hTotal11]
  refine ⟨hLitIn, by decide +kernel, by unfold intMax; decide +kernel, ?_⟩
  intro v orig _ d site
  obtain ⟨pD, stdioD, inputD, spentD, aboveD, loadLoD, quietD⟩ :=
    afterStackLocalWrites pM stdioM inputM site.footprint (by
      intro w hw
      simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (dsimp only; omega))
  have curD : d.mem.current = some l.tid := by
    obtain ⟨_, eq1⟩ := hKept.eq; obtain ⟨_, eq2⟩ := site.footprint.eq; rw [eq2, eq1]; exact cur
  have spD : d.mem.currentSpace? = some sp := by
    obtain ⟨_, eq1⟩ := hKept.eq; obtain ⟨_, eq2⟩ := site.footprint.eq; rw [eq2, eq1]; exact hSp
  have dRet : d.Returnable :=
    ⟨by rw [site.sp, bSub8]; exact pD.window.readAt (k := 4336) (n := 8) (by decide) (by decide),
     by change d.ret.toNat < Memory.userLimit; rw [site.link]; decide⟩
  have dFs : word d.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst (site.ctrl.trans orig.ctrl)
    simpa [word, savedControls] using hEq.trans hFs
  have dDf : d.args[22].get 1 = 0 := by rw [site.df, orig.df]; exact hDf
  have dSrcCstr : CString d.mem 0x4130b4 PrintTemplate.assistant.bytes := assistantCString pD.rodata
  have dSrcRd : Readable d.mem (Fwritex.src d) assistantGuide.length := by
    unfold Fwritex.src; rw [site.source]
    exact dSrcCstr.2.1.sub (Nat.le_refl _) (by rw [hFmtBytes]; omega)
  have dCntEq : Fwritex.count d = BitVec.ofNat 64 assistantGuide.length := site.length
  have dKeepM : ∀ x : Ptr, (coreBase actual).toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte d.mem x = memByte m x → memByte d.mem x = memByte m x := fun _ _ _ h => h
  have dCountSlot : memLoad d.mem (coreBase actual + 136#64) 32 = u32 0 := by
    rw [site.memory]; unfold Musl.Fmt.Print.literalMem Musl.Fmt.Print.roomStore
    have frM := hLitIn.region
    have a1 : coreBase actual + 128#64 = coreBase actual + BitVec.ofNat 64 128 := rfl
    have a2 : coreBase actual + 136#64 = coreBase actual + BitVec.ofNat 64 136 := rfl
    have fr1 := KeptBytes.store (memStore m (coreBase actual + 128#64) (u32 (intMax - 0))) (coreBase actual + 136#64) (u32 0)
    have fr2 := KeptBytes.store (memStore (memStore m (coreBase actual + 128#64) (u32 (intMax - 0))) (coreBase actual + 136#64) (u32 0)) (coreBase actual - 8#64) Musl.Fmt.Print.literalPC
    have wr136 : Writable Img.code (memStore m (coreBase actual + 128#64) (u32 (intMax - 0))) (coreBase actual + 136#64) 4 :=
      (KeptBytes.store m _ _).writable (frM.writeAt 136 4 (by decide) (by decide))
    have eq1 : memLoad (memStore (memStore m (coreBase actual + 128#64) (u32 (intMax - 0))) (coreBase actual + 136#64) (u32 0)) (coreBase actual + 136#64) 32 = u32 0 :=
      memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wr136
    have eq2 : memLoad (Musl.Fmt.Print.literalMem (Musl.Fmt.Print.roomStore m (coreBase actual) 0) (coreBase actual) 0) (coreBase actual + 136#64) 32 =
        memLoad (memStore (memStore m (coreBase actual + 128#64) (u32 (intMax - 0))) (coreBase actual + 136#64) (u32 0)) (coreBase actual + 136#64) 32 := by
      apply fr2.load (frM.readAt 136 4 (by decide) (by decide)).1
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      have sp1 := (KeptBytes.store m (coreBase actual + 128#64) (u32 (intMax - 0))).space
      have sp2 := fr1.space
      apply Apart.of_space' (sp2.trans sp1)
      have a136 := toNat_add_ofNat frM.low (by decide : 136 < 336)
      exact pM.window.injective.apart (by change (coreBase actual + 136#64).toNat + 4 ≤ _; rw [a136]; omega)
        (by dsimp only; omega) (.inr (by dsimp only; rw [a136]; omega))
    exact eq2.trans eq1
  apply stdoutFwritexUse pD stdioD inputD curD spD site.file dCntEq
    (by unfold Fwritex.src; rw [site.source]; exact site.bytes)
    (by omega) hLim2 (by decide +kernel) dFs dDf dRet
    (off := 4336) (by decide) (by decide) (site.sp.trans bSub8)
    dSrcRd (by unfold Fwritex.src; rw [site.source]; decide +kernel)
    (.inl (by unfold Fwritex.src; rw [site.source]; decide +kernel))
    (by rw [spentD, spentM, hLen11]; exact hBudget) quietD
  intro o postO
  obtain ⟨pO, stdioO, inputO, spentO, aboveO, curO, spO, _, sbkO, fsO⟩ := postO
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨sbkM, spM_, fsM_⟩ := sbk_of_stackWrites p hKept (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  obtain ⟨sbkD, spD_, fsD_⟩ := sbk_of_stackWrites pM site.footprint (by
    intro w hw; simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> (dsimp only; omega))
  have sbkAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) actual.mem o.store :=
    (sbkM.trans sbkD).trans (sbkO.mono (by rw [site.sp, bSub8Nat]; omega))
  have hAboveB : ∀ x : Ptr, (coreBase actual).toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o.store x = memByte d.mem x :=
    fun x hge hlt => aboveO x (by rw [site.sp, bSub8Nat]; omega) hlt
  have hAboveAct : ∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o.store x = memByte actual.mem x := by
    intro x hge hlt
    have h1 := aboveO x (by rw [site.sp, bSub8Nat]; omega) hlt
    have h2 : memByte d.mem x = memByte m x := by
      apply site.footprint.bytes x hlt
      intro w hw; simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact pM.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      · exact pM.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have h3 : memByte m x = memByte actual.mem x := by
      apply hKept.bytes x hlt
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    exact h1.trans (h2.trans h3)
  have oFr : Musl.Fmt.Region o.store (coreBase actual) 336 :=
    bEq ▸ regionAt_of_window pO.window (k := 4328) (n := 336) (by decide) (by decide)
  have oCount : memLoad o.store (coreBase actual + 136#64) 32 = u32 0 := by
    have a136 := toNat_add_ofNat oFr.low (by decide : 136 < 336)
    exact (load_from_above hAboveB (by change _ + 4 ≤ _; rw [a136]; omega) (by rw [a136]; omega)).trans dCountSlot
  have frS : KeptBytes m d.mem [(coreBase actual + 128#64, 4), (coreBase actual + 136#64, 4), (coreBase actual - 8#64, 8)] := by
    rw [site.memory]; exact ((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)
  have oSaved : Musl.Fmt.Print.SavedFrame actual (coreBase actual) o.store := by
    have dSaved : Musl.Fmt.Print.SavedFrame actual (coreBase actual) d.mem := by
      apply savedFrame_of_load hSaved (hLitIn.region.ofSpace frS.space)
      intro off hlo hhi
      have aOff := toNat_add_ofNat hLitIn.region.low (by omega : off < 336)
      have a128 := toNat_add_ofNat hLitIn.region.low (by decide : 128 < 336)
      have a136 := toNat_add_ofNat hLitIn.region.low (by decide : 136 < 336)
      apply frS.load (by change _ + 8 ≤ _; rw [aOff]; omega)
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact pM.window.injective.apart (by rw [aOff]; omega) (by dsimp only; rw [a128]; omega) (.inr (by dsimp only; rw [aOff, a128]; omega))
      · exact pM.window.injective.apart (by rw [aOff]; omega) (by dsimp only; rw [a136]; omega) (.inr (by dsimp only; rw [aOff, a136]; omega))
      · exact pM.window.injective.apart (by rw [aOff]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [aOff]; omega))
    apply savedFrame_of_load dSaved oFr
    intro off hlo hhi
    have aOff := toNat_add_ofNat oFr.low (by omega : off < 336)
    exact load_from_above hAboveB (by change _ + 8 ≤ _; rw [aOff]; omega) (by rw [aOff]; omega)
  have oFileSlot : memLoad o.store (coreBase actual + 144#64) 64 ≠ 0#64 := by
    have a144 := toNat_add_ofNat oFr.low (by decide : 144 < 336)
    have a128 := toNat_add_ofNat oFr.low (by decide : 128 < 336)
    have a136 := toNat_add_ofNat oFr.low (by decide : 136 < 336)
    have hD144 : memLoad d.mem (coreBase actual + 144#64) 64 = stdout := by
      have eq := frS.load (a := coreBase actual + 144#64) (n := 64) (by rw [a144]; omega) (by
        intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact pM.window.injective.apart (by rw [a144]; omega) (by dsimp only; rw [a128]; omega) (.inr (by dsimp only; rw [a144, a128]; omega))
        · exact pM.window.injective.apart (by rw [a144]; omega) (by dsimp only; rw [a136]; omega) (.inr (by dsimp only; rw [a144, a136]; omega))
        · exact pM.window.injective.apart (by rw [a144]; omega) (by dsimp only; omega) (.inr (by dsimp only; rw [a144]; omega)))
      exact eq.trans (hFileSlot.trans hFile)
    have eqO := (load_from_above hAboveB (by rw [a144]; omega) (by rw [a144]; omega)).trans hD144
    rw [eqO]; decide
  have oCstr : CString o.store 0x4130b4 assistantGuide := hFmtBytes ▸ assistantCString pO.rodata
  have hAddr11 : (0x4130b4#64 + u64 assistantGuide.length) = 0x4130b4#64 + BitVec.ofNat 64 11 := by
    rw [hLen11]
  have oNulRd : Readable o.store (0x4130b4#64 + u64 assistantGuide.length) 1 := by
    rw [hAddr11]
    exact oCstr.2.1.sub (by decide) (by rw [hLen11]; decide)
  have oNulVal : memLoad o.store (0x4130b4#64 + u64 assistantGuide.length) 8 = 0 := by
    rw [hAddr11]
    have b := oCstr.2.2 11 (by decide +kernel)
    have hIdx : (assistantGuide ++ [0])[11]'(by decide +kernel) = 0 := by decide +kernel
    simpa [hIdx] using b
  refine ⟨⟨oFr, oCount, by unfold intMax; decide⟩,
    ⟨oSaved, oFileSlot, by unfold intMax; decide +kernel, by decide +kernel, oNulRd, oNulVal⟩,
    ⟨pO, stdioO, inputO, ?_, fun x hge hlt _ => hAboveAct x hge hlt,
     sbkAll, curO.trans curD, spO.trans (spD_.trans spM_), fsO.trans (fsD_.trans fsM_)⟩⟩
  have hCntNat : (Fwritex.count d).toNat = 11 := by
    rw [dCntEq, hLen11]; decide
  rw [spentD, spentM, hCntNat] at spentO; exact spentO

private theorem literalSlots {c : Call} {B : Ptr} {m : KernelData}
    (fr : Musl.Fmt.Region m B 336) (hSub8 : Apart m B 336 (B - 8#64) 8)
    (hSaved : Musl.Fmt.Print.SavedFrame c B m) {f ap : Ptr}
    (hFile : memLoad m (B + 144#64) 64 = f) (hVa : memLoad m (B + 120#64) 64 = ap) :
    let m' := Musl.Fmt.Print.literalMem (Musl.Fmt.Print.roomStore m B 0) B 0
    KeptBytes m m' [(B + 128#64, 4), (B + 136#64, 4), (B - 8#64, 8)] ∧
      memLoad m' (B + 128#64) 32 = u32 (intMax - 0) ∧
      memLoad m' (B + 136#64) 32 = u32 0 ∧
      memLoad m' (B + 144#64) 64 = f ∧
      memLoad m' (B + 120#64) 64 = ap ∧
      Musl.Fmt.Print.SavedFrame c B m' := by
  dsimp only
  let m1 := memStore m (B + 128#64) (u32 (intMax - 0))
  let m2 := memStore m1 (B + 136#64) (u32 0)
  let m3 := memStore m2 (B - 8#64) Musl.Fmt.Print.literalPC
  have k1 : KeptBytes m m1 [(B + 128#64, 4)] := KeptBytes.store ..
  have k2 : KeptBytes m1 m2 [(B + 136#64, 4)] := KeptBytes.store ..
  have k3 : KeptBytes m2 m3 [(B - 8#64, 8)] := KeptBytes.store ..
  have frS : KeptBytes m m3 [(B + 128#64, 4), (B + 136#64, 4), (B - 8#64, 8)] := (k1.trans k2).trans k3
  have apSub (off n : Nat) (h1 : off + n ≤ 336) (h2 : 0 < n) : Apart m (B + BitVec.ofNat 64 off) n (B - 8#64) 8 :=
    (fr.apartOut hSub8.symm off n h1 h2).symm
  have wr128 := fr.writeAt 128 4 (by decide) (by decide)
  have wr136 := k1.writable (fr.writeAt 136 4 (by decide) (by decide))
  have eq128 : memLoad m3 (B + 128#64) 32 = u32 (intMax - 0) := by
    have v1 : memLoad m1 (B + 128#64) 32 = u32 (intMax - 0) :=
      memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ wr128
    refine ((k2.trans k3).load (a := B + 128#64) (n := 32) (fr.readAt 128 4 (by decide) (by decide)).1 ?_).trans v1
    intro w hw; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    apply Apart.of_space' k1.space
    rcases hw with rfl | rfl
    · exact fr.apartAt 128 4 136 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · exact apSub 128 4 (by decide) (by decide)
  have eq136 : memLoad m3 (B + 136#64) 32 = u32 0 := by
    have v1 : memLoad m2 (B + 136#64) 32 = u32 0 :=
      memLoad_memStore_kernel Img.code m1 _ (by decide) (by decide) _ wr136
    refine (k3.load (a := B + 136#64) (n := 32) (fr.readAt 136 4 (by decide) (by decide)).1 ?_).trans v1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' (k1.trans k2).space (apSub 136 4 (by decide) (by decide))
  have keepSlot (off : Nat) (h1 : off + 8 ≤ 336) (h128 : off + 8 ≤ 128 ∨ 132 ≤ off)
      (h136 : off + 8 ≤ 136 ∨ 140 ≤ off) : memLoad m3 (B + BitVec.ofNat 64 off) 64 = memLoad m (B + BitVec.ofNat 64 off) 64 := by
    apply frS.load (a := B + BitVec.ofNat 64 off) (n := 64) (fr.readAt off 8 h1 (by decide)).1
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact fr.apartAt off 8 128 4 h1 (by decide) (by decide) (by decide) h128
    · exact fr.apartAt off 8 136 4 h1 (by decide) (by decide) (by decide) h136
    · exact apSub off 8 h1 (by decide)
  exact ⟨frS, eq128, eq136,
    (keepSlot 144 (by decide) (.inr (by decide)) (.inr (by decide))).trans hFile,
    (keepSlot 120 (by decide) (.inl (by decide)) (.inl (by decide))).trans hVa,
    savedFrame_of_load hSaved (fr.ofSpace frS.space) (fun off hlo hhi =>
      keepSlot off hhi (.inr (by omega)) (.inr (by omega)))⟩

private theorem prefixSlots {B : Ptr} {m : KernelData}
    (fr : Musl.Fmt.Region m B 336) (hSub8 : Apart m B 336 (B - 8#64) 8)
    (l : Nat) (hPrec : memLoad m (B + 136#64) 32 = u32 l) :
    let m' := Musl.Fmt.Print.prefixLink m B 0 l
    KeptBytes m m' [(B + 56#64, 4), (B + 96#64, 4), (B + 128#64, 8), (B - 8#64, 8)] ∧
      memLoad m' (B + 56#64) 32 = u32 0 ∧
      memLoad m' (B + 96#64) 32 = 0 ∧
      memLoad m' (B + 128#64) 64 = u64 l ∧
      memLoad m' (B + 136#64) 32 = u32 l := by
  dsimp only
  let s1 := memStore m (B + 56#64) (u32 0)
  let s2 := memStore s1 (B + 96#64) 0#32
  let s3 := memStore s2 (B + 128#64) (u64 l)
  let s4 := memStore s3 (B - 8#64) Musl.Fmt.Print.OutputSite.prefix_.pc
  have k1 : KeptBytes m s1 [(B + 56#64, 4)] := KeptBytes.store ..
  have k2 : KeptBytes s1 s2 [(B + 96#64, 4)] := KeptBytes.store ..
  have k3 : KeptBytes s2 s3 [(B + 128#64, 8)] := KeptBytes.store ..
  have k4 : KeptBytes s3 s4 [(B - 8#64, 8)] := KeptBytes.store ..
  have frP : KeptBytes m s4 [(B + 56#64, 4), (B + 96#64, 4), (B + 128#64, 8), (B - 8#64, 8)] :=
    ((k1.trans k2).trans k3).trans k4
  have apSub (off n : Nat) (h1 : off + n ≤ 336) (h2 : 0 < n) : Apart m (B + BitVec.ofNat 64 off) n (B - 8#64) 8 :=
    (fr.apartOut hSub8.symm off n h1 h2).symm
  refine ⟨frP, ?_, ?_, ?_, ?_⟩
  · have v1 : memLoad s1 (B + 56#64) 32 = u32 0 :=
      memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ (fr.writeAt 56 4 (by decide) (by decide))
    refine (((k2.trans k3).trans k4).load (a := B + 56#64) (n := 32) (fr.readAt 56 4 (by decide) (by decide)).1 ?_).trans v1
    intro w hw; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    apply Apart.of_space' k1.space
    rcases hw with rfl | rfl | rfl
    · exact fr.apartAt 56 4 96 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · exact fr.apartAt 56 4 128 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · exact apSub 56 4 (by decide) (by decide)
  · have v1 : memLoad s2 (B + 96#64) 32 = 0#32 :=
      memLoad_memStore_kernel Img.code s1 _ (by decide) (by decide) _ (k1.writable (fr.writeAt 96 4 (by decide) (by decide)))
    refine ((k3.trans k4).load (a := B + 96#64) (n := 32) (fr.readAt 96 4 (by decide) (by decide)).1 ?_).trans v1
    intro w hw; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    apply Apart.of_space' (k1.trans k2).space
    rcases hw with rfl | rfl
    · exact fr.apartAt 96 4 128 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · exact apSub 96 4 (by decide) (by decide)
  · have v1 : memLoad s3 (B + 128#64) 64 = u64 l :=
      memLoad_memStore_kernel Img.code s2 _ (by decide) (by decide) _ ((k1.trans k2).writable (fr.writeAt 128 8 (by decide) (by decide)))
    refine (k4.load (a := B + 128#64) (n := 64) (fr.readAt 128 8 (by decide) (by decide)).1 ?_).trans v1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' ((k1.trans k2).trans k3).space (apSub 128 8 (by decide) (by decide))
  · refine (frP.load (a := B + 136#64) (n := 32) (fr.readAt 136 4 (by decide) (by decide)).1 ?_).trans hPrec
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact fr.apartAt 136 4 56 4 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
    · exact fr.apartAt 136 4 96 4 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
    · exact fr.apartAt 136 4 128 8 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
    · exact apSub 136 4 (by decide) (by decide)

private theorem payloadSlots {c : Call} {B : Ptr} {m : KernelData}
    (fr : Musl.Fmt.Region m B 336) (hSub8 : Apart m B 336 (B - 8#64) 8)
    (hSaved : Musl.Fmt.Print.SavedFrame c B m) {f : Ptr}
    (hFile : memLoad m (B + 144#64) 64 = f) :
    let m' := Musl.Fmt.Print.payloadLink m B 0
    KeptBytes m m' [(B + 136#64, 4), (B - 8#64, 8)] ∧
      memLoad m' (B + 136#64) 32 = u32 0 ∧
      memLoad m' (B + 144#64) 64 = f ∧
      Musl.Fmt.Print.SavedFrame c B m' := by
  dsimp only
  let s1 := memStore m (B + 136#64) (u32 0)
  let s2 := memStore s1 (B - 8#64) Musl.Fmt.Print.OutputSite.data_.pc
  have k1 : KeptBytes m s1 [(B + 136#64, 4)] := KeptBytes.store ..
  have k2 : KeptBytes s1 s2 [(B - 8#64, 8)] := KeptBytes.store ..
  have frP : KeptBytes m s2 [(B + 136#64, 4), (B - 8#64, 8)] := k1.trans k2
  have apSub (off n : Nat) (h1 : off + n ≤ 336) (h2 : 0 < n) : Apart m (B + BitVec.ofNat 64 off) n (B - 8#64) 8 :=
    (fr.apartOut hSub8.symm off n h1 h2).symm
  have eq136 : memLoad s2 (B + 136#64) 32 = u32 0 := by
    have v1 : memLoad s1 (B + 136#64) 32 = u32 0 :=
      memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ (fr.writeAt 136 4 (by decide) (by decide))
    refine (k2.load (a := B + 136#64) (n := 32) (fr.readAt 136 4 (by decide) (by decide)).1 ?_).trans v1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' k1.space (apSub 136 4 (by decide) (by decide))
  have keepSlot (off : Nat) (h1 : off + 8 ≤ 336) (h136 : 140 ≤ off) :
      memLoad s2 (B + BitVec.ofNat 64 off) 64 = memLoad m (B + BitVec.ofNat 64 off) 64 := by
    apply frP.load (a := B + BitVec.ofNat 64 off) (n := 64) (fr.readAt off 8 h1 (by decide)).1
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact fr.apartAt off 8 136 4 h1 (by decide) (by decide) (by decide) (.inr h136)
    · exact apSub off 8 h1 (by decide)
  exact ⟨frP, eq136, (keepSlot 144 (by decide) (by decide)).trans hFile,
    savedFrame_of_load hSaved (fr.ofSpace frP.space) (fun off hlo hhi => keepSlot off hhi (by omega))⟩

private theorem piecePayloadReady {l entry H sp limit actual vf remaining ptr bs m2 w1}
    (p2 : ChatPersistent l entry m2)
    (stdio2 : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m2 })
    (input2 : PipeInputWindow l { l.initial with external := m2 } remaining)
    (curO2 : m2.current = some l.tid)
    (spO2 : m2.currentSpace? = some sp)
    (hFs : word actual.args 53 = 0x418078)
    (hDf : (actual.args[22]'(by decide)).get 1 = 0)
    (orig1 : Musl.Fmt.Print.Origin actual w1)
    (hRsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000)
    (hClearO2 : memLoad m2 stdout 32 &&& 32#32 = 0)
    (o2File : memLoad m2 (coreBase actual + 144#64) 64 = stdout)
    (o2Saved : Musl.Fmt.Print.SavedFrame actual (coreBase actual) m2)
    (o2Spent : Loop.pipeSpent l m2 ≤ Loop.pipeSpent l actual.mem)
    (o2AboveAct : ∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte m2 x = memByte actual.mem x)
    (o2Sbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) actual.mem m2)
    (o2SpEq : m2.currentSpace? = actual.mem.currentSpace?)
    (o2FsEq : m2.fileSystem = actual.mem.fileSystem)
    (hPtrHi : ptr.toNat + (bs.length + 1) ≤ 0x415de8)
    (hPtrCstr : ∀ m', RodataAtLaunch m' → CString m' ptr bs)
    (hNoLF : (10 : UInt8) ∉ bs)
    (hLen : bs.length ≤ limit) (hLim : limit ≤ 3072)
    (hBudget : Loop.pipeSpent l actual.mem + bs.length ≤ Spec.Llama2c.outMax) :
    DataReady (stdoutWriterChoice l sp limit) m2 w1 (coreBase actual) (0x41309d#64 + 1#64 + 1#64) stdout ptr 0 (stringOutput bs)
      (EmitReady (stdoutWriterChoice l sp limit) actual (coreBase actual) stdout bs.length
        (CorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem)
        [] (0x41309d#64 + 1#64 + 1#64) 0 (Musl.Fmt.Print.Operand.str ptr bs).output.count) := by
  let B := coreBase actual
  have hLow := p2.window.low; have hHi := p2.window.high; have hSb := p2.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p2.window.at_ (by decide : 3352 ≤ 32712)
  have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [hRsp]; exact p2.window.at_ (by decide : 4000 ≤ 32712)
  have bEq : B = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
    dsimp [B]; unfold coreBase; rw [hRsp]; exact bv_sub_sub _ 4000 328
  have bNat : B.toNat = (mainBase entry + 968).toNat - 4328 := by
    rw [bEq]; exact p2.window.at_ (by decide : 4328 ≤ 32712)
  have bSub8 : B - 8#64 = (mainBase entry + 968) - BitVec.ofNat 64 4336 := by
    rw [bEq]; exact bv_sub_sub _ 4328 8
  have bSub8Nat : (B - 8#64).toNat = (mainBase entry + 968).toNat - 4336 := by
    rw [bSub8]; exact p2.window.at_ (by decide : 4336 ≤ 32712)
  have fr2 : Musl.Fmt.Region m2 B 336 := by
    rw [bEq]; exact regionAt_of_window p2.window (k := 4328) (n := 336) (by decide) (by decide)
  have cstrPtr2 := hPtrCstr m2 p2.rodata
  have hChunk2 : Musl.Fmt.Print.chunk m2 ptr bs.length = bs := Musl.Fmt.Print.stringChunk cstrPtr2
  have hPayLen : (stringOutput bs).payload.length = bs.length := rfl
  have hPtrLim : ptr.toNat + bs.length ≤ 0x419000 :=
    Nat.le_trans (by omega : ptr.toNat + bs.length ≤ ptr.toNat + (bs.length + 1)) (Nat.le_trans hPtrHi (by decide))
  have a136_2 := toNat_add_ofNat fr2.low (by decide : 136 < 336)
  have hPayIn : PayloadInput m2 B stdout ptr (stringOutput bs) := by
    have outRep2 : FileRep m2 stdout .stdout := stdio2.staticOut
    refine ⟨fr2, by rw [bSub8]; exact p2.window.writeAt (k := 4336) (n := 8) (by decide) (by decide),
      o2File, outRep2.readable.sub (Nat.le_refl _) (by decide), clear8_of_32 hClearO2,
      hChunk2, Nat.le_trans hPtrLim (by decide), ?_⟩
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact p2.window.injective.apart (Nat.le_trans hPtrLim (by decide)) (by dsimp only; rw [a136_2]; omega) (.inl (by dsimp only; rw [a136_2]; omega))
    · exact p2.window.injective.apart (Nat.le_trans hPtrLim (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
  refine ⟨hPayIn, ?_⟩
  intro d3 site3
  have hSub8_2 : Apart m2 B 336 (B - 8#64) 8 :=
    p2.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  obtain ⟨hPayFoot, d3Count, d3File, d3Saved⟩ := payloadSlots fr2 hSub8_2 o2Saved o2File
  rw [← site3.memory] at hPayFoot d3Count d3File d3Saved
  obtain ⟨pD3, stdioD3, inputD3, spentD3, _, _, quietD3⟩ :=
    afterStackLocalWrites p2 stdio2 input2 hPayFoot (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨by dsimp only; rw [a136_2]; omega, by dsimp only; rw [a136_2]; omega⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
  have curD3 : d3.mem.current = some l.tid := by obtain ⟨_, eq⟩ := hPayFoot.eq; rw [eq]; exact curO2
  have spD3 : d3.mem.currentSpace? = some sp := by obtain ⟨_, eq⟩ := hPayFoot.eq; rw [eq]; exact spO2
  have d3Ret : d3.Returnable :=
    ⟨by rw [site3.sp, bSub8]; exact pD3.window.readAt (k := 4336) (n := 8) (by decide) (by decide),
     by change d3.ret.toNat < Memory.userLimit; rw [site3.ret]; decide⟩
  have d3Fs : word d3.args 53 = 0x418078 :=
    (congrArg Prod.fst (site3.ctrl.trans orig1.ctrl)).trans hFs
  have d3Df : (d3.args[22]'(by decide)).get 1 = 0 :=
    (congrArg (Value.get 1) (site3.df.trans orig1.df)).trans hDf
  have d3AboveAct : ∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte d3.mem x = memByte actual.mem x := by
    intro x hge hlt hd
    have h1 : memByte d3.mem x = memByte m2 x := by
      apply hPayFoot.bytes x hlt
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact p2.window.injective.apart (by omega) (by dsimp only; rw [a136_2]; omega) (.inr (by dsimp only; rw [a136_2]; omega))
      · exact p2.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    exact h1.trans (o2AboveAct x hge hlt hd)
  have d3SrcRd : Readable d3.mem (Fwritex.src d3) bs.length := by
    unfold Fwritex.src; rw [site3.source]
    exact (hPtrCstr d3.mem pD3.rodata).2.1.sub (Nat.le_refl _) (by omega)
  apply stdoutFwritexUse pD3 stdioD3 inputD3 curD3 spD3 site3.file site3.length
    (by unfold Fwritex.src; rw [site3.source]; exact site3.bytes)
    hLen hLim hNoLF d3Fs d3Df d3Ret
    (off := 4336) (by decide) (by decide) (site3.sp.trans bSub8)
    d3SrcRd (by unfold Fwritex.src; rw [site3.source]; exact Nat.le_trans hPtrLim (by decide))
    (.inl (by unfold Fwritex.src; rw [site3.source]; exact Nat.le_trans (by omega : ptr.toNat + bs.length ≤ ptr.toNat + (bs.length + 1)) (Nat.le_trans hPtrHi (by decide))))
    (by rw [spentD3, hPayLen]; omega) quietD3
  intro o3 post3
  obtain ⟨p3, stdio3, input3, spent3, above3, cur3, sp3, _, sbk3, fs3⟩ := post3
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p2.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨sbkD3, spD3_, fsD3_⟩ := sbk_of_stackWrites p2 hPayFoot (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by dsimp only; rw [a136_2]; omega, by dsimp only; rw [a136_2]; omega⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
  have hAboveB3 : ∀ x : Ptr, B.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o3.store x = memByte d3.mem x :=
    fun x hge hlt => above3 x (by rw [site3.sp, bSub8Nat]; omega) hlt
  have fr3 : Musl.Fmt.Region o3.store B 336 := by
    rw [bEq]; exact regionAt_of_window p3.window (k := 4328) (n := 336) (by decide) (by decide)
  have o3LoadB (off bits : Nat) (hlo : off < 336) (hhi : off + bits / 8 ≤ 336) :
      memLoad o3.store (B + BitVec.ofNat 64 off) bits =
      memLoad d3.mem (B + BitVec.ofNat 64 off) bits := by
    have aOff := toNat_add_ofNat fr3.low hlo
    exact load_from_above hAboveB3 (by rw [aOff]; omega) (by rw [aOff]; omega)
  have o3Saved : Musl.Fmt.Print.SavedFrame actual B o3.store :=
    savedFrame_of_load d3Saved fr3 (fun off _ hhi => o3LoadB off 64 (by omega) (by omega))
  have o3File : memLoad o3.store (B + 144#64) 64 ≠ 0#64 := by
    rw [(o3LoadB 144 64 (by decide) (by decide)).trans d3File]; decide
  have o3Fmt := pieceFormatCString p3.rodata
  have hNulAddr : (0x41309d#64 + 1#64 + 1#64) = 0x41309d#64 + BitVec.ofNat 64 2 := by bv_omega
  have o3NulRd : Readable o3.store (0x41309d#64 + 1#64 + 1#64) 1 := by
    rw [hNulAddr]; exact o3Fmt.2.1.sub (by decide) (by decide +kernel)
  have o3NulVal : memLoad o3.store (0x41309d#64 + 1#64 + 1#64) 8 = 0 := by
    rw [hNulAddr]
    have b2 := o3Fmt.2.2 2 (by decide +kernel)
    have hIdx : (PrintTemplate.piece.bytes ++ [0])[2]'(by decide +kernel) = 0 := by decide +kernel
    simpa [hIdx] using b2
  have hCnt3 : (Fwritex.count d3).toNat = bs.length := by
    unfold Fwritex.count; rw [site3.length]; dsimp only [u64, stringOutput]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨fr3, (o3LoadB 136 32 (by decide) (by decide)).trans d3Count, by unfold intMax; decide⟩,
    ⟨o3Saved, o3File, by unfold intMax; simp [Musl.Fmt.Print.Operand.output, stringOutput, Musl.Fmt.Print.OutputPlan.count, Musl.Fmt.Print.OutputPlan.precision]; omega,
     by simp [Musl.Fmt.Print.Operand.output, stringOutput, Musl.Fmt.Print.OutputPlan.count, Musl.Fmt.Print.OutputPlan.precision],
     o3NulRd, o3NulVal⟩,
    ⟨p3, stdio3, input3, by rw [hCnt3, spentD3] at spent3; omega,
     fun x hge hlt hd => (hAboveB3 x (by omega) hlt).trans (d3AboveAct x hge hlt hd),
     (o2Sbk.trans sbkD3).trans (sbk3.mono (by rw [site3.sp, bSub8Nat]; omega)),
     cur3.trans curD3, sp3.trans (spD3_.trans o2SpEq), fs3.trans (fsD3_.trans o2FsEq)⟩⟩

private theorem pieceW2Elem {B ap p : Ptr} {base spN actN n : Nat}
    (hLow : 32712 ≤ base)
    (hSp : spN = base - 3352) (_hAct : actN = base - 4000)
    (hB : B.toNat = base - 4328) (hBLow : B.toNat + 336 ≤ Memory.userLimit)
    (hP1 : base - 32712 ≤ p.toNat) (hP2 : p.toNat + n ≤ actN)
    (hP144 : p.toNat + n ≤ B.toNat + 144 ∨ (B.toNat + 152 ≤ p.toNat ∧ p.toNat + n ≤ B.toNat + 280)) :
    (base - 32712 ≤ p.toNat ∧ p.toNat + n ≤ spN) ∧
    (p.toNat + n ≤ actN ∨ (p, n) = (ap, 4)) ∧
    NumDisjoint (B + 144#64, 8) (p, n) ∧
    (∀ off : Nat, 280 ≤ off → off + 8 ≤ 336 → NumDisjoint (B + BitVec.ofNat 64 off, 8) (p, n)) := by
  have a144 := toNat_add_ofNat hBLow (by decide : 144 < 336)
  refine ⟨⟨hP1, by omega⟩, .inl hP2, ?_, fun off hlo hhi => ?_⟩
  · rcases hP144 with h1 | h2
    · exact .inr (by dsimp only; rw [a144]; omega)
    · exact .inl (by dsimp only; rw [a144]; omega)
  · have aOff := toNat_add_ofNat hBLow (by omega : off < 336)
    exact .inr (by dsimp only; rw [aOff]; omega)

private theorem pieceW2Facts {B ap : Ptr} {base spN actN bSub8N : Nat}
    (hLow : 32712 ≤ base) (_hHi : base + 56 ≤ Memory.userLimit) (_hSb : 0x419000 ≤ base - 32712)
    (hSp : spN = base - 3352) (hAct : actN = base - 4000)
    (hB : B.toNat = base - 4328) (hB8 : bSub8N = base - 4336) (hB8Eq : (B - 8#64).toNat = bSub8N)
    (hB48 : (B - 48#64).toNat = base - 4376)
    (hAp : ap.toNat = base - 3952) (hBLow : B.toNat + 336 ≤ Memory.userLimit) :
    ∀ w ∈ (([(B + 112#64, 4), (B + 96#64, 4), (B + 136#64, 4), (B + 112#64, 8), (B - 8#64, 8),
      (ap, 4), (B + 192#64, 8), (B + 112#64, 4)] ++ stringChanges B) ++
      [(B + 56#64, 4), (B + 96#64, 4), (B + 128#64, 8), (B - 8#64, 8)]),
      (base - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ spN) ∧
      (w.1.toNat + w.2 ≤ actN ∨ w = (ap, 4)) ∧
      NumDisjoint (B + 144#64, 8) w ∧
      (∀ off : Nat, 280 ≤ off → off + 8 ≤ 336 → NumDisjoint (B + BitVec.ofNat 64 off, 8) w) := by
  have mkB (off n : Nat) (hlo : off < 336) (hhi : off + n ≤ 280) (h144 : off + n ≤ 144 ∨ 152 ≤ off) :=
    have aOff := toNat_add_ofNat hBLow hlo
    pieceW2Elem (ap := ap) (p := B + BitVec.ofNat 64 off) (n := n) hLow hSp hAct hB hBLow (by rw [aOff]; omega) (by rw [aOff]; omega)
      (by rcases h144 with h1 | h2; exact .inl (by rw [aOff]; omega); exact .inr ⟨by rw [aOff]; omega, by rw [aOff]; omega⟩)
  have mkSub8 := pieceW2Elem (ap := ap) (p := B - 8#64) (n := 8) hLow hSp hAct hB hBLow (by omega) (by omega) (.inl (by omega))
  have mkScan := pieceW2Elem (ap := ap) (p := B - 48#64) (n := 48) hLow hSp hAct hB hBLow (by omega) (by omega) (.inl (by omega))
  have mkAp : (base - 32712 ≤ ap.toNat ∧ ap.toNat + 4 ≤ spN) ∧ (ap.toNat + 4 ≤ actN ∨ (ap, 4) = (ap, 4)) ∧
      NumDisjoint (B + 144#64, 8) (ap, 4) ∧
      (∀ off : Nat, 280 ≤ off → off + 8 ≤ 336 → NumDisjoint (B + BitVec.ofNat 64 off, 8) (ap, 4)) := by
    have a144 := toNat_add_ofNat hBLow (by decide : 144 < 336)
    exact ⟨⟨by omega, by omega⟩, .inr rfl, .inl (by dsimp only; rw [a144]; omega), fun off hlo hhi => by
      have aOff := toNat_add_ofNat hBLow (by omega : off < 336); exact .inl (by dsimp only; rw [aOff]; omega)⟩
  have h1 := mkB 112 4 (by decide) (by decide) (.inl (by decide))
  have h2 := mkB 96 4 (by decide) (by decide) (.inl (by decide))
  have h3 := mkB 136 4 (by decide) (by decide) (.inl (by decide))
  have h4 := mkB 112 8 (by decide) (by decide) (.inl (by decide))
  have h5 := mkB 192 8 (by decide) (by decide) (.inr (by decide))
  have h6 := mkB 64 8 (by decide) (by decide) (.inl (by decide))
  have h7 := mkB 56 4 (by decide) (by decide) (.inl (by decide))
  have h8 := mkB 128 8 (by decide) (by decide) (.inl (by decide))
  intro w hw
  simp only [stringChanges, scanScratch, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact mkSub8
  · exact mkAp
  · exact h5
  · exact h1
  · exact h6
  · exact h1
  · exact h3
  · exact mkScan
  · exact h7
  · exact h2
  · exact h8
  · exact mkSub8

private theorem pieceDirectiveReady {l entry H sp limit actual vf pCall remaining ptr bs m1 w1}
    (p1 : ChatPersistent l entry m1)
    (stdio1 : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m1 })
    (input1 : PipeInputWindow l { l.initial with external := m1 } remaining)
    (curO1 : m1.current = some l.tid)
    (spO1 : m1.currentSpace? = some sp)
    (hFs : word actual.args 53 = 0x418078)
    (hDf : (actual.args[22]'(by decide)).get 1 = 0)
    (orig1 : Musl.Fmt.Print.Origin actual w1)
    (hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584)
    (hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hRsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000)
    (hClearO1 : memLoad m1 stdout 32 &&& 32#32 = 0)
    (o1Lim : memLoad m1 (coreBase actual + 128#64) 32 = u32 (intMax - 0))
    (o1File : memLoad m1 (coreBase actual + 144#64) 64 = stdout)
    (o1Va : memLoad m1 (coreBase actual + 120#64) 64 = Vfprintf.copy vf)
    (o1Saved : Musl.Fmt.Print.SavedFrame actual (coreBase actual) m1)
    (o1Spent : Loop.pipeSpent l m1 ≤ Loop.pipeSpent l actual.mem)
    (hAboveAct1 : ∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte m1 x = memByte actual.mem x)
    (o1Sbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) actual.mem m1)
    (o1SpEq : m1.currentSpace? = actual.mem.currentSpace?)
    (o1FsEq : m1.fileSystem = actual.mem.fileSystem)
    (hGp : memLoad actual.mem (Vfprintf.copy vf) 32 = 8)
    (hBase : memLoad actual.mem (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall)
    (hSlotPtr : memLoad actual.mem (Print.saveArea pCall + 8) 64 = ptr)
    (hPtrLo : 0x413000 ≤ ptr.toNat) (hPtrHi : ptr.toNat + (bs.length + 1) ≤ 0x415de8)
    (hPtrCstr : ∀ m', RodataAtLaunch m' → CString m' ptr bs)
    (hNoLF : (10 : UInt8) ∉ bs)
    (hLen : bs.length ≤ limit) (hLim : limit ≤ 3072)
    (hBudget : Loop.pipeSpent l actual.mem + bs.length ≤ Spec.Llama2c.outMax) :
    OperandReady (stdoutWriterChoice l sp limit) w1 m1 (coreBase actual) 0x41309d stdout 0
      (EmitReady (stdoutWriterChoice l sp limit) actual (coreBase actual) stdout bs.length
        (CorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem)
        [] (0x41309d#64 + 1#64 + 1#64) 0 (Musl.Fmt.Print.Operand.str ptr bs).output.count)
      (.str ptr bs) := by
  let B := coreBase actual
  have hLow := p1.window.low; have hHi := p1.window.high; have hSb := p1.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p1.window.at_ (by decide : 3352 ≤ 32712)
  have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [hRsp]; exact p1.window.at_ (by decide : 4000 ≤ 32712)
  have bEq : B = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
    dsimp [B]; unfold coreBase; rw [hRsp]; exact bv_sub_sub _ 4000 328
  have bNat : B.toNat = (mainBase entry + 968).toNat - 4328 := by
    rw [bEq]; exact p1.window.at_ (by decide : 4328 ≤ 32712)
  have bSub8 : B - 8#64 = (mainBase entry + 968) - BitVec.ofNat 64 4336 := by
    rw [bEq]; exact bv_sub_sub _ 4328 8
  have bSub8Nat : (B - 8#64).toNat = (mainBase entry + 968).toNat - 4336 := by
    rw [bSub8]; exact p1.window.at_ (by decide : 4336 ≤ 32712)
  have scanEq : (scanScratch B).1 = (mainBase entry + 968) - BitVec.ofNat 64 4376 := by
    unfold scanScratch; rw [bEq]; exact bv_sub_sub _ 4328 48
  have scanNat : (scanScratch B).1.toNat = (mainBase entry + 968).toNat - 4376 := by
    rw [scanEq]; exact p1.window.at_ (by decide : 4376 ≤ 32712)
  have bSub48Nat : (B - 48#64).toNat = (mainBase entry + 968).toNat - 4376 := scanNat
  have apEq : Vfprintf.copy vf = (mainBase entry + 968) - BitVec.ofNat 64 3952 := by
    unfold Vfprintf.copy Vfprintf.base; rw [hVfRsp]
    change (mainBase entry + 968) - BitVec.ofNat 64 3584 - BitVec.ofNat 64 408 + BitVec.ofNat 64 40 = _
    rw [bv_sub_sub]; exact bv_sub_add _ 3992 40 (by decide)
  have apNat : (Vfprintf.copy vf).toNat = (mainBase entry + 968).toNat - 3952 := by
    rw [apEq]; exact p1.window.at_ (by decide : 3952 ≤ 32712)
  have saEq : Print.saveArea pCall = (mainBase entry + 968) - BitVec.ofNat 64 3544 := by
    change pCall.rsp - BitVec.ofNat 64 (8 * 23) = _
    rw [hPRsp]; exact bv_sub_sub _ 3360 184
  have sa8Eq : Print.saveArea pCall + u64 (8 * (1 : Fin 6).val) = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
    rw [saEq]; exact bv_sub_add _ 3544 8 (by decide)
  have sa8Nat : (Print.saveArea pCall + u64 (8 * (1 : Fin 6).val)).toNat = (mainBase entry + 968).toNat - 3536 := by
    rw [sa8Eq]; exact p1.window.at_ (by decide : 3536 ≤ 32712)
  have fr1 : Musl.Fmt.Region m1 B 336 := by
    rw [bEq]; exact regionAt_of_window p1.window (k := 4328) (n := 336) (by decide) (by decide)
  have o1Gp : memLoad m1 (Vfprintf.copy vf) 32 = 8 :=
    (load_from_above hAboveAct1 (by omega) (by omega)).trans hGp
  have o1Base : memLoad m1 (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall := by
    have a16 : (Vfprintf.copy vf + 16).toNat = (Vfprintf.copy vf).toNat + 16 :=
      toNat_add_ofNat (by omega : (Vfprintf.copy vf).toNat + 24 ≤ Memory.userLimit) (by decide : 16 < 24)
    exact (load_from_above hAboveAct1 (by change _ + 8 ≤ _; rw [a16]; omega) (by rw [a16]; omega)).trans hBase
  have o1SlotPtr : memLoad m1 (Print.saveArea pCall + u64 (8 * (1 : Fin 6).val)) 64 = ptr := by
    have hEq8 : Print.saveArea pCall + u64 (8 * (1 : Fin 6).val) = Print.saveArea pCall + 8 := rfl
    rw [hEq8]
    have sa8N : (Print.saveArea pCall + 8).toNat = (mainBase entry + 968).toNat - 3536 := by
      rw [← hEq8]; exact sa8Nat
    exact (load_from_above hAboveAct1 (by change _ + 8 ≤ _; rw [sa8N]; omega) (by rw [sa8N]; omega)).trans hSlotPtr
  have hStrArgIn : StringArgInput m1 B 0x41309d stdout (Vfprintf.copy vf) (Print.saveArea pCall) ptr (1 : Fin 6) bs 0 := by
    have outRep1 : FileRep m1 stdout .stdout := stdio1.staticOut
    have tbl1 := pointerTableLoads p1.rodata
    have cstrFmt1 := pieceFormatCString p1.rodata
    have cstrPtr1 := hPtrCstr m1 p1.rodata
    have hBHi : B.toNat + 336 ≤ Memory.userLimit := by omega
    have hApHi : (Vfprintf.copy vf).toNat + 24 ≤ Memory.userLimit := by omega
    have hAwArg {a : Ptr} {n : Nat} (hLo : a.toNat + n ≤ 0x419000) :
        Musl.Fmt.Print.Away m1 a n (argumentWrites B (Vfprintf.copy vf)) := by
      intro w hw
      simp only [argumentWrites, parserWrites, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact p1.window.injective.apart (Nat.le_trans hLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
      · exact p1.window.injective.apart (Nat.le_trans hLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
      · exact p1.window.injective.apart (Nat.le_trans hLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
    have hAwPars {a : Ptr} {n : Nat} (hLo : a.toNat + n ≤ 0x419000) :
        Musl.Fmt.Print.Away m1 a n (parserWrites B) := by
      intro w hw
      simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact p1.window.injective.apart (Nat.le_trans hLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
      · exact p1.window.injective.apart (Nat.le_trans hLo (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
    have hPtrLim : ptr.toNat + (bs.length + 1) ≤ 0x419000 := Nat.le_trans hPtrHi (by decide)
    have hPop : PopInput m1 B (Vfprintf.copy vf) .pointer (1 : Fin 6) (Print.saveArea pCall) := by
      have a192 := toNat_add_ofNat fr1.low (by decide : 192 < 336)
      refine ⟨tbl1.2.2.1, tbl1.2.2.2.1,
        ⟨⟨1, Print.saveArea pCall, by rw [apEq]; exact p1.window.readAt (k := 3952) (n := 24) (by decide) (by decide),
          o1Gp, o1Base, by rw [sa8Eq]; exact p1.window.readAt (k := 3536) (n := 8) (by decide) (by decide)⟩, rfl, rfl⟩,
        by rw [apEq]; exact p1.window.writeAt (k := 3952) (n := 4) (by decide) (by decide),
        fr1.writeAt 192 8 (by decide) (by decide),
        p1.window.injective.apart (by change _ + 8 ≤ _; omega) (by omega) (.inr (by dsimp only; omega)),
        p1.window.injective.apart (by change _ + 8 ≤ _; rw [a192]; omega) hApHi (.inl (by dsimp only; rw [a192]; omega)),
        p1.window.injective.apart (by omega) (by change _ + 8 ≤ _; rw [a192]; omega) (.inl (by dsimp only; rw [a192]; omega)),
        p1.window.injective.apart (by omega) (by omega) (.inl (by dsimp only; omega)),
        by rw [bSub8]; exact p1.window.readAt (k := 4336) (n := 8) (by decide) (by decide)⟩
    have hLetterVal : memLoad m1 ((0x41309d : BitVec 64) + 1#64) 8 = BitVec.ofNat 8 ArgKind.pointer.char := by
      have b1 := cstrFmt1.2.2 1 (by decide +kernel)
      have hVal : (PrintTemplate.piece.bytes ++ [0])[1]'(by decide +kernel) = 115 := by decide +kernel
      rw [show ((0x41309d : BitVec 64) + 1#64) = (0x41309d : BitVec 64) + BitVec.ofNat 64 1 by rfl, b1, hVal]; decide
    have hParser : DirectiveInput m1 B 0x41309d stdout (Vfprintf.copy vf) .pointer (1 : Fin 6) (Print.saveArea pCall) :=
      ⟨fr1, by rw [bSub8]; exact regionAt_of_window p1.window (k := 4336) (n := 8) (by decide) (by decide),
        p1.window.injective.apart hBHi (by omega) (.inr (by dsimp only; omega)),
        p1.window.injective.apart hBHi (by omega) (.inl (by dsimp only; omega)),
        cstrFmt1.2.1.sub (by decide) (by decide +kernel), hLetterVal,
        hAwArg (by decide), o1File, by decide, outRep1.readable.sub (Nat.le_refl _) (by decide),
        clear8_of_32 hClearO1, hAwArg (by decide), o1Va,
        tbl1.1, tbl1.2.1, hAwPars (by decide), hPop,
        fun w hw => by
          simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact p1.window.injective.apart hApHi (by dsimp only; omega) (.inr (by dsimp only; omega))
          · exact p1.window.injective.apart hApHi (by dsimp only; omega) (.inr (by dsimp only; omega)),
        fun w hw => by
          simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact p1.window.injective.apart (by change _ + 8 ≤ _; omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
          · exact p1.window.injective.apart (by change _ + 8 ≤ _; omega) (by dsimp only; omega) (.inr (by dsimp only; omega)),
        hAwPars (by decide),
        tbl1.2.2.2.2.1, tbl1.2.2.2.2.2, hAwArg (by decide)⟩
    have hStrGeo : StringGeometry m1 B ptr bs :=
      ⟨by rw [scanEq]; exact regionAt_of_window p1.window (k := 4376) (n := 48) (by decide) (by decide),
        fr1, p1.window.injective.apart hBHi (by omega) (.inr (by dsimp only; omega)),
        by intro h; rw [h] at hPtrLo; simp at hPtrLo, cstrPtr1,
        by unfold intMax; omega,
        p1.window.injective.apart (Nat.le_trans hPtrLim (by decide)) (by omega) (.inl (by dsimp only; omega)),
        p1.window.injective.apart (Nat.le_trans hPtrLim (by decide)) (by omega) (.inl (by dsimp only; omega))⟩
    have hOut1 : stdout.toNat + 1 ≤ 0x419000 := by decide
    refine ⟨hParser, o1SlotPtr, hStrGeo, hAwArg hPtrLim,
      p1.window.injective.apart (by decide) (by omega) (.inl (by dsimp only; omega)),
      o1Lim, by unfold intMax; omega⟩
  refine ⟨Vfprintf.copy vf, Print.saveArea pCall, (1 : Fin 6), hStrArgIn, ?_⟩
  intro mid d2 hStrCh hCstrMid hPrecMid site2
  have hDispFoot : KeptBytes m1 (Musl.Fmt.Print.dispatched m1 B (Vfprintf.copy vf) .pointer (1 : Fin 6) (Print.saveArea pCall))
      [(B + 112#64, 4), (B + 96#64, 4), (B + 136#64, 4), (B + 112#64, 8), (B - 8#64, 8),
       (Vfprintf.copy vf, 4), (B + 192#64, 8), (B + 112#64, 4)] := by
    unfold Musl.Fmt.Print.dispatched Musl.Fmt.Print.letterStore Musl.Fmt.Print.fetched Musl.Fmt.Print.poppedMem
      Musl.Fmt.Print.popLink Musl.Fmt.Print.directiveMem
    exact (((((((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans
      (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans
      (KeptBytes.store ..)).trans (KeptBytes.store ..)
  have midFr : Musl.Fmt.Region mid B 336 := fr1.ofSpace (hDispFoot.trans hStrCh).space
  have hSub8Mid : Apart mid B 336 (B - 8#64) 8 :=
    Apart.of_space' (hDispFoot.trans hStrCh).space (p1.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega)))
  obtain ⟨hPrefFoot, d2_56, d2_96, d2_128, d2_136⟩ := prefixSlots midFr hSub8Mid bs.length hPrecMid
  have hS2Mem : d2.mem = Musl.Fmt.Print.prefixLink mid B 0 bs.length := site2.memory
  rw [← hS2Mem] at hPrefFoot d2_56 d2_96 d2_128 d2_136
  let W2 := ([(B + 112#64, 4), (B + 96#64, 4), (B + 136#64, 4), (B + 112#64, 8), (B - 8#64, 8),
    (Vfprintf.copy vf, 4), (B + 192#64, 8), (B + 112#64, 4)] ++ stringChanges B) ++
    [(B + 56#64, 4), (B + 96#64, 4), (B + 128#64, 8), (B - 8#64, 8)]
  have hFr2 : KeptBytes m1 d2.mem W2 := (hDispFoot.trans hStrCh).trans hPrefFoot
  have hW2Facts : ∀ w ∈ W2,
      ((mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry)).toNat) ∧
      (w.1.toNat + w.2 ≤ actual.rsp.toNat ∨ w = (Vfprintf.copy vf, 4)) ∧
      NumDisjoint (B + 144#64, 8) w ∧
      (∀ off : Nat, 280 ≤ off → off + 8 ≤ 336 → NumDisjoint (B + BitVec.ofNat 64 off, 8) w) :=
    pieceW2Facts hLow hHi hSb spNat actNat bNat rfl bSub8Nat bSub48Nat apNat fr1.low
  obtain ⟨pD2, stdioD2, inputD2, spentD2, _, loadLoD2, quietD2⟩ :=
    afterStackLocalWrites p1 stdio1 input1 hFr2 (fun w hw => (hW2Facts w hw).1)
  have curD2 : d2.mem.current = some l.tid := by obtain ⟨_, eq⟩ := hFr2.eq; rw [eq]; exact curO1
  have spD2 : d2.mem.currentSpace? = some sp := by obtain ⟨_, eq⟩ := hFr2.eq; rw [eq]; exact spO1
  have d2Ret : d2.Returnable :=
    ⟨by rw [site2.sp, bSub8]; exact pD2.window.readAt (k := 4336) (n := 8) (by decide) (by decide),
     by change d2.ret.toNat < Memory.userLimit; rw [site2.ret]; decide⟩
  have d2Fs : word d2.args 53 = 0x418078 :=
    (congrArg Prod.fst (site2.ctrl.trans orig1.ctrl)).trans hFs
  have d2Df : (d2.args[22]'(by decide)).get 1 = 0 :=
    (congrArg (Value.get 1) (site2.df.trans orig1.df)).trans hDf
  have d2File : memLoad d2.mem (B + 144#64) 64 = stdout := by
    have a144 := toNat_add_ofNat fr1.low (by decide : 144 < 336)
    refine (hFr2.load (a := B + 144#64) (n := 64) (by rw [a144]; omega) ?_).trans o1File
    intro w hw; have wf := hW2Facts w hw
    exact p1.window.injective.apart (by rw [a144]; omega) (by omega) wf.2.2.1
  have d2Saved : Musl.Fmt.Print.SavedFrame actual B d2.mem := by
    apply savedFrame_of_load o1Saved (fr1.ofSpace hFr2.space)
    intro off hlo hhi
    have aOff := toNat_add_ofNat fr1.low (by omega : off < 336)
    apply hFr2.load (a := B + BitVec.ofNat 64 off) (n := 64) (by rw [aOff]; omega)
    intro w hw; have wf := hW2Facts w hw
    exact p1.window.injective.apart (by rw [aOff]; omega) (by omega) (wf.2.2.2 off hlo hhi)
  have d2AboveAct : ∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte d2.mem x = memByte actual.mem x := by
    intro x hge hlt hDisj
    have h1 : memByte d2.mem x = memByte m1 x := by
      apply hFr2.bytes x hlt
      intro w hw; have wf := hW2Facts w hw
      apply p1.window.injective.apart (by omega) (by omega)
      rcases wf.2.1 with hLe | rfl
      · exact .inr (by dsimp only; omega)
      · exact hDisj
    exact h1.trans (hAboveAct1 x hge hlt)
  apply stdoutFwritexUse pD2 stdioD2 inputD2 curD2 spD2 site2.file site2.length
    (by unfold Fwritex.src; rw [site2.source]; exact site2.bytes)
    (Nat.zero_le _) hLim (by simp [stringOutput]) d2Fs d2Df d2Ret
    (off := 4336) (by decide) (by decide) (site2.sp.trans bSub8)
    (by unfold Fwritex.src; rw [site2.source]; exact ⟨by simp [stringOutput]; decide, fun _ h => by simp [stringOutput] at h⟩)
    (by unfold Fwritex.src; rw [site2.source]; simp [stringOutput]; decide)
    (.inl (by unfold Fwritex.src; rw [site2.source]; simp [stringOutput]))
    (by rw [spentD2]; simp [stringOutput]; omega) quietD2
  intro o2 post2
  obtain ⟨p2, stdio2, input2, spent2, above2, cur2, sp2, flag2, sbk2, fs2⟩ := post2
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p1.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨sbkD2, spD2_, fsD2_⟩ := sbk_of_stackWrites p1 hFr2 (by
    intro w hw; have wf := hW2Facts w hw
    exact ⟨wf.1.1, by rcases wf.2.1 with hLe | rfl; omega; dsimp only; omega⟩)
  have curO2 : o2.store.current = some l.tid := cur2.trans curD2
  have spO2 : o2.store.currentSpace? = some sp := sp2.trans spD2
  have hClearO2 : memLoad o2.store stdout 32 &&& 32#32 = 0 := by
    rw [flag2 (by unfold Fwritex.count; rw [site2.length]; rfl), loadLoD2 _ _ (by decide)]; exact hClearO1
  have hAboveB2 : ∀ x : Ptr, B.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o2.store x = memByte d2.mem x :=
    fun x hge hlt => above2 x (by rw [site2.sp, bSub8Nat]; omega) hlt
  have fr2 : Musl.Fmt.Region o2.store B 336 := by
    rw [bEq]; exact regionAt_of_window p2.window (k := 4328) (n := 336) (by decide) (by decide)
  have o2LoadB (off bits : Nat) (hlo : off < 336) (hhi : off + bits / 8 ≤ 336) :
      memLoad o2.store (B + BitVec.ofNat 64 off) bits =
      memLoad d2.mem (B + BitVec.ofNat 64 off) bits := by
    have aOff := toNat_add_ofNat fr2.low hlo
    exact load_from_above hAboveB2 (by rw [aOff]; omega) (by rw [aOff]; omega)
  have o2File : memLoad o2.store (B + 144#64) 64 = stdout := (o2LoadB 144 64 (by decide) (by decide)).trans d2File
  have o2Saved : Musl.Fmt.Print.SavedFrame actual B o2.store :=
    savedFrame_of_load d2Saved fr2 (fun off _ hhi => o2LoadB off 64 (by omega) (by omega))
  have o2Spent : Loop.pipeSpent l o2.store ≤ Loop.pipeSpent l actual.mem := by
    have h0 : (Fwritex.count d2).toNat = 0 := by unfold Fwritex.count; rw [site2.length]; rfl
    rw [h0, spentD2, Nat.add_zero] at spent2; omega
  have o2AboveAct : ∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte o2.store x = memByte actual.mem x :=
    fun x hge hlt hd => (hAboveB2 x (by omega) hlt).trans (d2AboveAct x hge hlt hd)
  refine ⟨⟨fr2, (o2LoadB 56 32 (by decide) (by decide)).trans d2_56,
    (o2LoadB 96 32 (by decide) (by decide)).trans d2_96,
    (o2LoadB 128 64 (by decide) (by decide)).trans d2_128,
    (o2LoadB 136 32 (by decide) (by decide)).trans d2_136,
    (fun h => by cases h), by unfold intMax; decide⟩, ?_, fun h => by cases h⟩
  intro _
  exact piecePayloadReady p2 stdio2 input2 curO2 spO2 hFs hDf orig1 hRsp hClearO2 o2File o2Saved o2Spent o2AboveAct
    ((o1Sbk.trans sbkD2).trans (sbk2.mono (by rw [site2.sp, bSub8Nat]; omega)))
    (sp2.trans (spD2_.trans o1SpEq)) (fs2.trans (fsD2_.trans o1FsEq))
    hPtrHi hPtrCstr hNoLF hLen hLim hBudget

private theorem pieceEmitEntry {l entry H sp limit actual vf pCall remaining ptr bs}
    (p : ChatPersistent l entry actual.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := actual.mem })
    (input : PipeInputWindow l { l.initial with external := actual.mem } remaining)
    (cur : actual.mem.current = some l.tid)
    (hSp : actual.mem.currentSpace? = some sp)
    (hFile : word actual.args 7 = stdout)
    (hFmt : word actual.args 6 = 0x41309d)
    (hVaArg : word actual.args 2 = Vfprintf.copy vf)
    (hFs : word actual.args 53 = 0x418078)
    (hDf : (actual.args[22]'(by decide)).get 1 = 0)
    (hRet : actual.Returnable)
    (hClear : memLoad actual.mem stdout 32 &&& 32#32 = 0)
    (hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584)
    (hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hRsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000)
    (hGp : memLoad actual.mem (Vfprintf.copy vf) 32 = 8)
    (hBase : memLoad actual.mem (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall)
    (hSlotPtr : memLoad actual.mem (Print.saveArea pCall + 8) 64 = ptr)
    (hPtrLo : 0x413000 ≤ ptr.toNat) (hPtrHi : ptr.toNat + (bs.length + 1) ≤ 0x415de8)
    (hPtrCstr : ∀ m', RodataAtLaunch m' → CString m' ptr bs)
    (hNoLF : (10 : UInt8) ∉ bs)
    (hLen : bs.length ≤ limit) (hLim : limit ≤ 3072)
    (hBudget : Loop.pipeSpent l actual.mem + bs.length ≤ Spec.Llama2c.outMax) :
    EmitEntry .piece
      ⟨actual, [.str ptr bs], [.arg (.str ptr bs)],
        CorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem,
        stdoutWriterChoice l sp limit⟩ := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [hRsp]; exact p.window.at_ (by decide : 4000 ≤ 32712)
  have bEq : coreBase actual = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
    unfold coreBase; rw [hRsp]; exact bv_sub_sub _ 4000 328
  have bNat : (coreBase actual).toNat = (mainBase entry + 968).toNat - 4328 := by
    rw [bEq]; exact p.window.at_ (by decide : 4328 ≤ 32712)
  have bSub8 : coreBase actual - 8#64 = (mainBase entry + 968) - BitVec.ofNat 64 4336 := by
    rw [bEq]; exact bv_sub_sub _ 4328 8
  have bSub8Nat : (coreBase actual - 8#64).toNat = (mainBase entry + 968).toNat - 4336 := by
    rw [bSub8]; exact p.window.at_ (by decide : 4336 ≤ 32712)
  have hTotalEq : (EmitContext.bytes (s := formatterSink l) (writer := Fwritex.stdoutWriterSpec)
      ⟨actual, [.str ptr bs], [.arg (.str ptr bs)],
        CorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem,
        stdoutWriterChoice l sp limit⟩ .piece).length = bs.length := by
    simp [EmitContext.bytes, EmitContext.values, Musl.Fmt.renderTemplate, Musl.Fmt.Print.Operand.value, Musl.Fmt.ArgVal.render]
  have hBind : Musl.Fmt.Print.Binds (Musl.Fmt.Print.segments .piece) [.str ptr bs] [.arg (.str ptr bs)] :=
    .arg (.str ptr bs) .nil
  have hRoom : Musl.Fmt.Region actual.mem (coreBase actual) 336 := by
    rw [bEq]; exact regionAt_of_window p.window (k := 4328) (n := 336) (by decide) (by decide)
  refine ⟨rfl, hBind, hRet, hRoom, ?_⟩
  intro m0 hSaved0 hKept0 hFileSlot0 hVaSlot0
  obtain ⟨p0, stdio0, input0, spent0, _, loadLo0, quiet0⟩ :=
    afterStackLocalWrites p stdio input hKept0 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  have hClear0 : memLoad m0 stdout 32 &&& 32#32 = 0 := by
    rw [loadLo0 _ _ (by decide)]; exact hClear
  have hKeptAbove0 : ∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte m0 x = memByte actual.mem x := by
    intro x hge hlt; apply hKept0.bytes x hlt
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
  have hLitIn0 : LiteralInput m0 (coreBase actual) 0x41309d stdout [] ([Musl.Fmt.Print.Item.arg (.str ptr bs)].flatMap Musl.Fmt.Print.Item.bytes) := by
    have outRep0 : FileRep m0 stdout .stdout := stdio0.staticOut
    have hItemBytes : ([Musl.Fmt.Print.Item.arg (.str ptr bs)].flatMap Musl.Fmt.Print.Item.bytes) = PrintTemplate.piece.bytes := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Musl.Fmt.Print.Item.bytes,
        Musl.Fmt.Print.Item.segment, Musl.Fmt.Print.Segment.bytes, Musl.Fmt.Print.Operand.kind]
      decide +kernel
    rw [hItemBytes]
    have hCstr := pieceFormatCString p0.rodata
    have hBHi : (coreBase actual).toNat + 328 ≤ Memory.userLimit := by omega
    have hReg0 : Musl.Fmt.Region m0 (coreBase actual) 336 := by
      rw [bEq]; exact regionAt_of_window p0.window (k := 4328) (n := 336) (by decide) (by decide)
    have hPush0 : Writable Img.code m0 (coreBase actual - 8#64) 8 := by
      rw [bSub8]; exact p0.window.writeAt (k := 4336) (n := 8) (by decide) (by decide)
    have hOut1 : stdout.toNat + 1 ≤ 0x419000 := by decide
    have hAddr1 : ((0x41309d : BitVec 64) + u64 ([] : List UInt8).length + 1#64) = (0x41309d : BitVec 64) + BitVec.ofNat 64 1 := by decide
    refine ⟨hReg0, hPush0,
      hCstr, fun w _ _ h => by simp at h, by decide +kernel, by simp,
      .inr ⟨by decide +kernel, by rw [hAddr1]; exact hCstr.2.1.sub (by decide) (by decide +kernel), ?_⟩,
      hFileSlot0.trans hFile, by decide, outRep0.readable.sub (Nat.le_refl _) (by decide),
      clear8_of_32 hClear0,
      p0.window.injective.apart (by decide) hBHi (.inl (by dsimp only; omega))⟩
    have b1 := hCstr.2.2 1 (by decide +kernel)
    have hVal : (PrintTemplate.piece.bytes ++ [0])[1]'(by decide +kernel) = 115 := by decide +kernel
    rw [hAddr1, b1, hVal]; decide
  refine ⟨by change SuccessfulBytes (formatterSink l) (word actual.args 7) [] actual.mem m0; rw [hFile]; exact quiet0, ?_⟩
  change EmitReady (stdoutWriterChoice l sp limit) actual (coreBase actual) (word actual.args 7)
    _ _ [.arg (.str ptr bs)] (word actual.args 6) 0 0 m0
  rw [hFile, hFmt, hTotalEq]
  refine ⟨hLitIn0, by unfold intMax; decide, ?_⟩
  intro v0 orig0 _ d1 site1
  obtain ⟨pD1, stdioD1, inputD1, spentD1, _, loadLoD1, quietD1⟩ :=
    afterStackLocalWrites p0 stdio0 input0 site1.footprint (by
      intro w hw; simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (dsimp only; omega))
  have curD1 : d1.mem.current = some l.tid := by
    obtain ⟨_, e0⟩ := hKept0.eq; obtain ⟨_, e1⟩ := site1.footprint.eq; rw [e1, e0]; exact cur
  have spD1 : d1.mem.currentSpace? = some sp := by
    obtain ⟨_, e0⟩ := hKept0.eq; obtain ⟨_, e1⟩ := site1.footprint.eq; rw [e1, e0]; exact hSp
  have d1Ret : d1.Returnable :=
    ⟨by rw [site1.sp, bSub8]; exact pD1.window.readAt (k := 4336) (n := 8) (by decide) (by decide),
     by change d1.ret.toNat < Memory.userLimit; rw [site1.link]; decide⟩
  have d1Fs : word d1.args 53 = 0x418078 :=
    (congrArg Prod.fst (site1.ctrl.trans orig0.ctrl)).trans hFs
  have d1Df : (d1.args[22]'(by decide)).get 1 = 0 :=
    (congrArg (Value.get 1) (site1.df.trans orig0.df)).trans hDf
  have hSub8_0 : Apart m0 (coreBase actual) 336 (coreBase actual - 8#64) 8 :=
    p0.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  obtain ⟨_, d1_128, d1_136, d1_144, d1_120, d1Saved⟩ :=
    literalSlots hLitIn0.region hSub8_0 hSaved0 (hFileSlot0.trans hFile) (hVaSlot0.trans hVaArg)
  rw [← site1.memory] at d1_128 d1_136 d1_144 d1_120 d1Saved
  apply stdoutFwritexUse pD1 stdioD1 inputD1 curD1 spD1 site1.file site1.length
    (by unfold Fwritex.src; rw [site1.source]; exact site1.bytes)
    (Nat.zero_le _) hLim (by simp) d1Fs d1Df d1Ret
    (off := 4336) (by decide) (by decide) (site1.sp.trans bSub8)
    (by unfold Fwritex.src; rw [site1.source]; exact ⟨by decide, fun _ h => by simp at h⟩)
    (by unfold Fwritex.src; rw [site1.source]; decide)
    (.inl (by unfold Fwritex.src; rw [site1.source]; decide))
    (by rw [spentD1, spent0]; simp; omega) quietD1
  intro o1 post1
  obtain ⟨p1, stdio1, input1, spent1, above1, cur1, sp1, flag1, sbk1, fs1⟩ := post1
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨sbk0, sp0_, fs0_⟩ := sbk_of_stackWrites p hKept0 (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  obtain ⟨sbkD1, spD1_, fsD1_⟩ := sbk_of_stackWrites p0 site1.footprint (by
    intro w hw; simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> (dsimp only; omega))
  have hAboveB1 : ∀ x : Ptr, (coreBase actual).toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o1.store x = memByte d1.mem x :=
    fun x hge hlt => above1 x (by rw [site1.sp, bSub8Nat]; omega) hlt
  have hAboveAct1 : ∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o1.store x = memByte actual.mem x := by
    intro x hge hlt
    have h1 := hAboveB1 x (by omega) hlt
    have h2 : memByte d1.mem x = memByte m0 x := by
      apply site1.footprint.bytes x hlt
      intro w hw; simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact p0.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      · exact p0.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    exact h1.trans (h2.trans (hKeptAbove0 x hge hlt))
  have fr1 : Musl.Fmt.Region o1.store (coreBase actual) 336 := by
    rw [bEq]; exact regionAt_of_window p1.window (k := 4328) (n := 336) (by decide) (by decide)
  have o1LoadB (off bits : Nat) (hlo : off < 336) (hhi : off + bits / 8 ≤ 336) :
      memLoad o1.store (coreBase actual + BitVec.ofNat 64 off) bits =
      memLoad d1.mem (coreBase actual + BitVec.ofNat 64 off) bits := by
    have aOff := toNat_add_ofNat fr1.low hlo
    exact load_from_above hAboveB1 (by rw [aOff]; omega) (by rw [aOff]; omega)
  have o1Lim := (o1LoadB 128 32 (by decide) (by decide)).trans d1_128
  have o1Cnt := (o1LoadB 136 32 (by decide) (by decide)).trans d1_136
  have o1File := (o1LoadB 144 64 (by decide) (by decide)).trans d1_144
  have o1Va := (o1LoadB 120 64 (by decide) (by decide)).trans d1_120
  have o1Saved : Musl.Fmt.Print.SavedFrame actual (coreBase actual) o1.store :=
    savedFrame_of_load d1Saved fr1 (fun off _ hhi => o1LoadB off 64 (by omega) (by omega))
  have o1Spent : Loop.pipeSpent l o1.store ≤ Loop.pipeSpent l actual.mem := by
    have h0 : (Fwritex.count d1).toNat = 0 := by unfold Fwritex.count; rw [site1.length]; rfl
    rw [h0, spentD1, spent0, Nat.add_zero] at spent1; exact spent1
  have hClearO1 : memLoad o1.store stdout 32 &&& 32#32 = 0 := by
    rw [flag1 (by unfold Fwritex.count; rw [site1.length]; rfl), loadLoD1 _ _ (by decide)]; exact hClear0
  refine ⟨⟨fr1, o1Cnt, by unfold intMax; decide⟩, ?_⟩
  intro w1 orig1 _
  exact pieceDirectiveReady p1 stdio1 input1 (cur1.trans curD1) (sp1.trans spD1) hFs hDf orig1
    hVfRsp hPRsp hRsp hClearO1 o1Lim o1File o1Va o1Saved o1Spent hAboveAct1
    ((sbk0.trans sbkD1).trans (sbk1.mono (by rw [site1.sp, bSub8Nat]; omega)))
    (sp1.trans (spD1_.trans sp0_)) (fs1.trans (fsD1_.trans fs0_))
    hGp hBase hSlotPtr
    hPtrLo hPtrHi hPtrCstr hNoLF hLen hLim hBudget

/-! ### Unified `printf` driver (`stdoutPrintf`) -/

/-- The two `printf` templates used by chat's prompt and assistant guides. -/
inductive GuidePrintfKind where
  | assistant
  | piece (ptr : Ptr) (bs : List UInt8)

def GuidePrintfKind.template : GuidePrintfKind → PrintTemplate
  | .assistant => .assistant
  | .piece _ _ => .piece

def GuidePrintfKind.emitted : GuidePrintfKind → List UInt8
  | .assistant => assistantGuide
  | .piece _ bs => bs

def GuidePrintfKind.formatPtr : GuidePrintfKind → Ptr
  | .assistant => 0x4130b4
  | .piece _ _ => 0x41309d

def GuidePrintfKind.Valid : GuidePrintfKind → Prop
  | .assistant => True
  | .piece ptr bs =>
      0x413000 ≤ ptr.toNat ∧ ptr.toNat + (bs.length + 1) ≤ 0x415de8 ∧
      (∀ m, RodataAtLaunch m → CString m ptr bs) ∧ (10 : UInt8) ∉ bs ∧ bs.length ≤ 32

/-- Uniform `CallsSegment` budget for `printf` on template `t` (independent of
    whether stdout is freshly oriented or already oriented). -/
noncomputable def stdoutPrintfBudget (l : Launch) (t : PrintTemplate) : Nat :=
  3100 + (Musl.Fmt.Print.emitContractWithTimers l.initial l.tid Musl.Fmt.Print.alignedRead
    (formatterSink l) t Fwritex.stdoutWriterContract 3100).choose + 107 + 21

private theorem mask_clear32_48 (x : BitVec 32) :
    (x &&& 0xffffffdf#32) &&& ~~~(48 : BitVec 32) = x &&& ~~~(48 : BitVec 32) := by
  rw [BitVec.and_assoc, show (0xffffffdf#32 &&& ~~~(48 : BitVec 32)) = ~~~(48 : BitVec 32) by decide]

private theorem mask_clear32_32 (x : BitVec 32) :
    (x &&& 0xffffffdf#32) &&& 32#32 = 0 := by
  rw [BitVec.and_assoc, show (0xffffffdf#32 &&& 32#32) = 0#32 by decide, BitVec.and_zero]; rfl

private theorem mask_or32_48 (x y : BitVec 32) :
    (x ||| (y &&& 32#32)) &&& ~~~(48 : BitVec 32) = x &&& ~~~(48 : BitVec 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  have h0 : (32#32 : BitVec 32).getLsbD i = false ∨ (~~~(48 : BitVec 32)).getLsbD i = false := by
    revert i hi; decide
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> rcases h0 with h32 | h48 <;> simp_all

private theorem towrite_denied_false (x : BitVec 32) (h : x &&& ~~~(48 : BitVec 32) = 5#32) :
    Towrite.denied x = false := by
  unfold Towrite.denied
  have hEq : x.setWidth 8 &&& 8#8 = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h3 := congrArg (fun v : BitVec 32 => v.getLsbD 3) h
    have hBit3 : x.getLsbD 3 = false := by
      simp only [BitVec.getLsbD_and] at h3
      revert h3; cases x.getLsbD 3 <;> decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h3i : i = 3
    · subst h3i; rw [hBit3]; decide
    · have : (8#8 : BitVec 8).getLsbD i = false := by revert i hi h3i; decide
      simp [this]
  simp [hEq]

private theorem timersExpired_trans {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih h2)

private theorem vf_base_eq {x : Ptr} {vf : Call} (h : vf.rsp = x - BitVec.ofNat 64 3584) :
    Vfprintf.base vf = x - BitVec.ofNat 64 3992 := by
  unfold Vfprintf.base; rw [h]; bv_omega

private theorem vf_cs_eq {x : Ptr} {vf : Call} (h : vf.rsp = x - BitVec.ofNat 64 3584) :
    Vfprintf.coreSlot vf = x - BitVec.ofNat 64 4000 := by
  unfold Vfprintf.coreSlot Vfprintf.base; rw [h]; bv_omega

private theorem vf_err_eq {x : Ptr} {vf : Call} (h : vf.rsp = x - BitVec.ofNat 64 3584) :
    Vfprintf.errSlot vf = x - BitVec.ofNat 64 3980 := by
  unfold Vfprintf.errSlot Vfprintf.base; rw [h]; bv_omega

private theorem vf_sf_eq {x : Ptr} {vf : Call} (h : vf.rsp = x - BitVec.ofNat 64 3584) :
    Vfprintf.savedFormat vf = x - BitVec.ofNat 64 3976 := by
  unfold Vfprintf.savedFormat Vfprintf.base; rw [h]; bv_omega

private theorem vf_cp_eq {x : Ptr} {vf : Call} (h : vf.rsp = x - BitVec.ofNat 64 3584) :
    Vfprintf.copy vf = x - BitVec.ofNat 64 3952 := by
  unfold Vfprintf.copy Vfprintf.base; rw [h]; bv_omega

private theorem vf_cp16_eq {x : Ptr} {vf : Call} (h : vf.rsp = x - BitVec.ofNat 64 3584) :
    Vfprintf.copy vf + 16 = x - BitVec.ofNat 64 3936 := by
  unfold Vfprintf.copy Vfprintf.base; rw [h]; bv_omega

private theorem vf_b56_eq {x : Ptr} {vf : Call} (h : vf.rsp = x - BitVec.ofNat 64 3584) :
    Vfprintf.base vf + 56 = x - BitVec.ofNat 64 3936 := by
  unfold Vfprintf.base; rw [h]; bv_omega

private theorem sa8_eq {x : Ptr} {pCall : Call} (h : pCall.rsp = x - BitVec.ofNat 64 3360) :
    Print.saveArea pCall + 8 = x - BitVec.ofNat 64 3536 := by
  unfold Print.saveArea StackWords.slot; rw [h]
  change (x - BitVec.ofNat 64 3360) - BitVec.ofNat 64 (8 * 23) + 8 = _; bv_omega

private theorem current_afterTimersG {m k : KernelData} (elapsed : TimersExpired m k) :
    k.current = m.current := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem fs_afterTimersG {m k : KernelData} (elapsed : TimersExpired m k) :
    k.fileSystem = m.fileSystem := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem reachableTimersQuiet_of_chatPersistent {l entry k}
    (p : ChatPersistent l entry k) (cur : k.current = some l.tid) :
    ReachableTimersQuiet { l.initial with external := k } l.tid := by
  obtain ⟨_, hVT⟩ := p.timers
  intro fd f state deadline hDesc hTgt hArmed
  unfold LinuxUserPrelude.descriptorFile? at hDesc
  dsimp only at hDesc
  cases hTask : k.task? l.tid with
  | none => simp [hTask] at hDesc
  | some task =>
    simp only [hTask, Option.bind_some, Bind.bind] at hDesc
    cases hFT : k.fileTable? task.fileTable with
    | none => simp [hFT] at hDesc
    | some ft =>
      simp only [hFT, Option.bind_some] at hDesc
      cases hEntry : ft.descriptors[fd]? with
      | none => simp [hEntry] at hDesc
      | some ent =>
        simp [hEntry] at hDesc
        have hSel : k.currentFileTable? = some ft := by
          unfold KernelData.currentFileTable? KernelData.currentTask?
          rw [cur, Option.bind_some, hTask, Option.bind_some, hFT]
        have hQ := hVT.quiet ft hSel fd ent hEntry
        simp only [armedTimers, Std.TreeMap.getElem?_filter'] at hQ
        change k.openFiles.openFiles[ent.openFileId]? = some f at hDesc
        rw [hDesc] at hQ
        simp [isArmed, hTgt, hArmed, Option.filter] at hQ

private theorem printWrites_bounds {l entry} {pCall : Call}
    (p : ChatPersistent l entry pCall.mem)
    (hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360) :
    ∀ w ∈ Print.writes pCall false,
      (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ pCall.rsp.toNat := by
  have hLow := p.window.low; have hHi := p.window.high
  have pNat : pCall.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hPRsp]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  intro w hw
  obtain ⟨k, hk1, hk2, hsz, heq⟩ := printfExplicitWrite hw
  have kEq : pCall.rsp - BitVec.ofNat 64 k = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + k) := by
    rw [hPRsp]; exact bv_sub_sub _ 3360 k
  have wNat : w.1.toNat = (mainBase entry + 968).toNat - (3360 + k) := by
    rw [heq, kEq]; exact p.window.at_ (by omega)
  exact ⟨by omega, by omega⟩

private theorem printLinked_vaVals {l entry} {pCall vf : Call}
    (p : ChatPersistent l entry pCall.mem)
    (hEntry : Print.Entry pCall) (hChild : Print.Child pCall false vf)
    (hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360) :
    memLoad vf.mem (Print.ap pCall) 32 = 8 ∧
    memLoad vf.mem (Print.ap pCall + 16) 64 = Print.saveArea pCall ∧
    memLoad vf.mem (Print.saveArea pCall + 8) 64 = word pCall.args 6 := by
  have hSlot := printfFirstArg hEntry hChild
  have hLow := p.window.low; have hHi := p.window.high
  have slotEq (i : Print.Slot) : StackWords.slot pCall i =
      (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
    unfold StackWords.slot; rw [hPRsp]; exact bv_sub_sub _ 3360 (8 * i.val)
  have slotNat (i : Print.Slot) : (StackWords.slot pCall i).toNat =
      (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
    have := i.isLt; rw [slotEq i]; exact p.window.at_ (by omega)
  have apNat : (Print.ap pCall).toNat = (mainBase entry + 968).toNat - 3568 := slotNat 26
  have chNat : (Print.childSlot pCall).toNat = (mainBase entry + 968).toNat - 3584 := slotNat 28
  have fpEq : Print.fpSlot pCall = (mainBase entry + 968) - BitVec.ofNat 64 3564 := by
    unfold Print.fpSlot Print.ap; rw [slotEq 26]; exact bv_sub_add _ 3568 4 (by decide)
  have fpNat : (Print.fpSlot pCall).toNat = (mainBase entry + 968).toNat - 3564 := by
    rw [fpEq]; exact p.window.at_ (by decide : 3564 ≤ 32712)
  have ap16Eq : Print.ap pCall + 16 = StackWords.slot pCall (24 : Print.Slot) := by
    unfold Print.ap; rw [slotEq 26, slotEq 24]; exact bv_sub_add _ 3568 16 (by decide)
  have pushFr := StackWords.save_kept pCall (Print.registerSpills pCall false) pCall.mem
  have kA : KeptBytes (Print.pushed pCall false) (Print.headerA pCall false) [(Print.ap pCall, 4)] := KeptBytes.store ..
  have kB : KeptBytes (Print.headerA pCall false) (Print.headerB pCall false) [(StackWords.slot pCall 25, 8)] := KeptBytes.store ..
  have kC : KeptBytes (Print.headerB pCall false) (Print.headerC pCall false) [(Print.fpSlot pCall, 4)] := KeptBytes.store ..
  have kH : KeptBytes (Print.headerC pCall false) (Print.header pCall false) [(StackWords.slot pCall 24, 8)] := KeptBytes.store ..
  have kL : KeptBytes (Print.header pCall false) (Print.linked pCall false) [(Print.childSlot pCall, 8)] := KeptBytes.store ..
  have gpA : memLoad (Print.headerA pCall false) (Print.ap pCall) 32 = 8 :=
    memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) (8 : BitVec 32) (pushFr.writable hEntry.gpWrite)
  have gpV : memLoad vf.mem (Print.ap pCall) 32 = 8 := by
    rw [hChild.memory]
    refine (((kB.trans kC).trans (kH.trans kL)).load (a := Print.ap pCall) (n := 32) (by omega) ?_).trans gpA
    intro w hw
    apply Apart.of_space' (kA.space.trans pushFr.space)
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · have s25 := slotNat 25; exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inl (by dsimp only; omega))
    · exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inl (by dsimp only; omega))
    · have s24 := slotNat 24; exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inl (by dsimp only; omega))
    · exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
  have baseH : memLoad (Print.header pCall false) (StackWords.slot pCall 24) 64 = Print.saveArea pCall :=
    memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) (Print.saveArea pCall)
      (((pushFr.trans kA).trans (kB.trans kC)).writable (hEntry.room.write 24 (by decide)))
  have baseV : memLoad vf.mem (Print.ap pCall + 16) 64 = Print.saveArea pCall := by
    rw [hChild.memory, ap16Eq]
    refine (kL.load (a := StackWords.slot pCall 24) (n := 64) (by have := slotNat 24; omega) ?_).trans baseH
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    apply Apart.of_space' (((kH.space.trans kC.space).trans (kB.space.trans kA.space)).trans pushFr.space)
    have s24 := slotNat 24
    exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
  exact ⟨gpV, baseV, hSlot⟩

private theorem vfDryWrites_bounds {l entry} {vf : Call}
    (pVf : ChatPersistent l entry vf.mem)
    (hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584) :
    (∀ w ∈ Vfprintf.dryWrites vf,
      (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ vf.rsp.toNat) ∧
    (∀ w ∈ Vfprintf.typeWrites vf ++ [(Vfprintf.copy vf, 16), (Vfprintf.base vf + 56, 8), (Vfprintf.coreSlot vf, 8)],
      (mainBase entry + 968).toNat - 4000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3888 ∧
      NumDisjoint (Vfprintf.savedFormat vf, 8) w) := by
  have hLow := pVf.window.low; have hHi := pVf.window.high
  have vfNat : vf.rsp.toNat = (mainBase entry + 968).toNat - 3584 := by
    rw [hVfRsp]; exact pVf.window.at_ (by decide : 3584 ≤ 32712)
  have bEq := vf_base_eq hVfRsp
  have mkOff (off n : Nat) (h1 : off ≤ 3992) (h2 : off + n ≤ 3992) :
      (Vfprintf.base vf + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3992 - off) := by
    have eq : Vfprintf.base vf + BitVec.ofNat 64 off = (mainBase entry + 968) - BitVec.ofNat 64 (3992 - off) := by
      rw [bEq]; exact bv_sub_add _ 3992 off h1
    rw [eq]; exact pVf.window.at_ (by omega)
  have sfNat : (Vfprintf.savedFormat vf).toNat = (mainBase entry + 968).toNat - 3976 := mkOff 16 8 (by decide) (by decide)
  have tNat : (Vfprintf.types vf).toNat = (mainBase entry + 968).toNat - 3928 := mkOff 64 16 (by decide) (by decide)
  have b96Nat : (Vfprintf.base vf + 96).toNat = (mainBase entry + 968).toNat - 3896 := mkOff 96 8 (by decide) (by decide)
  have b80Nat : (Vfprintf.base vf + 80).toNat = (mainBase entry + 968).toNat - 3912 := mkOff 80 16 (by decide) (by decide)
  have cpNat : (Vfprintf.copy vf).toNat = (mainBase entry + 968).toNat - 3952 := mkOff 40 16 (by decide) (by decide)
  have b56Nat : (Vfprintf.base vf + 56).toNat = (mainBase entry + 968).toNat - 3936 := mkOff 56 8 (by decide) (by decide)
  have csNat : (Vfprintf.coreSlot vf).toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [vf_cs_eq hVfRsp]; exact pVf.window.at_ (by decide : 4000 ≤ 32712)
  have hTail : ∀ w ∈ Vfprintf.typeWrites vf ++ [(Vfprintf.copy vf, 16), (Vfprintf.base vf + 56, 8), (Vfprintf.coreSlot vf, 8)],
      (mainBase entry + 968).toNat - 4000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3888 ∧
      NumDisjoint (Vfprintf.savedFormat vf, 8) w := by
    intro w hw
    simp only [Vfprintf.typeWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega, .inr (by dsimp only; omega)⟩
  refine ⟨?_, hTail⟩
  intro w hw
  rcases List.mem_append.mp hw with hSrc | hRem
  · rcases List.mem_append.mp hSrc with hSp | hTp
    · obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hSp
      have hb : 1 ≤ i.val := by
        simp only [Vfprintf.spills, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h | h | h | h | h | h <;> cases h <;> decide
      have eqI : StackWords.slot vf i = (mainBase entry + 968) - BitVec.ofNat 64 (3584 + 8 * i.val) := by
        unfold StackWords.slot; rw [hVfRsp]; exact bv_sub_sub _ 3584 (8 * i.val)
      have ilt := i.isLt
      have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
        rw [eqI]; exact pVf.window.at_ (by omega)
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have h := hTail w (List.mem_append_left _ hTp)
      exact ⟨by omega, by omega⟩
  · have h := hTail w (List.mem_append_right _ hRem)
    exact ⟨by omega, by omega⟩

private theorem vfDryMem_facts {l entry} {pCall vf : Call}
    (pVf : ChatPersistent l entry vf.mem) (hRoom : Vfprintf.DryRoom vf)
    (hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584)
    (hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hVfRetLow : vf.ret.toNat < Memory.userLimit)
    (hSrc : Vfprintf.source vf = Print.ap pCall)
    (hGpVf : memLoad vf.mem (Print.ap pCall) 32 = 8)
    (hBaseVf : memLoad vf.mem (Print.ap pCall + 16) 64 = Print.saveArea pCall)
    (hSlotVf : memLoad vf.mem (Print.saveArea pCall + 8) 64 = word pCall.args 6) :
    Vfprintf.Footer vf (Vfprintf.dryMem vf) ∧
    memLoad (Vfprintf.dryMem vf) (Vfprintf.savedFormat vf) 64 = word vf.args 6 ∧
    memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf) 32 = 8 ∧
    memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall ∧
    memLoad (Vfprintf.dryMem vf) (Print.saveArea pCall + 8) 64 = word pCall.args 6 := by
  have hLow := pVf.window.low; have hHi := pVf.window.high
  have vfNat : vf.rsp.toNat = (mainBase entry + 968).toNat - 3584 := by
    rw [hVfRsp]; exact pVf.window.at_ (by decide : 3584 ≤ 32712)
  have sfEq : Vfprintf.savedFormat vf = StackWords.slot vf (49 : Vfprintf.Slot) := by
    rw [vf_sf_eq hVfRsp]; unfold StackWords.slot; rw [hVfRsp, bv_sub_sub]; rfl
  have sfNat : (Vfprintf.savedFormat vf).toNat = (mainBase entry + 968).toNat - 3976 := by
    rw [vf_sf_eq hVfRsp]; exact pVf.window.at_ (by decide : 3976 ≤ 32712)
  have cpNat : (Vfprintf.copy vf).toNat = (mainBase entry + 968).toNat - 3952 := by
    rw [vf_cp_eq hVfRsp]; exact pVf.window.at_ (by decide : 3952 ≤ 32712)
  have b56Eq : Vfprintf.base vf + 56 = Vfprintf.copy vf + 16 :=
    (vf_b56_eq hVfRsp).trans (vf_cp16_eq hVfRsp).symm
  have b56Nat : (Vfprintf.base vf + 56).toNat = (mainBase entry + 968).toNat - 3936 := by
    rw [vf_b56_eq hVfRsp]; exact pVf.window.at_ (by decide : 3936 ≤ 32712)
  have csNat : (Vfprintf.coreSlot vf).toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [vf_cs_eq hVfRsp]; exact pVf.window.at_ (by decide : 4000 ≤ 32712)
  have sa8Nat : (Print.saveArea pCall + 8).toNat = (mainBase entry + 968).toNat - 3536 := by
    rw [sa8_eq hPRsp]; exact pVf.window.at_ (by decide : 3536 ≤ 32712)
  obtain ⟨hAllB, hTailB⟩ := vfDryWrites_bounds pVf hVfRsp
  have hPushFr := StackWords.save_kept vf (Vfprintf.spills vf) vf.mem
  have hTailFr : KeptBytes (Vfprintf.pushed vf) (Vfprintf.dryMem vf)
      (Vfprintf.typeWrites vf ++ [(Vfprintf.copy vf, 16), (Vfprintf.base vf + 56, 8), (Vfprintf.coreSlot vf, 8)]) :=
    (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans
      (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..))
  have footPush := Vfprintf.Footer.pushed hRoom.room hVfRetLow
  have footDry : Vfprintf.Footer vf (Vfprintf.dryMem vf) := by
    apply footPush.kept hTailFr
    intro i hi w hw
    have tb := hTailB w hw
    have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
      unfold StackWords.slot; rw [hVfRsp, bv_sub_sub]; exact pVf.window.at_ (by omega)
    exact Apart.of_space' hPushFr.space (pVf.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega)))
  have sfPush : memLoad (Vfprintf.pushed vf) (Vfprintf.savedFormat vf) 64 = word vf.args 6 := by
    rw [sfEq]
    exact StackWords.save_load vf hRoom.room (49 : Vfprintf.Slot) (Vfprintf.spills vf) vf.mem rfl (by
      intro q hq; simp only [Vfprintf.spills, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h | h | h | h <;> (rw [h]; dsimp only; decide))
  have sfDry : memLoad (Vfprintf.dryMem vf) (Vfprintf.savedFormat vf) 64 = word vf.args 6 := by
    refine (hTailFr.load (a := Vfprintf.savedFormat vf) (n := 64) (by omega) ?_).trans sfPush
    intro w hw
    have tb := hTailB w hw
    exact Apart.of_space' hPushFr.space (pVf.window.injective.apart (by omega) (by omega) tb.2.2)
  obtain ⟨cp128, cpBase⟩ := Vfprintf.dryCopy hRoom
    (pVf.window.injective.apart (by omega) (by omega) (.inl (by dsimp only; omega)))
    (pVf.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega)))
    (pVf.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega)))
  have cp32 : memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf) 32 = 8 := by
    rw [memLoad32_eq_setWidth_memLoad128, cp128, ← memLoad32_eq_setWidth_memLoad128, hSrc, hGpVf]
  have cp16 : memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall := by
    rw [← b56Eq, cpBase, hSrc, hBaseVf]
  have slotDry : memLoad (Vfprintf.dryMem vf) (Print.saveArea pCall + 8) 64 = word pCall.args 6 := by
    refine ((Vfprintf.dryFrame vf).load (a := Print.saveArea pCall + 8) (n := 64) (by omega) ?_).trans hSlotVf
    intro w hw; have ab := hAllB w hw
    exact pVf.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  exact ⟨footDry, sfDry, cp32, cp16, slotDry⟩

private theorem printfDryMemory {l entry} (kind : GuidePrintfKind) {d : Call}
    (pD : ChatPersistent l entry d.mem)
    (hFmt : word d.args 6 = kind.formatPtr)
    (hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000) :
    DryMemory kind.template d := by
  have hLow := pD.window.low; have hHi := pD.window.high; have hSb := pD.layout.stackBase
  have bEq : coreBase d = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
    unfold coreBase; rw [hDRsp]; exact bv_sub_sub _ 4000 328
  have bNat : (coreBase d).toNat = (mainBase entry + 968).toNat - 4328 := by
    rw [bEq]; exact pD.window.at_ (by decide : 4328 ≤ 32712)
  have hRoom : Musl.Fmt.Region d.mem (coreBase d) 336 := by
    rw [bEq]; exact regionAt_of_window pD.window (k := 4328) (n := 336) (by decide) (by decide)
  cases kind with
  | assistant =>
    have hCstr := assistantCString pD.rodata
    have hFmtLen : (PrintTemplate.assistant.bytes.length + 1) = 12 := by decide +kernel
    have hAstHi : (0x4130b4 : BitVec 64).toNat + 12 ≤ 0x419000 := by decide
    refine ⟨hRoom, ⟨hFmt ▸ hCstr, ?_⟩, trivial⟩
    dsimp only [GuidePrintfKind.template]
    rw [hFmt, hFmtLen]; dsimp only [GuidePrintfKind.formatPtr]
    exact pD.window.injective.apart (by decide) (by omega) (.inl (by dsimp only; omega))
  | piece ptr bs =>
    have hCstr := pieceFormatCString pD.rodata
    have tbl := pointerTableLoads pD.rodata
    have hFmtLen : (PrintTemplate.piece.bytes.length + 1) = 3 := by decide +kernel
    have hPcHi : (0x41309d : BitVec 64).toNat + 3 ≤ 0x419000 := by decide
    refine ⟨hRoom, ⟨hFmt ▸ hCstr, ?_⟩, ?_⟩
    · dsimp only [GuidePrintfKind.template]
      rw [hFmt, hFmtLen]; dsimp only [GuidePrintfKind.formatPtr]
      exact pD.window.injective.apart (by decide) (by omega) (.inl (by dsimp only; omega))
    · change DryTable d (coreBase d) .pointer
      refine ⟨⟨tbl.1, tbl.2.1.trans (Musl.Fmt.Print.tableValues .pointer).1.symm, ?_⟩⟩
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      have hSw : (stateWord .pointer).addr.toNat + (stateWord .pointer).size ≤ 0x419000 := by decide +kernel
      exact pD.window.injective.apart (Nat.le_trans hSw (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))

private theorem afterRenderMem {l entry H} (first : Bool) {vf : Call} {mChk : KernelData} {remaining}
    (pChk : ChatPersistent l entry mChk)
    (stdioChk : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mChk })
    (inputChk : PipeInputWindow l { l.initial with external := mChk } remaining)
    (hFirst : first = decide (field mChk stdout 32 64 = 0))
    (hStream : Vfprintf.stream vf = stdout)
    (hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584)
    (hSf : memLoad mChk (Vfprintf.savedFormat vf) 64 = word vf.args 6) :
    Vfprintf.BufferRoom first vf mChk ∧
    ChatPersistent l entry (Vfprintf.renderMem first vf mChk) ∧
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Vfprintf.renderMem first vf mChk } ∧
    PipeInputWindow l { l.initial with external := Vfprintf.renderMem first vf mChk } remaining ∧
    Loop.pipeSpent l (Vfprintf.renderMem first vf mChk) = Loop.pipeSpent l mChk ∧
    memLoad (Vfprintf.renderMem first vf mChk) stdout 32 &&& 32#32 = 0 ∧
    memLoad (Vfprintf.renderMem first vf mChk) (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk ∧
    (∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte (Vfprintf.renderMem first vf mChk) x = memByte mChk x) ∧
    StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk (Vfprintf.renderMem first vf mChk) ∧
    (Vfprintf.renderMem first vf mChk).current = mChk.current ∧
    (Vfprintf.renderMem first vf mChk).currentSpace? = mChk.currentSpace? ∧
    (Vfprintf.renderMem first vf mChk).fileSystem = mChk.fileSystem := by
  have hLow := pChk.window.low; have hHi := pChk.window.high; have hSb := pChk.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact pChk.window.at_ (by decide : 3352 ≤ 32712)
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact pChk.window.at_ (by decide : 3360 ≤ 32712)
  have errEq := vf_err_eq hVfRsp
  have errNat : (Vfprintf.errSlot vf).toNat = (mainBase entry + 968).toNat - 3980 := by
    rw [errEq]; exact pChk.window.at_ (by decide : 3980 ≤ 32712)
  have sfEq := vf_sf_eq hVfRsp
  have sfNat : (Vfprintf.savedFormat vf).toNat = (mainBase entry + 968).toNat - 3976 := by
    rw [sfEq]; exact pChk.window.at_ (by decide : 3976 ≤ 32712)
  have csEq := vf_cs_eq hVfRsp
  have csNat : (Vfprintf.coreSlot vf).toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [csEq]; exact pChk.window.at_ (by decide : 4000 ≤ 32712)
  have hOutLim : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
  have repChk := stdioChk.staticOut
  have hClrMask : ((memLoad mChk stdout 32 &&& 0xffffffdf#32) &&& ~~~(48 : BitVec 32)) =
      (memLoad mChk stdout 32 &&& ~~~(48 : BitVec 32)) := mask_clear32_48 _
  obtain ⟨pClr, stdioClr, inputClr, spentClr, _⟩ := afterStdoutFlags pChk stdioChk inputChk _ hClrMask
  have hClrEq : Vfprintf.cleared vf mChk = memStore mChk stdout (memLoad mChk stdout 32 &&& 0xffffffdf#32) := by
    unfold Vfprintf.cleared; rw [hStream]; rfl
  have kClr : KeptBytes mChk (Vfprintf.cleared vf mChk) [(stdout, 4)] := by rw [hClrEq]; exact KeptBytes.store ..
  have kErr : KeptBytes (Vfprintf.cleared vf mChk) (Vfprintf.flagsSaved vf mChk) [(Vfprintf.errSlot vf, 4)] := KeptBytes.store ..
  obtain ⟨pFS, stdioFS, inputFS, spentFS, _, loadLoFS, _⟩ :=
    afterStackLocalWrites (hClrEq ▸ pClr) (hClrEq ▸ stdioClr) (hClrEq ▸ inputClr) kErr (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  have clrFlag0 : memLoad (Vfprintf.cleared vf mChk) stdout 32 = memLoad mChk stdout 32 &&& 0xffffffdf#32 := by
    rw [hClrEq]; exact memLoad_memStore_kernel Img.code mChk stdout (by decide) (by decide) _ (repChk.writable.sub (Nat.le_refl _) (by decide))
  have fsFlag0 : memLoad (Vfprintf.flagsSaved vf mChk) stdout 32 = memLoad mChk stdout 32 &&& 0xffffffdf#32 :=
    (loadLoFS stdout 32 (by decide)).trans clrFlag0
  have fsClear : memLoad (Vfprintf.flagsSaved vf mChk) stdout 32 &&& 32#32 = 0 := by
    rw [fsFlag0]; exact mask_clear32_32 _
  have fsErrVal : memLoad (Vfprintf.flagsSaved vf mChk) (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk := by
    unfold Vfprintf.flagsSaved
    exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _
      (by rw [errEq]; exact (hClrEq ▸ pClr).window.writeAt (k := 3980) (n := 4) (by decide) (by decide))
  have fsField32 : field (Vfprintf.flagsSaved vf mChk) stdout 32 64 = field mChk stdout 32 64 := by
    have c32 : field (Vfprintf.cleared vf mChk) stdout 32 64 = field mChk stdout 32 64 := by
      apply kClr.load (a := stdout + 32) (n := 64) (by decide)
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact pChk.window.injective.apart (by decide) (by decide) (.inr (by decide))
    exact (loadLoFS (stdout + 32) 64 (by decide)).trans c32
  have fsAbove3976 : ∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte (Vfprintf.flagsSaved vf mChk) x = memByte mChk x := by
    intro x hge hlt
    have h1 : memByte (Vfprintf.flagsSaved vf mChk) x = memByte (Vfprintf.cleared vf mChk) x := by
      apply kErr.bytes x hlt; intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact (hClrEq ▸ pClr).window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have h2 : memByte (Vfprintf.cleared vf mChk) x = memByte mChk x := by
      apply kClr.bytes x hlt; intro w hw; obtain rfl := List.mem_singleton.mp hw
      have hOut4 : stdout.toNat + 4 ≤ 0x419000 := by decide
      exact pChk.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
    exact h1.trans h2
  have fsSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk (Vfprintf.flagsSaved vf mChk) := by
    have s1 : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk (Vfprintf.cleared vf mChk) :=
      StdoutBytesKept.of_bytes pChk kClr.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
    have s2 := (sbk_of_stackWrites (hClrEq ▸ pClr) kErr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)).1
    exact s1.trans s2
  have fsMeta : (Vfprintf.flagsSaved vf mChk).current = mChk.current ∧
      (Vfprintf.flagsSaved vf mChk).currentSpace? = mChk.currentSpace? ∧
      (Vfprintf.flagsSaved vf mChk).fileSystem = mChk.fileSystem := by
    obtain ⟨_, e1⟩ := kClr.eq; obtain ⟨_, e2⟩ := kErr.eq
    exact ⟨by rw [e2, e1], by rw [e2, e1]; rfl, by rw [e2, e1]⟩
  have fsSf : memLoad (Vfprintf.flagsSaved vf mChk) (Vfprintf.savedFormat vf) 64 = word vf.args 6 :=
    (load_from_above_nat fsAbove3976 (by change _ + 8 ≤ _; omega) (by omega)).trans hSf
  have finishLink {mB : KernelData} (pB : ChatPersistent l entry mB)
      (stdioB : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mB })
      (inputB : PipeInputWindow l { l.initial with external := mB } remaining)
      (spentB : Loop.pipeSpent l mB = Loop.pipeSpent l mChk)
      (clearB : memLoad mB stdout 32 &&& 32#32 = 0)
      (errB : memLoad mB (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk)
      (abB : ∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit → memByte mB x = memByte mChk x)
      (sbkB : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk mB)
      (metaB : mB.current = mChk.current ∧ mB.currentSpace? = mChk.currentSpace? ∧ mB.fileSystem = mChk.fileSystem) :
      ChatPersistent l entry (Vfprintf.linked .buffered vf mB) ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Vfprintf.linked .buffered vf mB } ∧
      PipeInputWindow l { l.initial with external := Vfprintf.linked .buffered vf mB } remaining ∧
      Loop.pipeSpent l (Vfprintf.linked .buffered vf mB) = Loop.pipeSpent l mChk ∧
      memLoad (Vfprintf.linked .buffered vf mB) stdout 32 &&& 32#32 = 0 ∧
      memLoad (Vfprintf.linked .buffered vf mB) (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk ∧
      (∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte (Vfprintf.linked .buffered vf mB) x = memByte mChk x) ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk (Vfprintf.linked .buffered vf mB) ∧
      (Vfprintf.linked .buffered vf mB).current = mChk.current ∧
      (Vfprintf.linked .buffered vf mB).currentSpace? = mChk.currentSpace? ∧
      (Vfprintf.linked .buffered vf mB).fileSystem = mChk.fileSystem := by
    have kL : KeptBytes mB (Vfprintf.linked .buffered vf mB) [(Vfprintf.coreSlot vf, 8)] := KeptBytes.store ..
    obtain ⟨pL, stdioL, inputL, spentL, _, loadLoL, _⟩ :=
      afterStackLocalWrites pB stdioB inputB kL (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨sbkL, spL, fsL⟩ := sbk_of_stackWrites pB kL (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨_, eqL⟩ := kL.eq
    refine ⟨pL, stdioL, inputL, spentL.trans spentB, by rw [loadLoL stdout 32 (by decide)]; exact clearB, ?_, ?_,
      sbkB.trans sbkL, by rw [eqL]; exact metaB.1, spL.trans metaB.2.1, fsL.trans metaB.2.2⟩
    · refine (kL.load (a := Vfprintf.errSlot vf) (n := 32) (by omega) ?_).trans errB
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact pB.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    · intro x hge hlt
      have h1 : memByte (Vfprintf.linked .buffered vf mB) x = memByte mB x := by
        apply kL.bytes x hlt; intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact pB.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      exact h1.trans (abB x hge hlt)
  cases first with
  | false =>
    have hNe0 : field mChk stdout 32 64 ≠ 0 := by
      intro hz; rw [hz] at hFirst; simp at hFirst
    have hRoomF : Vfprintf.BufferRoom false vf mChk := by
      change Vfprintf.BufferedRoom vf mChk
      refine ⟨hStream ▸ pChk.stdoutAccess repChk, hStream ▸ repChk.lock,
        by rw [errEq]; exact pChk.window.writeAt (k := 3980) (n := 4) (by decide) (by decide),
        by rw [hStream, repChk.size]; decide,
        by rw [hStream, fsField32]; exact hNe0,
        by rw [sfEq]; exact pFS.window.readAt (k := 3976) (n := 8) (by decide) (by decide),
        fsSf,
        by rw [csEq]; exact pFS.window.writeAt (k := 4000) (n := 8) (by decide) (by decide)⟩
    exact ⟨hRoomF, finishLink pFS stdioFS inputFS (spentFS.trans (hClrEq ▸ spentClr)) fsClear fsErrVal fsAbove3976 fsSbk fsMeta⟩
  | true =>
    have hEq0 : field mChk stdout 32 64 = 0 := of_decide_eq_true hFirst.symm
    have kML : KeptBytes (Vfprintf.flagsSaved vf mChk) (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk))
        [(Vfprintf.coreSlot vf, 8)] := KeptBytes.store ..
    obtain ⟨pML, stdioML, inputML, spentML, _, loadLoML, _⟩ :=
      afterStackLocalWrites pFS stdioFS inputFS kML (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨sbkML, spML, fsML⟩ := sbk_of_stackWrites pFS kML (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    have mlZero : field (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout 32 64 = 0 :=
      (loadLoML (stdout + 32) 64 (by decide)).trans (fsField32.trans hEq0)
    have mlClear : memLoad (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout 32 &&& 32#32 = 0 := by
      rw [loadLoML stdout 32 (by decide)]; exact fsClear
    have mlErr : memLoad (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk := by
      refine (kML.load (a := Vfprintf.errSlot vf) (n := 32) (by omega) ?_).trans fsErrVal
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact pFS.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have mlAb : ∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) x = memByte mChk x := by
      intro x hge hlt
      have h1 : memByte (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) x = memByte (Vfprintf.flagsSaved vf mChk) x := by
        apply kML.bytes x hlt; intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact pFS.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      exact h1.trans (fsAbove3976 x hge hlt)
    have hEnEq : Vfprintf.enabled .buffered vf mChk = Towrite.win (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout := by
      unfold Vfprintf.enabled Vfprintf.modeResult; rw [hStream]
    obtain ⟨pEn, stdioEn, inputEn, spentEn, _⟩ := afterTowriteWin pML stdioML inputML mlZero
    have kTw : KeptBytes (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) (Vfprintf.enabled .buffered vf mChk)
        [(stdout + 136, 4), (stdout + 8, 16), (stdout + 56, 8), (stdout + 32, 16)] := by
      rw [hEnEq]; exact Towrite.frame _ stdout
    have hO136 : (stdout + 136).toNat + 4 ≤ 0x419000 := by decide
    have hO8 : (stdout + 8).toNat + 16 ≤ 0x419000 := by decide
    have hO56 : (stdout + 56).toNat + 8 ≤ 0x419000 := by decide
    have hO32 : (stdout + 32).toNat + 16 ≤ 0x419000 := by decide
    have enAb : ∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte (Vfprintf.enabled .buffered vf mChk) x = memByte mChk x := by
      intro x hge hlt
      have h1 : memByte (Vfprintf.enabled .buffered vf mChk) x = memByte (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) x := by
        apply kTw.bytes x hlt; intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;>
          exact pML.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
      exact h1.trans (mlAb x hge hlt)
    have enErr : memLoad (Vfprintf.enabled .buffered vf mChk) (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk := by
      refine (kTw.load (a := Vfprintf.errSlot vf) (n := 32) (by omega) ?_).trans mlErr
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        exact pML.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
    have enClear : memLoad (Vfprintf.enabled .buffered vf mChk) stdout 32 &&& 32#32 = 0 := by
      have eq0 : memLoad (Vfprintf.enabled .buffered vf mChk) stdout 32 = memLoad (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout 32 := by
        apply kTw.load (a := stdout) (n := 32) (by decide)
        intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;>
          exact pML.window.injective.apart (by decide) (by decide) (.inl (by decide))
      rw [eq0]; exact mlClear
    have enSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk (Vfprintf.enabled .buffered vf mChk) := by
      have sTw : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8)
          (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) (Vfprintf.enabled .buffered vf mChk) := by
        apply StdoutBytesKept.of_bytes pML kTw.bytes _ (by omega)
        intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact .inr (.inl (by unfold Within; decide))
      exact (fsSbk.trans sbkML).trans sTw
    have enMeta : (Vfprintf.enabled .buffered vf mChk).current = mChk.current ∧
        (Vfprintf.enabled .buffered vf mChk).currentSpace? = mChk.currentSpace? ∧
        (Vfprintf.enabled .buffered vf mChk).fileSystem = mChk.fileSystem := by
      obtain ⟨_, eML⟩ := kML.eq; obtain ⟨_, eTw⟩ := kTw.eq
      exact ⟨by rw [eTw, eML]; exact fsMeta.1, by rw [eTw, eML]; exact fsMeta.2.1, by rw [eTw, eML]; exact fsMeta.2.2⟩
    have mlDenied : Towrite.denied (memLoad (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout 32) = false :=
      towrite_denied_false _ (by simpa [field, FileKind.baseFlags] using stdioML.staticOut.flags)
    have hRoomT : Vfprintf.BufferRoom true vf mChk := by
      change Vfprintf.FreshRoom .buffered vf mChk
      refine ⟨hStream ▸ pChk.stdoutAccess repChk, hStream ▸ repChk.lock,
        (by rw [errEq]; exact pChk.window.writeAt (k := 3980) (n := 4) (by decide) (by decide)),
        ⟨(fun hz => by rw [hStream, repChk.size] at hz; cases hz), (fun h => by cases h)⟩,
        (fun _ => by rw [hStream, fsField32]; exact hEq0),
        ⟨hStream ▸ pFS.stdoutAccess stdioFS.staticOut,
         (by rw [csEq]; exact pFS.window.readAt (k := 4000) (n := 8) (by decide) (by decide)),
         (by rw [csEq]; exact pFS.window.writeAt (k := 4000) (n := 8) (by decide) (by decide)),
         (fun h => by cases h),
         (by rw [hStream]; exact pFS.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))),
         hStream ▸ mlDenied⟩,
        (by rw [sfEq]; exact (hEnEq ▸ pEn).window.readAt (k := 3976) (n := 8) (by decide) (by decide)),
        (load_from_above_nat enAb (by change _ + 8 ≤ _; omega) (by omega)).trans hSf,
        (by rw [csEq]; exact (hEnEq ▸ pEn).window.writeAt (k := 4000) (n := 8) (by decide) (by decide))⟩
    have pEn' : ChatPersistent l entry (Vfprintf.enabled .buffered vf mChk) := hEnEq ▸ pEn
    have stdioEn' : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Vfprintf.enabled .buffered vf mChk } :=
      hEnEq ▸ stdioEn
    have inputEn' : PipeInputWindow l { l.initial with external := Vfprintf.enabled .buffered vf mChk } remaining :=
      hEnEq ▸ inputEn
    have spentEn' : Loop.pipeSpent l (Vfprintf.enabled .buffered vf mChk) = Loop.pipeSpent l mChk := by
      rw [hEnEq]; exact spentEn.trans (spentML.trans (spentFS.trans (hClrEq ▸ spentClr)))
    exact ⟨hRoomT, finishLink pEn' stdioEn' inputEn' spentEn' enClear enErr enAb enSbk enMeta⟩

private noncomputable def renderCtx (l : Launch) (entry : KernelState) (H : HeapState)
    (sp : AddressSpace) (vf : Call) (remaining : List UInt8) (kind : GuidePrintfKind) (actual : Call) :
    EmitContext (formatterSink l) Fwritex.stdoutWriterSpec :=
  match kind with
  | .assistant =>
      ⟨actual, [], [.literal assistantGuide],
       CorePost l entry H actual.rsp actual.rsp 0 remaining (Loop.pipeSpent l actual.mem + 11) actual.mem,
       stdoutWriterChoice l sp 32⟩
  | .piece ptr bs =>
      ⟨actual, [.str ptr bs], [.arg (.str ptr bs)],
       CorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem,
       stdoutWriterChoice l sp 32⟩

private theorem renderCtx_caller {l entry H sp vf remaining kind actual} :
    (renderCtx l entry H sp vf remaining kind actual).caller = actual := by
  cases kind <;> rfl

private theorem renderCtx_quiet {l entry H sp vf remaining kind actual k}
    (h : (renderCtx l entry H sp vf remaining kind actual).result k) :
    ReachableTimersQuiet { l.initial with external := k } l.tid := by
  cases kind with
  | assistant => exact reachableTimersQuiet_of_chatPersistent h.1 h.2.2.2.2.2.2.1
  | piece ptr bs => exact reachableTimersQuiet_of_chatPersistent h.1 h.2.2.2.2.2.2.1

private theorem renderCtx_post {l entry H sp vf remaining kind actual mid rs}
    (hPost : (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec kind.template).post
      (renderCtx l entry H sp vf remaining kind actual) mid rs) :
    actual.Returns mid ∧
    ChatPersistent l entry mid.store ∧
    PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mid.store } ∧
    PipeInputWindow l { l.initial with external := mid.store } remaining ∧
    Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l actual.mem + kind.emitted.length ∧
    (∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte mid.store x = memByte actual.mem x) ∧
    StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) actual.mem mid.store ∧
    mid.store.currentSpace? = actual.mem.currentSpace? ∧
    mid.store.fileSystem = actual.mem.fileSystem ∧
    ReachableTimersQuiet { l.initial with external := mid.store } l.tid ∧
    Public.history.holds rs := by
  obtain ⟨k, elapsed, end_, resK, quietM, _, trace⟩ := hPost
  have hFromCore : ∀ (ex : Ptr) (exN : Nat),
      CorePost l entry H actual.rsp ex exN remaining (Loop.pipeSpent l actual.mem + kind.emitted.length) actual.mem k →
      (ex = Vfprintf.copy vf ∧ exN = 4 ∨ exN = 0) →
      ChatPersistent l entry mid.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mid.store } ∧
      PipeInputWindow l { l.initial with external := mid.store } remaining ∧
      Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l actual.mem + kind.emitted.length ∧
      (∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte mid.store x = memByte actual.mem x) ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) actual.mem mid.store ∧
      mid.store.currentSpace? = actual.mem.currentSpace? ∧
      mid.store.fileSystem = actual.mem.fileSystem := by
    intro ex exN hCore hEx
    obtain ⟨pK, stdioK, inputK, spentK, abK, sbkK, _, spK, fsK⟩ := hCore
    refine ⟨pK.afterTimers elapsed, Loop.stdioAfterTimers stdioK elapsed,
      Guide.windowAfterTimers elapsed inputK,
      by rw [Guide.spentAfterTimers l elapsed]; exact spentK,
      fun x hge hlt hd => (memByte_afterTimersG elapsed x).trans (by
        rcases hEx with ⟨rfl, rfl⟩ | rfl
        · exact abK x hge hlt hd
        · exact abK x hge hlt (by unfold NumDisjoint; dsimp only; omega)),
      sbkK.trans (fun x _ _ _ _ _ => memByte_afterTimersG elapsed x),
      elapsed.memory.1.trans spK, (fs_afterTimersG elapsed).trans fsK⟩
  have hCore : ChatPersistent l entry mid.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mid.store } ∧
      PipeInputWindow l { l.initial with external := mid.store } remaining ∧
      Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l actual.mem + kind.emitted.length ∧
      (∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte mid.store x = memByte actual.mem x) ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) actual.mem mid.store ∧
      mid.store.currentSpace? = actual.mem.currentSpace? ∧
      mid.store.fileSystem = actual.mem.fileSystem := by
    cases kind with
    | assistant =>
      dsimp only [renderCtx] at resK
      have hLen11 : GuidePrintfKind.assistant.emitted.length = 11 := by decide +kernel
      exact hFromCore actual.rsp 0 (by simpa [hLen11] using resK) (.inr rfl)
    | piece ptr bs =>
      dsimp only [renderCtx] at resK
      exact hFromCore (Vfprintf.copy vf) 4 resK (.inl ⟨rfl, rfl⟩)
  have hEnd1 : actual.Returns mid := by
    have h1 := end_.1
    rw [renderCtx_caller] at h1
    exact h1
  exact ⟨hEnd1, hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1,
    hCore.2.2.2.2.1, hCore.2.2.2.2.2.1, hCore.2.2.2.2.2.2.1, hCore.2.2.2.2.2.2.2,
    quietM, returnTrace_replyRule trace⟩

/-- Unified timer-aware `printf` execution for `.assistant` and `.piece` on `stdout`. -/
theorem stdoutPrintf {l entry H} (kind : GuidePrintfKind) {pCall : Call} {remaining}
    {K : Knows} (L : Lifting Img.image K) (st : List (Frame KernelData))
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {acc : List α} {b : Nat}
    (hValid : kind.Valid)
    (hEntry : Print.Entry pCall)
    (hFmtArg : word pCall.args 7 = kind.formatPtr)
    (hPieceArg : ∀ ptr bs, kind = .piece ptr bs → word pCall.args 6 = ptr)
    (hFs : word pCall.args 53 = 0x418078)
    (hDf : (pCall.args[22]'(by decide)).get 1 = 0)
    (hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (p : ChatPersistent l entry pCall.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := pCall.mem })
    (input : PipeInputWindow l { l.initial with external := pCall.mem } remaining)
    (task : CallsTaskEntry pCall.mem l.tid)
    (hBudget : Loop.pipeSpent l pCall.mem + kind.emitted.length ≤ Spec.Llama2c.outMax)
    (t0 : Thread KernelData)
    (hEnt0 : Thread.enterFn Img.image "printf" pCall.args pCall.mem st = some t0)
    (hCont : ∀ o rs, pCall.Returns o → o.values[22] = pCall.args[22] →
      Public.history.holds rs →
      ChatPersistent l entry o.store →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } →
      PipeInputWindow l { l.initial with external := o.store } remaining →
      CallsTaskEntry o.store l.tid →
      Loop.pipeSpent l o.store ≤ Loop.pipeSpent l pCall.mem + kind.emitted.length →
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem o.store →
      o.store.currentSpace? = pCall.mem.currentSpace? →
      o.store.fileSystem = pCall.mem.fileSystem →
      ∃ u, Thread.ret Img.image st o = .next u ∧
        CallsSegment L l.tid obs Q b (acc ++ callsObserved obs rs) u) :
    CallsSegment L l.tid obs Q (stdoutPrintfBudget l kind.template + b + 1) acc t0 := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have pNat : pCall.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hPRsp]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨sp, hSp, _⟩ := p.sys.space
  let first := decide (field pCall.mem stdout 32 64 = 0)
  let t := kind.template
  let emitH := Musl.Fmt.Print.emitContractWithTimers l.initial l.tid Musl.Fmt.Print.alignedRead
    (formatterSink l) t Fwritex.stdoutWriterContract 3100
  have hPrintf := Formatter.directedPrintfWithTimers l.initial l.tid first
    (Musl.Fmt.Print.dryWithin t) (emitCoreDirection l t) emitH.choose_spec
  obtain ⟨vf, arrived⟩ := Print.arrival hEntry false
  have hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
    rw [arrived.child.stack]; unfold Print.childSlot StackWords.slot; rw [hPRsp]; exact bv_sub_sub _ 3360 224
  have vfNat : vf.rsp.toNat = (mainBase entry + 968).toNat - 3584 := by
    rw [hVfRsp]; exact p.window.at_ (by decide : 3584 ≤ 32712)
  have hVfStream : Vfprintf.stream vf = stdout := arrived.child.file
  have hVfFmt : word vf.args 6 = kind.formatPtr := arrived.child.fmt.trans hFmtArg
  have hVfFs : word vf.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst arrived.child.saved.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have hVfFr : KeptBytes pCall.mem vf.mem (Print.writes pCall false) :=
    arrived.child.memory ▸ Print.frame pCall false
  have pWrB := printWrites_bounds p hPRsp
  obtain ⟨pVf, stdioVf, inputVf, spentVf, _, loadLoVf, _⟩ :=
    afterStackLocalWrites p stdio input hVfFr (fun w hw => ⟨(pWrB w hw).1, by have := (pWrB w hw).2; omega⟩)
  obtain ⟨sbkVf, spVf, fsVf⟩ := sbk_of_stackWrites p hVfFr (fun w hw => ⟨(pWrB w hw).1, by rw [sp8Eq, ← hPRsp]; exact (pWrB w hw).2⟩)
  have curVf : vf.mem.current = some l.tid := by obtain ⟨_, eq⟩ := hVfFr.eq; rw [eq]; exact task.current
  have hVfSp : vf.mem.currentSpace? = some sp := spVf.trans hSp
  obtain ⟨hGpVf, hBaseVf, hSlotVf⟩ := printLinked_vaVals p hEntry arrived.child hPRsp
  have hVfRetLow : vf.ret.toNat < Memory.userLimit := by rw [arrived.child.guard hEntry]; decide
  have hDryRoom : Vfprintf.DryRoom vf := by
    have hAlign : vf.rsp.toNat % 16 = 8 := by have := p.abi; omega
    exact printfDryRoom arrived.child (hVfRsp ▸ subWindowG pVf.window (k := 3584) (b := 1984) (a := 3264 + 320) (by decide) (by decide)) hAlign
  let fmtCtx : Vfprintf.FormatContext (Musl.Fmt.Print.drySpec t)
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t) :=
    ⟨vf, id, renderCtx l entry H sp vf remaining kind, 1244, 1856⟩
  let pCtx : Print.Context (Vfprintf.bufferedSpecWithTimers l.initial l.tid (fun _ => 1244)
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t) first) :=
    ⟨pCall, vf, fmtCtx⟩
  have sfNat : (Vfprintf.savedFormat vf).toNat = (mainBase entry + 968).toNat - 3976 := by
    rw [vf_sf_eq hVfRsp]; exact p.window.at_ (by decide : 3976 ≤ 32712)
  have cpNat : (Vfprintf.copy vf).toNat = (mainBase entry + 968).toNat - 3952 := by
    rw [vf_cp_eq hVfRsp]; exact p.window.at_ (by decide : 3952 ≤ 32712)
  have cp16Nat : (Vfprintf.copy vf + 16).toNat = (mainBase entry + 968).toNat - 3936 := by
    rw [vf_cp16_eq hVfRsp]; exact p.window.at_ (by decide : 3936 ≤ 32712)
  have errEq := vf_err_eq hVfRsp
  have errNat : (Vfprintf.errSlot vf).toNat = (mainBase entry + 968).toNat - 3980 := by
    rw [errEq]; exact p.window.at_ (by decide : 3980 ≤ 32712)
  have sa8Nat : (Print.saveArea pCall + 8).toNat = (mainBase entry + 968).toNat - 3536 := by
    rw [sa8_eq hPRsp]; exact p.window.at_ (by decide : 3536 ≤ 32712)
  have dryPostFacts : ∀ (d : Call) (childD : Vfprintf.CoreChild vf d 0) (dMem : d.mem = Vfprintf.dryMem vf)
      (checked : CFG.Output Value KernelData Reg.count) (hDry : DryResult d (coreBase d) checked),
      ChatPersistent l entry checked.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := checked.store } ∧
      PipeInputWindow l { l.initial with external := checked.store } remaining ∧
      Loop.pipeSpent l checked.store = Loop.pipeSpent l pCall.mem ∧
      field checked.store stdout 32 64 = field pCall.mem stdout 32 64 ∧
      Vfprintf.Footer vf checked.store ∧
      memLoad checked.store (Vfprintf.savedFormat vf) 64 = word vf.args 6 ∧
      memLoad checked.store (Vfprintf.copy vf) 32 = 8 ∧
      memLoad checked.store (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall ∧
      memLoad checked.store (Print.saveArea pCall + 8) 64 = word pCall.args 6 ∧
      memLoad checked.store pCall.rsp 64 = pCall.ret ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem checked.store ∧
      checked.store.current = vf.mem.current ∧
      checked.store.tasks = vf.mem.tasks ∧
      checked.store.currentSpace? = some sp ∧
      checked.store.fileSystem = pCall.mem.fileSystem := by
    intro d childD dMem checked hDry
    have hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 :=
      childD.sp.trans (vf_cs_eq hVfRsp)
    have hDFr : KeptBytes vf.mem d.mem (Vfprintf.dryWrites vf) := dMem ▸ Vfprintf.dryFrame vf
    have hDWrB := (vfDryWrites_bounds pVf hVfRsp).1
    obtain ⟨pD, stdioD, inputD, spentD, _, loadLoD, _⟩ :=
      afterStackLocalWrites pVf stdioVf inputVf hDFr (fun w hw => ⟨(hDWrB w hw).1, by have := (hDWrB w hw).2; omega⟩)
    obtain ⟨sbkD, spD, fsD⟩ := sbk_of_stackWrites pVf hDFr (fun w hw => ⟨(hDWrB w hw).1, by have := (hDWrB w hw).2; omega⟩)
    have hCbEq : coreBase d = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
      unfold coreBase; rw [hDRsp]; exact bv_sub_sub _ 4000 328
    have hCbNat : (coreBase d).toNat = (mainBase entry + 968).toNat - 4328 := by
      rw [hCbEq]; exact pD.window.at_ (by decide : 4328 ≤ 32712)
    have hChkFr := hDry.2.2.2
    obtain ⟨pChk, stdioChk, inputChk, spentChk, _, loadLoChk, _⟩ :=
      afterStackLocalWrites pD stdioD inputD hChkFr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨sbkChk, spChk, fsChk⟩ := sbk_of_stackWrites pD hChkFr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨footD, sfD, gpD, baseD, slotD⟩ :=
      vfDryMem_facts pVf hDryRoom hVfRsp hPRsp hVfRetLow arrived.child.varargs hGpVf hBaseVf hSlotVf
    rw [← dMem] at footD sfD gpD baseD slotD
    have hChkAbove4000 : ∀ x : Ptr, (mainBase entry + 968).toNat - 4000 ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte checked.store x = memByte d.mem x := by
      intro x hge hlt; apply hChkFr.bytes x hlt
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact pD.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have footChk : Vfprintf.Footer vf checked.store := by
      apply footD.kept hChkFr
      intro i hi w hw; obtain rfl := List.mem_singleton.mp hw
      have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
        unfold StackWords.slot; rw [hVfRsp, bv_sub_sub]; exact pD.window.at_ (by omega)
      exact pD.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have sbkAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem checked.store :=
      (sbkVf.trans sbkD).trans sbkChk
    have hRetChk : memLoad checked.store pCall.rsp 64 = pCall.ret := by
      have hAb := sbkAll.above p (by omega)
      exact load_from_above (fun x hge hlt => hAb x (by omega) hlt) (by omega) (by omega)
    obtain ⟨_, eD⟩ := hDFr.eq; obtain ⟨_, eC⟩ := hChkFr.eq
    refine ⟨pChk, stdioChk, inputChk, spentChk.trans (spentD.trans spentVf),
      (loadLoChk (stdout + 32) 64 (by decide)).trans ((loadLoD (stdout + 32) 64 (by decide)).trans (loadLoVf (stdout + 32) 64 (by decide))),
      footChk,
      (load_from_above_nat hChkAbove4000 (by change _ + 8 ≤ _; omega) (by omega)).trans sfD,
      (load_from_above_nat hChkAbove4000 (by change _ + 4 ≤ _; omega) (by omega)).trans gpD,
      (load_from_above_nat hChkAbove4000 (by change _ + 8 ≤ _; omega) (by omega)).trans baseD,
      (load_from_above_nat hChkAbove4000 (by change _ + 8 ≤ _; omega) (by omega)).trans slotD,
      hRetChk, sbkAll, by rw [eC, eD], by rw [eC, eD], spChk.trans (spD.trans hVfSp), fsChk.trans (fsD.trans fsVf)⟩
  have hRoom : Vfprintf.TimedFormatRoom l.initial l.tid (fun _ => 1244) fmtCtx first := by
    refine ⟨⟨hDryRoom, ?_, fun _ _ _ _ _ h => h.1⟩, fun _ _ _ _ => Nat.le_refl _, ?_, ?_⟩
    · intro d childD dMem _
      have hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 :=
        childD.sp.trans (vf_cs_eq hVfRsp)
      have hDFr : KeptBytes vf.mem d.mem (Vfprintf.dryWrites vf) := dMem ▸ Vfprintf.dryFrame vf
      have hDWrB := (vfDryWrites_bounds pVf hVfRsp).1
      obtain ⟨pD, _, _, _, _, _, _⟩ :=
        afterStackLocalWrites pVf stdioVf inputVf hDFr (fun w hw => ⟨(hDWrB w hw).1, by have := (hDWrB w hw).2; omega⟩)
      have dRet : d.Returnable := by
        refine ⟨by rw [hDRsp]; exact pD.window.readAt (k := 4000) (n := 8) (by decide) (by decide), ?_⟩
        change d.ret.toNat < Memory.userLimit
        rw [Vfprintf.dryGuard hDryRoom childD dMem]; decide
      exact ⟨⟨rfl, rfl⟩, dRet, childD.file, printfDryMemory kind pD (childD.format.trans hVfFmt) hDRsp⟩
    · intro d childD dMem _ checked hDry
      obtain ⟨pChk, stdioChk, inputChk, _, f32Eq, _, sfChk, _, _, _, _, _, curChk, tasksChk, _, _⟩ :=
        dryPostFacts d childD dMem checked hDry
      have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by
        dsimp only [first]; rw [f32Eq]
      obtain ⟨bRoom, _⟩ := afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
      exact ⟨by rw [hDry.2.1]; decide, bRoom, curChk, tasksChk⟩
    · intro d childD dMem _ checked hDry actual childA _ aMem arrA
      obtain ⟨pChk, stdioChk, inputChk, spentChk, f32Eq, footChk, sfChk, gpChk, baseChk, slotChk, _,
        sbkChk, curChk, _, spChk, fsChk⟩ := dryPostFacts d childD dMem checked hDry
      have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by
        dsimp only [first]; rw [f32Eq]
      obtain ⟨bRoom, pAct, stdioAct, inputAct, spentAct, clearAct, errAct, abAct, sbkAct, curAct, spAct, fsAct⟩ :=
        afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
      rw [← aMem] at pAct stdioAct inputAct spentAct clearAct errAct abAct sbkAct curAct spAct fsAct
      have hARsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 :=
        childA.sp.trans (vf_cs_eq hVfRsp)
      have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
        rw [hARsp]; exact pAct.window.at_ (by decide : 4000 ≤ 32712)
      have aRet : actual.Returnable := by
        refine ⟨by rw [hARsp]; exact pAct.window.readAt (k := 4000) (n := 8) (by decide) (by decide), ?_⟩
        change actual.ret.toNat < Memory.userLimit
        rw [Vfprintf.outputGuard .buffered childA aMem bRoom.link]; decide
      have aFs : word actual.args 53 = 0x418078 := by
        have hEq := congrArg Prod.fst childA.ctrl
        simpa [word, savedControls] using hEq.trans hVfFs
      have aDf : (actual.args[22]'(by decide)).get 1 = 0 := by
        obtain ⟨sA, tA, uA, nA, entVf, entCore, stepsA⟩ := arrA
        have dfEq := Output.Direction.toChild entVf entCore stepsA
        obtain ⟨tP, uP, entP, entVf', stepsP⟩ := arrived.path
        have dfP := Output.Direction.toChild entP entVf' stepsP
        have h1 : actual.args[22] = pCall.args[22] := dfEq.trans dfP
        rw [h1]; exact hDf
      have curA : actual.mem.current = some l.tid := curAct.trans (curChk.trans curVf)
      have spA : actual.mem.currentSpace? = some sp := spAct.trans spChk
      have hSzAndEntry :
          (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec kind.template).size
            (renderCtx l entry H sp vf remaining kind actual) ≤ 1856 ∧
          EmitEntry kind.template (renderCtx l entry H sp vf remaining kind actual) := by
        cases kind with
        | assistant =>
          refine ⟨by dsimp only [renderCtx, Musl.Fmt.Print.emitSpecWithTimers, Musl.Fmt.Print.emitSpec, stdoutWriterChoice]; decide +kernel, ?_⟩
          exact assistantEmitEntry pAct stdioAct inputAct curA spA (childA.file.trans hVfStream)
            (childA.format.trans hVfFmt) aFs aDf aRet clearAct hARsp (by decide) (by decide)
            (by have h11 : GuidePrintfKind.assistant.emitted.length = 11 := by decide +kernel
                rw [spentAct, spentChk, ← h11]; exact hBudget)
        | piece ptr bs =>
          obtain ⟨hLo, hHiP, hCstr, hNoLF, hLen⟩ := hValid
          have hArgPtr : word pCall.args 6 = ptr := hPieceArg ptr bs rfl
          refine ⟨?_, ?_⟩
          · dsimp only [renderCtx, Musl.Fmt.Print.emitSpecWithTimers, Musl.Fmt.Print.emitSpec, stdoutWriterChoice,
              Musl.Fmt.Print.itemCost, Musl.Fmt.Print.Operand.scanCost, Musl.Fmt.Print.Item.chunks,
              Musl.Fmt.Print.Operand.output, stringOutput, Musl.Fmt.Print.OutputPlan.chunks]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            change 32 + (24 + (1400 + 9 * bs.length + 108)) + 3 ≤ 1856
            omega
          · exact pieceEmitEntry pAct stdioAct inputAct curA spA (childA.file.trans hVfStream)
              (childA.format.trans hVfFmt) childA.copied aFs aDf aRet clearAct hVfRsp hPRsp hARsp
              ((load_from_above_nat abAct (by change _ + 4 ≤ _; omega) (by omega)).trans gpChk)
              ((load_from_above_nat abAct (by change _ + 8 ≤ _; omega) (by omega)).trans baseChk)
              ((load_from_above_nat abAct (by change _ + 8 ≤ _; omega) (by omega)).trans (slotChk.trans hArgPtr))
              hLo hHiP hCstr hNoLF hLen (by decide) (by rw [spentAct, spentChk]; exact hBudget)
      refine ⟨hSzAndEntry.1, ⟨⟨by rw [renderCtx_caller], by rw [renderCtx_caller]⟩, hSzAndEntry.2,
        fun _ hRes => renderCtx_quiet hRes⟩, ?_⟩
      intro mid rs hPostM
      obtain ⟨abiM, pM, stdioM, _, _, abM, _, _, _, hQuietM, _⟩ := renderCtx_post hPostM
      have hErrMid : memLoad mid.store (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf checked.store := by
        have eq1 : memLoad mid.store (Vfprintf.errSlot vf) 32 = memLoad actual.mem (Vfprintf.errSlot vf) 32 := by
          apply memLoad_congr; intro i hi
          have addr := toNat_add_ofNat (by omega : (Vfprintf.errSlot vf).toNat + 4 ≤ Memory.userLimit) (by omega : i < 4)
          exact abM (Vfprintf.errSlot vf + BitVec.ofNat 64 i) (by omega) (by omega) (.inl (by dsimp only; omega))
        exact eq1.trans errAct
      have hRestFr : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by
        unfold Vfprintf.restored; rw [hVfStream]; exact KeptBytes.store ..
      have hFootRest : Vfprintf.Footer vf (Vfprintf.restored vf mid.store) := by
        have hOut4 : stdout.toNat + 4 ≤ 0x419000 := by decide
        refine ⟨fun i hi => hRestFr.readable (by
          have sEq : StackWords.slot vf i = (mainBase entry + 968) - BitVec.ofNat 64 (3584 + 8 * i.val) := by
            unfold StackWords.slot; rw [hVfRsp]; exact bv_sub_sub _ 3584 (8 * i.val)
          rw [sEq]; exact pM.window.readAt (k := 3584 + 8 * i.val) (n := 8) (by omega) (by omega)),
          fun i hi => ?_, hVfRetLow⟩
        have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
          unfold StackWords.slot; rw [hVfRsp, bv_sub_sub]; exact pM.window.at_ (by omega)
        have eqR : memLoad (Vfprintf.restored vf mid.store) (StackWords.slot vf i) 64 =
            memLoad mid.store (StackWords.slot vf i) 64 := by
          apply hRestFr.load (a := StackWords.slot vf i) (n := 64) (by omega)
          intro w hw; obtain rfl := List.mem_singleton.mp hw
          exact pM.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
        have eqM : memLoad mid.store (StackWords.slot vf i) 64 = memLoad actual.mem (StackWords.slot vf i) 64 := by
          apply memLoad_congr; intro j hj
          have addr := toNat_add_ofNat (by omega : (StackWords.slot vf i).toNat + 8 ≤ Memory.userLimit) (by omega : j < 8)
          exact abM (StackWords.slot vf i + BitVec.ofNat 64 j) (by omega) (by omega) (.inr (by dsimp only; omega))
        have eqA : memLoad actual.mem (StackWords.slot vf i) 64 = memLoad checked.store (StackWords.slot vf i) 64 :=
          load_from_above_nat abAct (by change _ + 8 ≤ _; omega) (by omega)
        exact eqR.trans (eqM.trans (eqA.trans (footChk.value i hi)))
      exact ⟨abiM, ⟨hVfStream ▸ pM.stdoutAccess stdioM.staticOut,
        by rw [errEq]; exact pM.window.readAt (k := 3980) (n := 4) (by decide) (by decide),
        hFootRest⟩, hErrMid, hQuietM⟩
  have hPrePrint : (Musl.Stdio.withDirection (Print.wrapWithTimers false
      (Vfprintf.bufferedSpecWithTimers l.initial l.tid (fun _ => 1244)
        (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpec t) first))
      Print.Context.caller).pre pCtx pCall.args pCall.mem := by
    refine ⟨⟨rfl, rfl⟩, hEntry, arrived, ⟨⟨rfl, rfl⟩, hRoom⟩, ?_⟩
    intro midVf rs ⟨abiVf, d, checked, actual, mid, childD, dMem, hDry, childA, aMem, hPostM, _, _, elapsedVf, hErrMid, _, _, _⟩
    obtain ⟨pChk, stdioChk, inputChk, _, f32Eq, _, sfChk, _, _, _, _, sbkChk, _, _, _, _⟩ :=
      dryPostFacts d childD dMem checked hDry
    have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by
      dsimp only [first]; rw [f32Eq]
    obtain ⟨_, _, _, _, _, _, _, _, sbkAct, _, _, _⟩ :=
      afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
    rw [← aMem] at sbkAct
    obtain ⟨_, pMid, stdioMid, inputMid, _, _, sbkMid, _, _, _, _⟩ := renderCtx_post hPostM
    have kRest : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by
      unfold Vfprintf.restored; rw [hVfStream]; exact KeptBytes.store ..
    have sbkRest : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mid.store (Vfprintf.restored vf mid.store) :=
      StdoutBytesKept.of_bytes pMid kRest.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
    have sbkVfOut : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem midVf.store :=
      ((sbkChk.trans sbkAct).trans (sbkMid.trans sbkRest)).trans (fun x _ _ _ _ _ => memByte_afterTimersG elapsedVf x)
    have hRestMask : ((memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) &&& ~~~(48 : BitVec 32)) =
        (memLoad mid.store stdout 32 &&& ~~~(48 : BitVec 32)) := by
      rw [hErrMid]; unfold Vfprintf.oldError; rw [hVfStream]; exact mask_or32_48 _ _
    have pR := (afterStdoutFlags pMid stdioMid inputMid _ hRestMask).1
    have hRestEq : Vfprintf.restored vf mid.store =
        memStore mid.store stdout (memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) := by
      unfold Vfprintf.restored; rw [hVfStream]
    have pVfOut : ChatPersistent l entry midVf.store := (hRestEq.symm ▸ pR).afterTimers elapsedVf
    have hAb := sbkVfOut.above p (by omega)
    refine ⟨abiVf, by rw [hPRsp]; exact pVfOut.window.readAt (k := 3360) (n := 8) (by decide) (by decide), ?_⟩
    dsimp only [pCtx]
    exact load_from_above (fun x hge hlt => hAb x (by omega) hlt) (by omega) (by omega)
  obtain ⟨t1, hEnt1, hRun⟩ := hPrintf pCtx pCall.args pCall.mem (by dsimp only [pCtx, fmtCtx, Musl.Stdio.withDirection, Print.wrapWithTimers, Print.wrap, Vfprintf.bufferedSpecWithTimers]; decide) hPrePrint st
  obtain rfl := Option.some.inj (hEnt0.symm.trans hEnt1)
  have hSeg := hRun K L l.tid task.current task.alone α obs acc
  have hBound : 3100 + emitH.choose + (if first then 107 else 71) + 21 ≤ stdoutPrintfBudget l t := by
    unfold stdoutPrintfBudget; cases first <;> simp <;> omega
  have hTaskT0 : CallsTaskEntry t0.cursor.store l.tid :=
    enterFn_store (Thread.Outcome.ofOption_eq_next.mpr hEnt0) ▸ task
  refine (Calls.resumeOrStop (b := b) (hSeg.mono hBound) hTaskT0 ?_ ?_ ?_).mono (by dsimp only [t]; exact Nat.le_refl _)
  · intro o rs ⟨⟨abiP, midVf, _, hPostVf, _, elapsedP⟩, dfP⟩ hTaskO
    obtain ⟨_, d, checked, actual, mid, childD, dMem, hDry, childA, aMem, hPostM, _, _, elapsedVf, hErrMid, _, _, _⟩ := hPostVf
    obtain ⟨pChk, stdioChk, inputChk, spentChk, f32Eq, _, sfChk, _, _, _, _, sbkChk, _, _, spChk, fsChk⟩ :=
      dryPostFacts d childD dMem checked hDry
    have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by
      dsimp only [first]; rw [f32Eq]
    obtain ⟨_, _, _, _, spentAct, _, _, _, sbkAct, _, spAct, fsAct⟩ :=
      afterRenderMem first pChk stdioChk inputChk hFirstChk hVfStream hVfRsp sfChk
    rw [← aMem] at spentAct sbkAct spAct fsAct
    obtain ⟨_, pMid, stdioMid, inputMid, spentMid, _, sbkMid, spMid, fsMid, _, hHist⟩ := renderCtx_post hPostM
    have hRestMask : ((memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) &&& ~~~(48 : BitVec 32)) =
        (memLoad mid.store stdout 32 &&& ~~~(48 : BitVec 32)) := by
      rw [hErrMid]; unfold Vfprintf.oldError; rw [hVfStream]; exact mask_or32_48 _ _
    obtain ⟨pR, stdioR, inputR, spentR, _⟩ := afterStdoutFlags pMid stdioMid inputMid _ hRestMask
    have hRestEq : Vfprintf.restored vf mid.store =
        memStore mid.store stdout (memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) := by
      unfold Vfprintf.restored; rw [hVfStream]
    rw [← hRestEq] at pR stdioR inputR spentR
    have kRest : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by rw [hRestEq]; exact KeptBytes.store ..
    have sbkRest : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mid.store (Vfprintf.restored vf mid.store) :=
      StdoutBytesKept.of_bytes pMid kRest.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
    have hElapsedAll : TimersExpired (Vfprintf.restored vf mid.store) o.store := timersExpired_trans elapsedVf elapsedP
    have pO := pR.afterTimers hElapsedAll
    have stdioO := Loop.stdioAfterTimers stdioR hElapsedAll
    have inputO := Guide.windowAfterTimers hElapsedAll inputR
    have spentO : Loop.pipeSpent l o.store ≤ Loop.pipeSpent l pCall.mem + kind.emitted.length := by
      rw [Guide.spentAfterTimers l hElapsedAll, spentR]; rw [spentAct, spentChk] at spentMid; exact spentMid
    have sbkO : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem o.store :=
      ((sbkChk.trans sbkAct).trans (sbkMid.trans sbkRest)).trans (fun x _ _ _ _ _ => memByte_afterTimersG hElapsedAll x)
    have spO : o.store.currentSpace? = pCall.mem.currentSpace? := by
      obtain ⟨_, eqR⟩ := kRest.eq
      exact hElapsedAll.memory.1.trans ((by rw [eqR]; rfl : (Vfprintf.restored vf mid.store).currentSpace? = mid.store.currentSpace?).trans
        (spMid.trans (spAct.trans (spChk.trans hSp.symm))))
    have fsO : o.store.fileSystem = pCall.mem.fileSystem := by
      obtain ⟨_, eqR⟩ := kRest.eq
      exact (fs_afterTimersG hElapsedAll).trans ((by rw [eqR] : (Vfprintf.restored vf mid.store).fileSystem = mid.store.fileSystem).trans
        (fsMid.trans (fsAct.trans fsChk)))
    exact hCont o rs abiP dfP hHist pO stdioO inputO hTaskO spentO sbkO spO fsO
  · intro _ _ _ hExit
    obtain ⟨actual, _, hEx⟩ := hExit
    exact (emitSpecWithTimers_exit_false hEx).elim
  · intro _ _ _ hFault
    obtain ⟨actual, _, hFl⟩ := hFault
    exact (emitSpecWithTimers_fault_false hFl).elim

/-! ### Exported prompt-guide and assistant-guide drivers -/

private theorem pipeSpent_eq_of_highWrites {l m n W}
    (inj : AllInjective m) (frame : KeptBytes m n W)
    (hHigh : ∀ w ∈ W, 0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit) :
    Loop.pipeSpent l n = Loop.pipeSpent l m := by
  have loadLo (a : Ptr) (bits : Nat) (hLo : a.toNat + bits / 8 ≤ 0x419000) :
      memLoad n a bits = memLoad m a bits := by
    apply frame.load (Nat.le_trans hLo (by decide))
    intro w hw
    have hb := hHigh w hw
    exact inj.apart (Nat.le_trans hLo (by decide)) hb.2 (.inl (by dsimp only; omega))
  obtain ⟨_, hEq⟩ := frame.eq
  have pipesEq : n.pipes = m.pipes := by rw [hEq]
  have o40 : field n stdout 40 64 = field m stdout 40 64 := loadLo _ _ (by decide)
  have o56 : field n stdout 56 64 = field m stdout 56 64 := loadLo _ _ (by decide)
  have e40 : field n stderr 40 64 = field m stderr 40 64 := loadLo _ _ (by decide)
  have e56 : field n stderr 56 64 = field m stderr 56 64 := loadLo _ _ (by decide)
  have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := n } l.ports.sink =
      Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink := by
    simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
  change (Spec.Llama2c.pipeBytes { l.initial with external := n } l.ports.sink).length +
    Musl.Stdio.pending n stdout + Musl.Stdio.pending n stderr =
    (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
    Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
  unfold Musl.Stdio.pending; rw [pbEq, o40, o56, e40, e56]

private theorem taskEntry_of_kept {m n W tid} (frame : KeptBytes m n W) (t : CallsTaskEntry m tid) :
    CallsTaskEntry n tid := by
  obtain ⟨_, hEq⟩ := frame.eq
  refine ⟨by rw [hEq]; exact t.current, fun t' tk h' => t.alone t' tk (by rw [hEq] at h'; exact h')⟩

private theorem readable_of_currentSpace {m n : KernelData} {p : Ptr} {len : Nat}
    (hSp : n.currentSpace? = m.currentSpace?) (r : Readable m p len) : Readable n p len := by
  have view : Memory.space n = Memory.space m := by simp [Memory.space, hSp]
  exact ⟨r.1, Accessible.of_space' view r.2⟩

/-- Uniform `CallsSegment` budget from `Guide.start s` through `printf("%s", s.literal)`
    and `Guide.enterReadLoop` into `Fgets.block 17`. -/
noncomputable def guideToReadLoopBudget (l : Launch) : Nat :=
  stdoutPrintfBudget l .piece + 30

/-- Run chat's prompt guide (`"Enter system prompt..."` or `"User: "`) via `printf`,
    then enter `fgets` at block 17 with a live `PipeGateway`, preserving `ChatPersistent`,
    `PipeStdioInv`, `CallsTaskEntry`, Print.output spend, and `StdoutBytesKept`. -/
theorem guideToReadLoop {l entry H remaining} (s : Guide.Site) {v m}
    {K : Knows} (L : Lifting Img.image K) (st : List (Frame KernelData))
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {acc : List α} {b : Nat}
    (p : ChatPersistent l entry m)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m })
    (input : PipeInputWindow l { l.initial with external := m } remaining)
    (task : CallsTaskEntry m l.tid)
    (hSp : word v 4 = Alloc.sp (chatCaller entry))
    (hFs : word v 53 = 0x418078)
    (hDf : (v[22]'(by decide)).get 1 = 0)
    (hBudget : Loop.pipeSpent l m + s.bytes.length ≤ Spec.Llama2c.outMax)
    (hCont : ∀ (o : CFG.Output Value KernelData Reg.count) rs c u,
      Guide.PipeGateway l (FileHeap.owns H) remaining s { l.initial with external := o.store } o.values st c u →
      CalleeSavedKept v o.values →
      word o.values 4 = Alloc.sp (chatCaller entry) →
      o.values[22] = v[22] →
      u[22] = v[22] →
      Public.history.holds rs →
      ChatPersistent l entry (Fgets.pushed c) →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Fgets.pushed c } →
      CallsTaskEntry (Fgets.pushed c) l.tid →
      Loop.pipeSpent l (Fgets.pushed c) ≤ Loop.pipeSpent l m + s.bytes.length →
      StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m o.store →
      KeptBytes o.store (Fgets.pushed c) (Guide.readWrites s o.values ++ StackWords.ranges c (Fgets.spills c)) →
      o.store.currentSpace? = m.currentSpace? →
      o.store.fileSystem = m.fileSystem →
      (Fgets.pushed c).currentSpace? = m.currentSpace? →
      (Fgets.pushed c).fileSystem = m.fileSystem →
      ChatPersistent l entry o.store →
      (∀ w ∈ Guide.readWrites s o.values ++ StackWords.ranges c (Fgets.spills c), ChatLocalWrite entry w) →
      CallsSegment L l.tid obs Q b (acc ++ callsObserved obs rs)
        (Fgets.block 17 Img.Fn.fgets.b17 u (Fgets.pushed c) (Guide.readFrames s st))) :
    CallsSegment L l.tid obs Q (guideToReadLoopBudget l + b) acc (Guide.start s v m st) := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have spEq : word v 4 = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
    hSp.trans (chatCaller_sp_eq entry)
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have slotEq : word v 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [spEq]; exact bv_sub_sub _ 3352 8
  have slotNat : (word v 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [slotEq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have r232Eq : word v 4 - 232 = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
    rw [spEq]; exact bv_sub_sub _ 3352 232
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨pCall, ⟨j1, hj1, path1⟩, pArgs⟩ := Guide.toPrint s v m st
    (by rw [slotEq]; exact p.regionAt (off := 3360) (len := 8) (by decide) (by decide))
  have pEntry : Print.Entry pCall := Guide.printReady pArgs
    (by rw [r232Eq]; exact p.regionAt (off := 3584) (len := 232) (by decide) (by decide))
  have kPush : KeptBytes m pCall.mem [(word v 4 - 8, 8)] := by
    rw [pArgs.mem]; exact KeptBytes.store ..
  obtain ⟨p1, stdio1, input1, spent1, _, _, _⟩ := afterStackLocalWrites p stdio input kPush (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  have task1 : CallsTaskEntry pCall.mem l.tid := taskEntry_of_kept kPush task
  have sbkPush : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m pCall.mem := by
    apply StdoutBytesKept.of_bytes p kPush.bytes _ (by omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl (by dsimp only; omega)
  obtain ⟨_, eqPush⟩ := kPush.eq
  have spPush : pCall.mem.currentSpace? = m.currentSpace? := by rw [eqPush]; rfl
  have fsPush : pCall.mem.fileSystem = m.fileSystem := by rw [eqPush]
  have pFs : word pCall.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst pArgs.saved.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have pDf : (pCall.args[22]'(by decide)).get 1 = 0 := by rw [pArgs.df]; exact hDf
  have hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 :=
    pArgs.rsp.trans slotEq
  have hValid : (GuidePrintfKind.piece s.literal s.bytes).Valid :=
    ⟨by cases s <;> decide, by cases s <;> decide +kernel,
     fun _ ro => guideSiteCString ro s, by cases s <;> decide +kernel, by cases s <;> decide +kernel⟩
  have hRunPrintf : CallsSegment L l.tid obs Q (stdoutPrintfBudget l .piece + (25 + b) + 1) acc
      (Guide.printed s pCall st) := by
    refine stdoutPrintf (.piece s.literal s.bytes) L (Guide.frames s st) obs (b := 25 + b)
      hValid pEntry pArgs.format (fun ptr bs hEq => by cases hEq; exact pArgs.text)
      pFs pDf hPRsp p1 stdio1 input1 task1 (by dsimp only [GuidePrintfKind.emitted]; rw [spent1]; exact hBudget)
      (Guide.printed s pCall st) (Guide.entry s pCall st) ?_
    intro o rs abiP dfP hHist pO stdioO inputO taskO spentO sbkO spO fsO
    refine ⟨Guide.after s o.values o.store st, Guide.resume pArgs abiP st, ?_⟩
    have hSpO : word o.values 4 = Alloc.sp (chatCaller entry) := by
      have h1 : word o.values 4 = word v 4 - 8 + 8 := by rw [abiP.2.1, pArgs.rsp]
      have h2 : word v 4 - 8 + 8 = word v 4 := by generalize word v 4 = x; bv_omega
      exact h1.trans (h2.trans hSp)
    have hSavedO : CalleeSavedKept v o.values := pArgs.saved.trans abiP.2.2
    have hDfO : o.values[22] = v[22] := dfP.trans pArgs.df
    have hLayout := pO.readLoopLayout (site := s) stdioO hSpO
    have hSpOEq : word o.values 4 = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
      hSpO.trans (chatCaller_sp_eq entry)
    have hSlotOEq : word o.values 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
      rw [hSpOEq]; exact bv_sub_sub _ 3352 8
    have hUserOEq : word o.values 4 + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3336 := by
      rw [hSpOEq]; exact bv_sub_add _ 3352 16 (by decide)
    have hPhysical : ∀ c, Guide.ReadArgs s o.values o.store c →
        AllInjective c.mem ∧ StackWords.Room 10 c ∧
        (∀ i : Fgets.Slot, Apart c.mem (StackWords.slot c i) 8 stdin fileBytes) ∧
        (∀ i, (field c.mem stdin 8 64).toNat + i < (field c.mem stdin 16 64).toNat →
          ∀ w ∈ StackWords.ranges c (Fgets.spills c),
            Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) := by
      intro c args
      have view : Memory.space c.mem = Memory.space o.store :=
        args.mem ▸ (Guide.readFrame s o.values o.store).space
      have winC := pO.window.of_space view
      have hLowC := winC.low; have hHiC := winC.high
      have cRspEq : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 :=
        args.rsp.trans hSlotOEq
      have slotCEq (i : Fin 11) : StackWords.slot c i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
        unfold StackWords.slot; rw [cRspEq]; exact bv_sub_sub _ 3360 (8 * i.val)
      have slotCNat (i : Fin 11) : (StackWords.slot c i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
        rw [slotCEq i]; exact winC.at_ (by have := i.isLt; omega)
      have roomC : StackWords.Room 10 c := by
        refine ⟨fun i => by rw [slotCEq i]; exact winC.readAt (by have := i.isLt; omega) (by omega),
          fun i _ => by rw [slotCEq i]; exact winC.writeAt (by have := i.isLt; omega) (by omega), ?_⟩
        intro i j hij
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hi := i.isLt; have hj := j.isLt
        have sI := slotCNat i; have sJ := slotCNat j
        exact winC.injective.apart (by omega) (by omega) (by
          by_cases hlt : i.val < j.val
          · right; dsimp only; omega
          · left; dsimp only; omega)
      have hStLim : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      have apartSt : ∀ i : Fgets.Slot, Apart c.mem (StackWords.slot c i) 8 stdin Musl.Stdio.fileBytes := by
        intro i; have hi := i.isLt; have sI := slotCNat i
        exact winC.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
      have inC : FileRep c.mem stdin .stdin :=
        (args.mem ▸ Prompt.stackWindow stdioO (Guide.readFrame s o.values o.store)
          hLayout.separate hLayout.buffer).staticIn
      refine ⟨winC.injective, roomC, apartSt, ?_⟩
      intro i hi w hw
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hw
      have hq := q.1.isLt; have sQ := slotCNat q.1
      have hB := ChatPersistent.stdinLiveByteBound inC hi
      exact winC.injective.apart (Nat.le_trans hB (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
    obtain ⟨c, u, gw⟩ := Guide.enterReadLoop s { l.initial with external := o.store } o.values st
      stdioO inputO hLayout.slot hLayout.userSlot hLayout.separate hLayout.buffer hPhysical
    have hDfU : u[22] = v[22] :=
      (ProvableZdr.Llama2c.Basic.Direction.steps ProvableZdr.Llama2c.Basic.Direction.frozen ForwardSite.lookup
        (by cases s <;> rfl) gw.path).trans hDfO
    have kRead : KeptBytes o.store (Fgets.pushed c)
        (Guide.readWrites s o.values ++ StackWords.ranges c (Fgets.spills c)) :=
      (gw.args.mem ▸ Guide.readFrame s o.values o.store).trans (Fgets.pushed_frame c)
    have hLowO := pO.window.low; have hHiO := pO.window.high
    have cRspEq : c.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 :=
      gw.args.rsp.trans hSlotOEq
    have tokNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
      have eq : Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3344 := by
        rw [chatCaller_sp_eq]; exact bv_sub_add _ 3352 8 (by decide)
      rw [eq]; exact pO.window.at_ (by decide : 3344 ≤ 32712)
    have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [mainBase_usrSent_eqG]; exact pO.window.at_ (by decide : 2185 ≤ 32712)
    have slotONat : (word o.values 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
      rw [hSlotOEq]; exact pO.window.at_ (by decide : 3360 ≤ 32712)
    have userONat : (word o.values 4 + 16).toNat = (mainBase entry + 968).toNat - 3336 := by
      rw [hUserOEq]; exact pO.window.at_ (by decide : 3336 ≤ 32712)
    have rwFacts : ∀ w ∈ Guide.readWrites s o.values ++ StackWords.ranges c (Fgets.spills c),
        ChatLocalWrite entry w ∧ NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧
        NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
        0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
      have hStLim : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · unfold Guide.readWrites at h1
        have forSlot : ChatLocalWrite entry (word o.values 4 - 8, 8) ∧
            NumDisjoint (stdin, Musl.Stdio.fileBytes) (word o.values 4 - 8, 8) ∧
            NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) (word o.values 4 - 8, 8) ∧
            0x419000 ≤ (word o.values 4 - 8).toNat ∧ (word o.values 4 - 8).toNat + 8 ≤ Memory.userLimit :=
          ⟨.inl ⟨3360, 3352, by decide, by decide, by dsimp only; omega, by dsimp only; omega,
            .inl (by dsimp only; omega)⟩,
           .inl (by dsimp only; omega), .inr (by dsimp only; omega), by omega, by omega⟩
        cases s with
        | system | again =>
          simp only [show (Guide.Site.system = Guide.Site.first) = False by decide,
            show (Guide.Site.again = Guide.Site.first) = False by decide,
            ↓reduceIte, List.nil_append, List.mem_singleton] at h1
          subst h1; exact forSlot
        | first =>
          simp only [↓reduceIte, List.mem_append, List.mem_singleton] at h1
          rcases h1 with rfl | rfl
          · exact ⟨.inl ⟨3336, 3328, by decide, by decide, by dsimp only; omega, by dsimp only; omega,
              .inr (by dsimp only; omega)⟩,
             .inl (by dsimp only; omega), .inr (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega⟩
          · exact forSlot
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h2
        have hq := q.1.isLt
        have sNat : (StackWords.slot c q.1).toNat = (mainBase entry + 968).toNat - (3360 + 8 * q.1.val) := by
          unfold StackWords.slot; rw [cRspEq, bv_sub_sub]; exact pO.window.at_ (by omega)
        exact ⟨.inl ⟨3360 + 8 * q.1.val, 3352 + 8 * q.1.val, by omega, by omega,
          by dsimp only; omega, by dsimp only; omega, .inl (by dsimp only; omega)⟩,
          .inl (by dsimp only; omega), .inr (by dsimp only; omega), by dsimp only; omega, by dsimp only; omega⟩
    have pPushed : ChatPersistent l entry (Fgets.pushed c) :=
      pO.afterLocalWrites kRead (fun w hw => (rwFacts w hw).1)
        (fun w hw => (rwFacts w hw).2.1) (fun w hw => (rwFacts w hw).2.2.1)
    have spillHi : ∀ w ∈ StackWords.ranges c (Fgets.spills c),
        0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit :=
      fun w hw => (rwFacts w (List.mem_append_right _ hw)).2.2.2
    have pC : ChatPersistent l entry c.mem :=
      pO.afterLocalWrites (gw.args.mem ▸ Guide.readFrame s o.values o.store)
        (fun w hw => (rwFacts w (List.mem_append_left _ hw)).1)
        (fun w hw => (rwFacts w (List.mem_append_left _ hw)).2.1)
        (fun w hw => (rwFacts w (List.mem_append_left _ hw)).2.2.1)
    have hKsC : { ({ l.initial with external := o.store }) with external := c.mem } = { l.initial with external := c.mem } := rfl
    have hKsP : { ({ l.initial with external := c.mem }) with external := Fgets.pushed c } = { l.initial with external := Fgets.pushed c } := rfl
    have stdioC : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := c.mem } := hKsC ▸ gw.stdio
    have stdioPushed : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Fgets.pushed c } :=
      hKsP ▸ Prompt.stackWindow stdioC (Fgets.pushed_frame c) (pC.stackApart spillHi)
        (fun i hi w hw => pC.apartFromStatic (ChatPersistent.stdinLiveByteBound stdioC.staticIn hi) (spillHi w hw))
    have taskPushed : CallsTaskEntry (Fgets.pushed c) l.tid := taskEntry_of_kept kRead taskO
    have spentPushed : Loop.pipeSpent l (Fgets.pushed c) ≤ Loop.pipeSpent l m + s.bytes.length := by
      have hEq := pipeSpent_eq_of_highWrites (l := l) pO.window.injective kRead
        (fun w hw => (rwFacts w hw).2.2.2)
      rw [hEq]; dsimp only [GuidePrintfKind.emitted] at spentO; rw [spent1] at spentO; exact spentO
    have sbkAllO : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m o.store :=
      sbkPush.trans (sbkO.mono (by omega))
    have spAllO : o.store.currentSpace? = m.currentSpace? := spO.trans spPush
    have fsAllO : o.store.fileSystem = m.fileSystem := fsO.trans fsPush
    obtain ⟨_, eqRead⟩ := kRead.eq
    have spPushed : (Fgets.pushed c).currentSpace? = m.currentSpace? :=
      (by rw [eqRead]; rfl : (Fgets.pushed c).currentSpace? = o.store.currentSpace?).trans spAllO
    have fsPushed : (Fgets.pushed c).fileSystem = m.fileSystem :=
      (by rw [eqRead] : (Fgets.pushed c).fileSystem = o.store.fileSystem).trans fsAllO
    obtain ⟨j2, hj2, path2⟩ := gw.path
    refine (CallsInvariant.steps (fun loc => ?_) path2
      (hCont o rs c u gw hSavedO hSpO hDfO hDfU hHist pPushed stdioPushed taskPushed
        spentPushed sbkAllO kRead spAllO fsAllO spPushed fsPushed pO
          (fun w hw => (rwFacts w hw).1))).mono (by omega)
    exact loc "chat" _ s.back _ ForwardSite.lookup (by cases s <;> rfl)
  refine (CallsInvariant.steps (fun loc => ?_) path1 hRunPrintf).mono (by unfold guideToReadLoopBudget; omega)
  exact loc "chat" _ s.label _ ForwardSite.lookup (by cases s <;> rfl)

/-- Uniform `CallsSegment` budget from `Assistant.guide` through `printf("Assistant: ")`
    into `Assistant.count`. -/
noncomputable def assistantToCountBudget (l : Launch) : Nat :=
  stdoutPrintfBudget l .assistant + 4

/-- Run chat's `"Assistant: "` printf after `encode` returns, transporting `CountEntry`,
    `PipeMemoryAt`, `ChatPersistent`, Print.output history, and Print.output spend into `Assistant.count`. -/
theorem assistantToCount {l entry H phase epoch user} (again : Bool) (pos : Nat)
    {c : Loop.Context} {v m}
    {K : Knows} (L : Lifting Img.image K) (st : List (Frame KernelData))
    {α : Type} (obs : KernelState → Decision → List α)
    {Q : List α → Thread KernelData → Prop} {acc : List α} {b : Nat}
    (hCaller : c.caller = chatCaller entry)
    (hEnv : c.env = heapEnv l)
    (hFiles : c.files = [])
    (hTid : c.tid = l.tid)
    (hCount : Loop.CountEntry c again pos v m)
    (hMem : Loop.PipeMemoryAt l c m H phase epoch user)
    (p : ChatPersistent l entry m)
    (hFs : word v 53 = 0x418078)
    (hBudget : Loop.pipeSpent l m + 11 ≤ Spec.Llama2c.outMax)
    (hCont : ∀ (o : CFG.Output Value KernelData Reg.count) rs,
      Loop.CountEntry c again pos o.values o.store →
      Loop.PipeMemoryAt l c o.store H phase o.store user →
      ChatPersistent l entry o.store →
      memLoad o.store (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 →
      o.store.currentSpace? = m.currentSpace? → o.store.fileSystem = m.fileSystem →
      StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m o.store →
      Public.history.holds rs →
      Loop.pipeSpent l o.store ≤ Loop.pipeSpent l m + 11 →
      CallsSegment L l.tid obs Q b (acc ++ callsObserved obs rs)
        (Assistant.count again o.values o.store st)) :
    CallsSegment L l.tid obs Q (assistantToCountBudget l + b) acc
      (Assistant.guide again v m st) := by
  have hLow := p.window.low; have hHi := p.window.high
  have hSp : word v 4 = Alloc.sp (chatCaller entry) := hCount.stack.trans (by rw [hCaller])
  have spEq : word v 4 = (mainBase entry + 968) - BitVec.ofNat 64 3352 :=
    hSp.trans (chatCaller_sp_eq entry)
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have slotEq : word v 4 - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [spEq]; exact bv_sub_sub _ 3352 8
  have slotNat : (word v 4 - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [slotEq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have r232Eq : word v 4 - 232 = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
    rw [spEq]; exact bv_sub_sub _ 3352 232
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨pCall, ⟨j1, hj1, path1⟩, passed⟩ := Assistant.toPrint again v m st
    (by rw [r232Eq]; exact p.regionAt (off := 3584) (len := 232) (by decide) (by decide))
  have kPush : KeptBytes m pCall.mem [(word v 4 - 8, 8)] := by
    rw [passed.mem]; exact KeptBytes.store ..
  have stdioM : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m } := hFiles ▸ hMem.stdio
  obtain ⟨p1, stdio1, input1, spent1, _, _, _⟩ := afterStackLocalWrites p stdioM hMem.input kPush (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  have task1 : CallsTaskEntry pCall.mem l.tid := taskEntry_of_kept kPush (hTid ▸ hMem.task)
  have sbkPush : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m pCall.mem := by
    apply StdoutBytesKept.of_bytes p kPush.bytes _ (by omega)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl (by dsimp only; omega)
  obtain ⟨_, eqPush⟩ := kPush.eq
  have spPush : pCall.mem.currentSpace? = m.currentSpace? := by rw [eqPush]; rfl
  have fsPush : pCall.mem.fileSystem = m.fileSystem := by rw [eqPush]
  have pFs : word pCall.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst passed.saved.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have pDf : (pCall.args[22]'(by decide)).get 1 = 0 := by rw [passed.df]; exact hCount.df
  have hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360 :=
    passed.rsp.trans slotEq
  have hLen11 : GuidePrintfKind.assistant.emitted.length = 11 := by decide +kernel
  have hRunPrintf : CallsSegment L l.tid obs Q (stdoutPrintfBudget l .assistant + b + 1) acc
      (Assistant.printing again pCall st) := by
    refine stdoutPrintf .assistant L (Assistant.frames again st) obs (b := b)
      trivial passed.ready passed.format (fun _ _ h => by cases h)
      pFs pDf hPRsp p1 stdio1 input1 task1 (by rw [hLen11, spent1]; exact hBudget)
      (Assistant.printing again pCall st) (Assistant.printfEntry again pCall st) ?_
    intro o rs abiP dfP hHist pO stdioO inputO taskO spentO sbkO spO fsO
    refine ⟨Assistant.count again o.values o.store st, Assistant.afterPrint passed abiP st, ?_⟩
    have sbkAll : StdoutBytesKept entry (Alloc.sp (chatCaller entry)) m o.store :=
      sbkPush.trans (sbkO.mono (by omega))
    have spAll : o.store.currentSpace? = m.currentSpace? := spO.trans spPush
    have fsAll : o.store.fileSystem = m.fileSystem := fsO.trans fsPush
    have hAbove : ∀ x : Ptr, (Alloc.sp (chatCaller entry)).toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte o.store x = memByte m x := sbkAll.above p (by omega)
    obtain ⟨heapO, keptAllocs⟩ := StdoutBytesKept.heapInv p (hEnv ▸ hMem.heap) spAll fsAll sbkAll (by omega)
    have loadFrame (off bits : Nat) (hhi : off + bits / 8 ≤ 2776) :
        memLoad o.store (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits =
        memLoad m (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off) bits := by
      have eqOff : Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off =
          (mainBase entry + 968) - BitVec.ofNat 64 (3352 - off) := by
        rw [chatCaller_sp_eq]; exact bv_sub_add _ 3352 off (by omega)
      have offNat : (Alloc.sp (chatCaller entry) + BitVec.ofNat 64 off).toNat =
          (mainBase entry + 968).toNat - (3352 - off) := by
        rw [eqOff]; exact p.window.at_ (by omega)
      exact load_from_above hAbove (by omega) (by omega)
    have loadC (off bits : Nat) (hhi : off + bits / 8 ≤ 2384) :
        memLoad o.store (Alloc.sp c.caller + BitVec.ofNat 64 off) bits =
        memLoad m (Alloc.sp c.caller + BitVec.ofNat 64 off) bits := by
      rw [hCaller]; exact loadFrame off bits (by omega)
    have hCountEq : memLoad o.store (Alloc.sp c.caller + 92) 32 = memLoad m (Alloc.sp c.caller + 92) 32 :=
      loadC 92 32 (by decide)
    have hSavedO : CalleeSavedKept v o.values := passed.saved.trans abiP.2.2
    have hSpO : word o.values 4 = Alloc.sp c.caller := by
      have h1 : word o.values 4 = word v 4 - 8 + 8 := by rw [abiP.2.1, passed.rsp]
      have h2 : word v 4 - 8 + 8 = word v 4 := by generalize word v 4 = x; bv_omega
      exact h1.trans (h2.trans hCount.stack)
    have countO : Loop.CountEntry c again pos o.values o.store := by
      refine ⟨?_, by rw [hCountEq]; exact hCount.two, hSpO,
        hSavedO.2.2.2.1.trans hCount.sampler,
        hSavedO.2.2.2.2.2.2.trans hCount.controls,
        (dfP.trans passed.df) ▸ hCount.df,
        fun h => hSavedO.2.2.2.2.1.trans (hCount.first h),
        fun h => ?_⟩
      · cases again with
        | false => exact hCount.position
        | true =>
          change ((word o.values 5).setWidth 32).toNat = pos
          rw [hSavedO.2.1]; exact hCount.position
      · unfold Assistant.index; rw [hSavedO.1]; exact hCount.reset h
    have roomO : Musl.Fmt.Region o.store (Alloc.sp c.caller - 8) 2392 := by
      rw [hCaller, sp8Eq]; exact pO.regionAt (off := 3360) (len := 2392) (by decide) (by decide)
    have savesO : Output.Epilogue.Saved c.caller o.store := by
      refine ⟨fun i => (loadC (2328 + 8 * i.val) 64 (by have := i.isLt; omega)).trans (hMem.saves.bank i), ?_⟩
      have rspEq : c.caller.rsp = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2376 := by
        rw [hCaller]; unfold Alloc.sp Alloc.bottom; bv_omega
      rw [rspEq]; exact (loadFrame 2376 64 (by decide)).trans (by rw [← rspEq]; exact hMem.saves.ret)
    have userTextO : CString o.store (Alloc.sp c.caller + 656) user := by
      refine ⟨hMem.userText.1, readable_of_currentSpace spAll hMem.userText.2.1, ?_⟩
      intro i hi
      have h656Eq : Alloc.sp (chatCaller entry) + 656 = (mainBase entry + 968) - BitVec.ofNat 64 2696 := by
        rw [chatCaller_sp_eq]; exact bv_sub_add _ 3352 656 (by decide)
      have h656Nat : (Alloc.sp (chatCaller entry) + 656).toNat = (mainBase entry + 968).toNat - 2696 := by
        rw [h656Eq]; exact p.window.at_ (by decide : 2696 ≤ 32712)
      have hBound : i < user.length + 1 := by simpa using hi
      have hFit := hMem.userFit
      have addr := toNat_add_ofNat (by rw [hCaller, h656Nat]; omega : (Alloc.sp c.caller + 656).toNat + (user.length + 1) ≤ Memory.userLimit) hBound
      have hB : memLoad o.store (Alloc.sp c.caller + 656 + BitVec.ofNat 64 i) 8 =
          memLoad m (Alloc.sp c.caller + 656 + BitVec.ofNat 64 i) 8 :=
        load_from_above hAbove (by change _ + 1 ≤ _; rw [addr, hCaller, h656Nat]; omega) (by rw [addr, hCaller, h656Nat]; omega)
      exact hB.trans (hMem.userText.2.2 i hi)
    have tokensValidO : Assistant.Tokens o.store c.tokens (memLoad o.store (Alloc.sp c.caller + 92) 32).toNat := by
      rw [hCountEq]
      have hCap := hMem.capacity
      refine ⟨hMem.tokensValid.length,
        fun i hi => readable_of_currentSpace spAll (hMem.tokensValid.read i hi),
        fun i hi => ?_⟩
      have hEqCell : memLoad o.store (Assistant.cell c.tokens i) 32 =
          memLoad m (Assistant.cell c.tokens i) 32 := by
        apply memLoad_congr; intro j hj
        have hCell : Assistant.cell c.tokens i + BitVec.ofNat 64 j = c.tokens + BitVec.ofNat 64 (4 * i + j) := by
          unfold Assistant.cell; rw [BitVec.ofNat_add]; bv_omega
        rw [hCell]
        exact keptAllocs (c.tokens, 4608) hMem.allocated (4 * i + j) (by dsimp only; omega)
      rw [hEqCell]; exact hMem.tokensValid.vocab i hi
    obtain ⟨_, hTimO⟩ := pO.timers
    have memO : Loop.PipeMemoryAt l c o.store H phase o.store user := {
      room := roomO
      steps := (loadC 44 32 (by decide)).trans hMem.steps
      saves := savesO
      array := (loadC 8 64 (by decide)).trans hMem.array
      transformer := (loadC 24 64 (by decide)).trans hMem.transformer
      tokenizer := (loadC 32 64 (by decide)).trans hMem.tokenizer
      previousUser := (loadC 16 64 (by decide)).trans hMem.previousUser
      rendered := (loadC 48 64 (by decide)).trans hMem.rendered
      format := (loadC 56 64 (by decide)).trans hMem.format
      allocated := hMem.allocated
      heap := hEnv.symm ▸ heapO
      sys := pO.sys
      injective := pO.window.injective
      quiet := ⟨.refl _, hTimO.quiet⟩
      userText := userTextO
      arrayRead := readable_of_currentSpace spAll hMem.arrayRead
      capacity := by rw [hCountEq]; exact hMem.capacity
      tokensValid := tokensValidO
      stdio := hFiles.symm ▸ stdioO
      input := inputO
      userFit := hMem.userFit
      task := hTid.symm ▸ taskO
    }
    have slot : mainBase entry + 384 = Alloc.sp (chatCaller entry) + BitVec.ofNat 64 2768 := by
      rw [chatCaller_sp_eq]; bv_omega
    have sortedEq : memLoad o.store (mainBase entry + 384) 64 = memLoad m (mainBase entry + 384) 64 := by
      rw [slot]; exact loadFrame 2768 64 (by decide)
    exact hCont o rs countO memO pO sortedEq spAll fsAll sbkAll hHist (by rw [hLen11, spent1] at spentO; exact spentO)
  refine (CallsInvariant.steps (fun loc => ?_) path1 hRunPrintf).mono (by unfold assistantToCountBudget; omega)
  exact loc "chat" _ (Assistant.printLabel again) _ ForwardSite.lookup (by cases again <;> rfl)

end ProvableZdr.Llama2c.ChatLoop
