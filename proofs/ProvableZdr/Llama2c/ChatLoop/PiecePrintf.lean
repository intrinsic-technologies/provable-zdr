import ProvableZdr.Llama2c.ChatLoop.PieceWriter
import ProvableZdr.Llama2c.ChatLoop.GuidePrintf
import ProvableZdr.Llama2c.Musl.Fmt.Print.PadContract

/-! timer-aware `printf("%s", piece)` driver (`piecePrintfReady`) for
    arbitrary decoded tokenizer pieces (`bs.length ≤ 32`, with or without `'\n'`,
    from `.rodata`, main-frame `tok.byte_pieces`, or heap-allocated vocabulary
    entries `(t.ptr m id, piece.length + 1) ∈ H'.allocs`).

    Uses `Fwritex.stdoutWriterBudgetFull` (`10 * lim + 180`) with an explicit
    closed-form `printf_core` budget (`emitBudgetWithTimersFull`), yielding the
    exact concrete uniform bound `positionPrintBudget` matching `chatCosts.print`. -/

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

/-! ### Explicit closed-form `printf_core` / `printf` budget over `stdoutWriterSpecFull` -/

private theorem padBudgetFull (s : FileSink) (limit : Nat) :
    CallsBudgetAt Img.image "pad.part.0" (Musl.Fmt.Print.padSpec s Fwritex.stdoutWriterSpecFull)
      limit (49 + ((10 * limit + 180) + (7 + 1))) := by
  intro a v m sz hp stack
  obtain ⟨⟨rfl, rfl⟩, ret, entry, ready⟩ := hp
  change Musl.Fmt.Print.LabelContext Fwritex.stdoutWriterSpecFull at a
  obtain ⟨d, child, path⟩ := Musl.Fmt.Print.padWritePath a.caller entry
  obtain ⟨bound, pre, quiet, footer⟩ := ready d child
  obtain ⟨u, entered, body⟩ := Fwritex.stdoutWriterBudgetFull limit (a.write d) d.args d.mem
    (Nat.le_trans bound sz) pre (Musl.Fmt.Print.padWriterFrame :: stack)
  have small : Thread.enterFn Img.image "__fwritex" d.args d.mem [Musl.Fmt.Print.padWriterFrame] =
      some (Fwritex.block 0 Img.Fn.__fwritex.b0 d.args d.mem [Musl.Fmt.Print.padWriterFrame]) := by
    rw [Thread.enterFn_of_func Fwritex.lookup]; rfl
  have full : Thread.enterFn Img.image "__fwritex" d.args d.mem (Musl.Fmt.Print.padWriterFrame :: stack) =
      some (Fwritex.block 0 Img.Fn.__fwritex.b0 d.args d.mem (Musl.Fmt.Print.padWriterFrame :: stack)) := by
    rw [Thread.enterFn_of_func Fwritex.lookup]; rfl
  obtain rfl := Option.some.inj (entered.symm.trans full)
  have route := Musl.Stdio.Direction.prefixUnder (path _ small) stack
  have start : Thread.enterFn Img.image "pad.part.0" a.caller.args a.caller.mem stack =
      some (Musl.Fmt.Print.padAt 0 Img.Fn.pad_part_0.b0 a.caller.args a.caller.mem stack) := by
    rw [Thread.enterFn_of_func Musl.Fmt.Print.lookupPad]; rfl
  refine ⟨_, start, ?_⟩
  intro K L tid current only α obs acc
  obtain ⟨_, eq⟩ := (child.footprint entry.room).eq
  have nested := (show CallsTaskEntry a.caller.mem tid from ⟨current, only⟩).of_tasks
    (m' := d.mem) (by rw [eq]) (by rw [eq])
  have tail_ : CallsSegment L tid obs
      (CallsEnd (K := K) Img.image (Musl.Fmt.Print.padSpec s Fwritex.stdoutWriterSpecFull) a stack tid obs acc)
      ((10 * limit + 180) + (7 + 1)) acc (Fwritex.block 0 Img.Fn.__fwritex.b0 d.args d.mem (Musl.Fmt.Print.padWriterFrame :: stack)) := by
    apply Calls.resumeOrStop (b := 7) (body K L tid nested.current nested.alone α obs acc) nested
    · intro mid log written _
      obtain ⟨abi, f, bytes⟩ := footer mid log written
      obtain ⟨o, done_, outer, store, df⟩ := Musl.Fmt.Print.padFinish child ret abi f.footer
      refine ⟨_, Musl.Fmt.Print.padResume abi child.ret stack, ?_⟩
      apply Musl.Stdio.CallReturn.segment done_ rfl stack f.timer (fun loc => loc "pad.part.0" _ 10 _ Musl.Fmt.Print.lookupPad rfl)
      intro w end_
      apply CallsEnd.of_returnThread end_ _ rfl
      refine ⟨outer, d, mid, child, written, store, df, store ▸ f.timer, ?_⟩
      rw [store]
      exact fun clear => s.append quiet (bytes clear)
    · intro w log stopped past; exact .inl (.inr ⟨stopped, log, ⟨d, child, past⟩, rfl⟩)
    · intro w log fault past; exact .inr ⟨fault, log, ⟨d, child, past⟩, rfl⟩
  obtain ⟨j, hj, steps⟩ := route
  exact (CallsInvariant.steps (fun loc => loc.enterFn start) steps tail_).mono (by omega)

private theorem emitBudgetWithTimersFull (state : KernelState) (owner : Tid)
    (aligned : Musl.Fmt.Print.AlignedRead) (s : FileSink) (t : PrintTemplate) (limit : Nat) :
    CallsBudgetAt Img.image "printf_core"
      (Musl.Fmt.Print.emitSpecWithTimers state owner s Fwritex.stdoutWriterSpecFull t) limit
      (Musl.Fmt.Print.replayCost limit (49 + (10 * limit + 180 + 8)) limit) := by
  have wd := Fwritex.stdoutWriterBudgetFull limit
  have wp := padBudgetFull s limit
  intro a v m size pre stack
  change EmitContext s Fwritex.stdoutWriterSpecFull at a
  obtain ⟨⟨rfl, rfl⟩, entry, quiet⟩ := pre
  change a.writes.limit + (24 + Musl.Fmt.Print.itemCost a.items) + (a.items.flatMap Musl.Fmt.Print.Item.chunks).length ≤ limit at size
  have writers : ∀ k : Musl.Fmt.Print.WriteAction,
      CallsBudgetAt Img.image k.name (k.spec s Fwritex.stdoutWriterSpecFull) a.writes.limit
        (49 + (10 * limit + 180 + 8)) := by
    intro k
    cases k with
    | direct => exact Musl.Fmt.Print.budgetAdjust wd (by omega) (by omega)
    | padZero => exact Musl.Fmt.Print.budgetAdjust wp (by omega) (by omega)
  have ent : Thread.enterFn Img.image "printf_core" a.caller.args a.caller.mem stack =
      some (Musl.Fmt.Print.coreAt 0 Img.Fn.printf_core.b0 a.caller.args a.caller.mem stack) := by
    rw [Thread.enterFn_of_func Musl.Fmt.Print.lookupCore]; rfl
  refine ⟨_, ent, ?_⟩
  intro K L tid current only α obs acc
  have program := Musl.Fmt.Print.emitProgram aligned entry
  apply CallsSegment.mono
    (n := Musl.Fmt.Print.replayCost (24 + Musl.Fmt.Print.itemCost a.items) (49 + (10 * limit + 180 + 8))
      (a.items.flatMap Musl.Fmt.Print.Item.chunks).length) _
    (Musl.Fmt.Print.replayBound (by omega) (by omega))
  apply program.replayAtReturn writers (show CallsTaskEntry a.caller.mem tid from ⟨current, only⟩) stack
  · intro o log done_ effect trace u m elapsed ret
    apply CallsEnd.of_returnThread ret _ rfl
    refine ⟨o.store, elapsed, done_.1, done_.2, ?_, fun clear => ⟨done_.1.1, ?_, done_.1.2.1⟩, trace⟩
    · exact Musl.Stdio.expiredReachableTimers (s := { state with external := o.store }) elapsed (quiet o.store done_.2)
    · change s.Emits a.file (a.bytes t) a.caller.mem o.store
      rw [← entry.output]; exact (effect clear).2
  · intro kind ctx d bs prior u log trail carries admitted stopped past
    exact .inl (.inr ⟨stopped, prior ++ log, ⟨kind, ctx, d, bs, prior, log, trail, carries, admitted, past, rfl⟩, rfl⟩)
  · intro kind ctx d bs prior u log trail carries admitted broken past
    exact .inr ⟨by cases kind <;> exact broken, prior ++ log,
      ⟨kind, ctx, d, bs, prior, log, trail, carries, admitted, past, rfl⟩, rfl⟩

/-- Explicit concrete uniform step budget for `printf("%s", piece)` on v5
    pipe-backed stdout (covering fitting, direct overflow, and line-buffered LF split).
    Matches `chatCosts.print`. -/
def positionPrintBudget : Nat :=
  3100 + Musl.Fmt.Print.replayCost 3100 (49 + (10 * 3100 + 300 + 8)) 3100 + 128

/-- Parameterized `printf` specification over `Fwritex.stdoutWriterSpecFull`. -/
def piecePrintfSpec (l : Launch) (first : Bool) : CallsSpec true :=
  Musl.Stdio.withDirection
    (Print.wrapWithTimers false
      (Vfprintf.bufferedSpecWithTimers (dry := Musl.Fmt.Print.drySpec .piece) l.initial l.tid (fun _ => 1244)
        (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece)
        first))
    Print.Context.caller

theorem emitCoreDirectionFull (l : Launch) (t : PrintTemplate) :
    Formatter.CoreDirection
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull t) := by
  intro a v m o rs pre post
  obtain ⟨⟨rfl, rfl⟩, _, _⟩ := pre
  obtain ⟨_, _, end_, _⟩ := post
  exact end_.2.2

private theorem replayCost_mono_mid (a : Nat) {b1 b2 : Nat} (hb : b1 ≤ b2) :
    ∀ c, Musl.Fmt.Print.replayCost a b1 c ≤ Musl.Fmt.Print.replayCost a b2 c
  | 0 => by simp [Musl.Fmt.Print.replayCost]
  | c + 1 => by simp only [Musl.Fmt.Print.replayCost]; have := replayCost_mono_mid a hb c; omega

theorem piecePrintfBudget (l : Launch) (first : Bool) :
    CallsBudgetAt Img.image "printf" (piecePrintfSpec l first) 3100 positionPrintBudget := by
  have hEmit := emitBudgetWithTimersFull l.initial l.tid Musl.Fmt.Print.alignedRead
    (formatterSink l) .piece 3100
  have hDir := Formatter.directedPrintfWithTimers l.initial l.tid first
    (Musl.Fmt.Print.dryWithin .piece) (emitCoreDirectionFull l .piece) hEmit
  have hMono := replayCost_mono_mid 3100 (b1 := 49 + (10 * 3100 + 180 + 8))
    (b2 := 49 + (10 * 3100 + 300 + 8)) (by decide) 3100
  have hLe : 3100 + Musl.Fmt.Print.replayCost 3100 (49 + (10 * 3100 + 180 + 8)) 3100 +
      (if first then 107 else 71) + 21 ≤ positionPrintBudget := by
    unfold positionPrintBudget
    have hF : (if first then 107 else 71) ≤ 107 := by cases first <;> decide
    omega
  intro a v m sz pre stack
  obtain ⟨t, ent, run⟩ := hDir a v m sz pre stack
  refine ⟨t, ent, fun K L tid cur only α obs acc => (run K L tid cur only α obs acc).mono hLe⟩

theorem writerTraceFull_replyRule {l : Launch} {f : BitVec 64} {sent : List Bytes} {rs}
    (tr : Musl.Fmt.Print.WriterTrace (formatterSink l) Fwritex.stdoutWriterSpecFull f sent rs) :
    ∀ r ∈ rs, replyRule r := by
  induction tr with
  | nil => intro _ h; cases h
  | @cons kind ctx d bs o log chunks rest _ _ post _ ih =>
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · cases kind with
      | direct => exact Fwritex.stdoutWriterHistoryFull post r h1
      | padZero =>
        obtain ⟨_, _, _, _, wPost, _⟩ := post
        exact Fwritex.stdoutWriterHistoryFull wPost r h1
    · exact ih r h2

theorem returnTraceFull_replyRule {l : Launch} {f : BitVec 64} {chunks : List Bytes} {o rs}
    (tr : Musl.Fmt.Print.ReturnTrace (formatterSink l) Fwritex.stdoutWriterSpecFull f chunks o rs) :
    Public.history.holds rs := by
  obtain ⟨_, _, _, wt, _⟩ := tr
  exact writerTraceFull_replyRule wt

theorem emitSpecFull_exit_false {l : Launch} {t a tid u rs} :
    ¬ (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull t).exit a tid u rs := by
  rintro ⟨kind, ctx, d, bs, prior, log, _, _, _, hExit, _⟩
  cases kind with
  | direct =>
    rcases ctx with (c | dc) | dc <;> exact hExit
  | padZero =>
    obtain ⟨d', _, hE⟩ := hExit
    cases hCtx : ctx.write d' with
    | inl b => cases b <;> simp only [hCtx] at hE <;> exact hE
    | inr dc => simp only [hCtx] at hE; exact hE

theorem emitSpecFull_fault_false {K : Knows} {l : Launch} {t a tid u rs} :
    ¬ (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull t).fault K a tid u rs := by
  rintro ⟨kind, ctx, d, bs, prior, log, _, _, _, hFault, _⟩
  cases kind with
  | direct =>
    rcases ctx with (c | dc) | dc <;> exact hFault
  | padZero =>
    obtain ⟨d', _, hF⟩ := hFault
    cases hCtx : ctx.write d' with
    | inl b => cases b <;> simp only [hCtx] at hF <;> exact hF
    | inr dc => simp only [hCtx] at hF; exact hF

theorem piecePrintfSpec_exit_false {l : Launch} {first a tid u rs} :
    ¬ (piecePrintfSpec l first).exit a tid u rs := by
  rintro ⟨_, _, hEx⟩
  exact emitSpecFull_exit_false hEx

theorem piecePrintfSpec_fault_false {K : Knows} {l : Launch} {first a tid u rs} :
    ¬ (piecePrintfSpec l first).fault K a tid u rs := by
  rintro ⟨_, _, hFl⟩
  exact emitSpecFull_fault_false hFl

/-! ### Private stack, `vfprintf`, and `.piece` emit helpers -/

private theorem bv_sub_sub_pp (x : BitVec 64) (a b : Nat) :
    x - BitVec.ofNat 64 a - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  bv_omega

private theorem bv_sub_add_pp (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    x - BitVec.ofNat 64 a + BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a - b) := by
  bv_omega

private theorem memByte_afterTimers_pp {k m : KernelData} (t : TimersExpired k m) (x : Ptr) :
    memByte m x = memByte k x := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem fs_afterTimers_pp {k m : KernelData} (t : TimersExpired k m) :
    m.fileSystem = k.fileSystem := by
  induction t with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

private theorem timersExpired_trans_pp {a b c : KernelData}
    (h1 : TimersExpired a b) (h2 : TimersExpired b c) : TimersExpired a c := by
  induction h1 with
  | refl => exact h2
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih h2)

private theorem taskAlone_afterTimers_pp {k m : KernelData} {tid : Tid}
    (t : TimersExpired k m) (hAl : TaskAlone k tid) : TaskAlone m tid := by
  intro u' tk' hu'
  change m.tasks.get? u' = some tk' at hu'
  rw [t.memory.2.2.2] at hu'
  exact hAl u' tk' hu'

private theorem current_afterTimers_pp {k m : KernelData} (t : TimersExpired k m) :
    m.current = k.current :=
  t.memory.2.2.1

private theorem memLoad32_eq_setWidth_128_pp (m : KernelData) (a : Ptr) :
    memLoad m a 32 = (memLoad m a 128).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [memLoad, List.range, List.range.loop, hi]

private theorem clear8_of_32_pp {k : KernelData} (h : memLoad k stdout 32 &&& 32#32 = 0) :
    memLoad k stdout 8 &&& 32#8 = 0 := by
  have h8 : memLoad k stdout 8 = (memLoad k stdout 32).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [memLoad, List.range, List.range.loop, hi]
  have h32b : ∀ j < 8, (32#8).getLsbD j = (32#32).getLsbD j := by decide
  rw [h8]; generalize memLoad k stdout 32 = v at h ⊢
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 32 => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at this ⊢
  rw [h32b i hi]; exact this

private theorem load_from_above_pp {m m' : KernelData} {lo : Nat} {a : Ptr} {bits : Nat}
    (hKeep : ∀ x : Ptr, lo ≤ x.toNat → x.toNat < Memory.userLimit → memByte m' x = memByte m x)
    (hLow : a.toNat + bits / 8 ≤ Memory.userLimit) (hGe : lo ≤ a.toNat) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_congr; intro i hi
  have addr := toNat_add_ofNat hLow hi
  exact hKeep (a + BitVec.ofNat 64 i) (by omega) (by omega)

private theorem subWindow_pp {m : KernelData} {rsp : Ptr} {below above k b a : Nat}
    (w : Llama2c.Calls.Window m rsp below above) (hk : k + b ≤ below) (ha : a ≤ k + above) :
    Llama2c.Calls.Window m (rsp - BitVec.ofNat 64 k) b a := by
  have hLow := w.low; have hHi := w.high
  have baseNat : (rsp - BitVec.ofNat 64 k).toNat = rsp.toNat - k := w.at_ (by omega)
  have loEq : (rsp - BitVec.ofNat 64 k) - BitVec.ofNat 64 b = rsp - BitVec.ofNat 64 (k + b) :=
    bv_sub_sub_pp rsp k b
  refine ⟨by omega, by omega, ?_, ?_, w.injective⟩
  · rw [loEq]; exact w.readAt hk (by omega)
  · rw [loEq]; exact w.writeAt hk (by omega)

private theorem regionAt_of_window_pp {m : KernelData} {rsp : Ptr} {below above k n : Nat}
    (w : Llama2c.Calls.Window m rsp below above) (hk : k ≤ below) (hn : n ≤ k) :
    Musl.Fmt.Region m (rsp - BitVec.ofNat 64 k) n :=
  ⟨w.readAt hk (by omega), w.writeAt hk hn, fun a b _ _ => w.injective a b trivial trivial⟩

private theorem savedFrame_of_load_pp {c : Call} {B : Ptr} {m m' : KernelData}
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

private theorem cstring_of_sbk {entry : KernelState} {sp ptr : Ptr} {bs : List UInt8} {m m' : KernelData}
    (hCstr : CString m ptr bs)
    (hAway : PieceSrcAway entry sp ptr (bs.length + 1))
    (hSbk : StdoutBytesKept entry sp m m')
    (hSp : m'.currentSpace? = m.currentSpace?) :
    CString m' ptr bs := by
  have view : Memory.space m' = Memory.space m := by simp [Memory.space, hSp]
  refine ⟨hCstr.1, ⟨hCstr.2.1.1, Accessible.of_space' view hCstr.2.1.2⟩, fun i hi => ?_⟩
  have hLt : i < bs.length + 1 := by simpa using hi
  have hB := hAway.bytes_kept hSbk i hLt
  have hL : memLoad m' (ptr + BitVec.ofNat 64 i) 8 = memLoad m (ptr + BitVec.ofNat 64 i) 8 := by
    simpa [memLoad] using congrArg UInt8.toBitVec hB
  exact hL.trans (hCstr.2.2 i hi)

private theorem pointerTableLoads_pp {m : KernelData} (ro : RodataAtLaunch m) :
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
  exact ⟨ro.access _ 1 (by decide) (by decide), (ro.load _ 8 (by decide) (by decide)).trans h1,
    ro.access _ 4 (by decide) (by decide), (ro.load _ 32 (by decide) (by decide)).trans h2,
    ro.access _ 4 (by decide) (by decide), (ro.load _ 32 (by decide) (by decide)).trans h3⟩

private theorem afterStackLocalWrites_pp {l entry H m m' remaining} {W : List Range}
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
      (∀ a : Ptr, ∀ bits : Nat, a.toNat + bits / 8 ≤ 0x419000 →
        memLoad m' a bits = memLoad m a bits) ∧
      SuccessfulBytes (formatterSink l) stdout [] m m' := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have tokNat : (Alloc.sp (chatCaller entry) + 8).toNat = (mainBase entry + 968).toNat - 3344 := by
    rw [show Alloc.sp (chatCaller entry) + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3344 by
      rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega]
    exact p.window.at_ (by decide : 3344 ≤ 32712)
  have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
    rw [show Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 by
      rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega]
    exact p.window.at_ (by decide : 2185 ≤ 32712)
  have hWAll : ∀ w ∈ W, StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧ NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      0x419000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ Memory.userLimit := by
    intro w hw; obtain ⟨w1, w2⟩ := hW w hw
    have hInLim : stdin.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    exact ⟨.inl ⟨by omega, by omega⟩,
      .inl ⟨32712, 3352, by decide, by decide, w1, by omega, .inl (by dsimp only; omega)⟩,
      .inl (by dsimp only; omega), .inr (by dsimp only; omega), by omega, by omega⟩
  obtain ⟨_, eq⟩ := fr.eq
  have spEq : m'.currentSpace? = m.currentSpace? := by rw [eq]; rfl
  have pipesEq : m'.pipes = m.pipes := by rw [eq]
  have loadLo : ∀ a : Ptr, ∀ bits : Nat, a.toNat + bits / 8 ≤ 0x419000 → memLoad m' a bits = memLoad m a bits := by
    intro a bits hle
    apply fr.load (Nat.le_trans hle (by decide))
    intro w hw; have wa := hWAll w hw
    exact p.window.injective.apart (Nat.le_trans hle (by decide)) wa.2.2.2.2.2 (.inl (by dsimp only; omega))
  have oldOut : FileRep m stdout .stdout := stdio.staticOut
  have outRep' : FileRep m' stdout .stdout :=
    oldOut.words (fr.readable oldOut.readable) (fr.writable oldOut.writable)
      (fr.readable oldOut.bufRead) (fr.writable oldOut.bufWrite)
      (fun off bits hm => by
        have fit := repWordsFit _ hm
        have hOut : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
        have aEq := toNat_add_ofNat (a := stdout) (n := Musl.Stdio.fileBytes) (Nat.le_trans hOut (by decide)) (by omega : off < Musl.Stdio.fileBytes)
        exact loadLo _ _ (by rw [aEq]; have := fit.2; omega))
  have inputOf {rem : List UInt8} (inp : PipeInputWindow l { l.initial with external := m } rem) :
      PipeInputWindow l { l.initial with external := m' } rem := by
    have inRep : FileRep m stdin .stdin := stdio.staticIn
    have h8 : field m' stdin 8 64 = field m stdin 8 64 := loadLo _ _ (by decide)
    have h16 : field m' stdin 16 64 = field m stdin 16 64 := loadLo _ _ (by decide)
    obtain ⟨xs, bytes, queue⟩ := inp
    refine ⟨xs, ⟨by change (field m' stdin 16 64).toNat = (field m' stdin 8 64).toNat + xs.length; rw [h8, h16]; exact bytes.extent,
      fun ne => by change Readable m' (field m' stdin 8 64) xs.length; rw [h8]; exact fr.readable (bytes.readable ne),
      fun i hi => by
        change memLoad m' (field m' stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
        have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := bytes.extent
        have hB := ChatPersistent.stdinLiveByteBound inRep (by omega : (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat)
        exact (loadLo _ _ hB).trans (bytes.bytes i hi)⟩,
      by simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq] using queue⟩
  have spentEq : Loop.pipeSpent l m' = Loop.pipeSpent l m := by
    have o40 : field m' stdout 40 64 = field m stdout 40 64 := loadLo _ _ (by decide)
    have o56 : field m' stdout 56 64 = field m stdout 56 64 := loadLo _ _ (by decide)
    have e40 : field m' stderr 40 64 = field m stderr 40 64 := loadLo _ _ (by decide)
    have e56 : field m' stderr 56 64 = field m stderr 56 64 := loadLo _ _ (by decide)
    change (Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.sink).length +
      Musl.Stdio.pending m' stdout + Musl.Stdio.pending m' stderr =
      (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink).length +
      Musl.Stdio.pending m stdout + Musl.Stdio.pending m stderr
    unfold Musl.Stdio.pending; simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq, o40, o56, e40, e56]
  have pf' : PipeFrame l { l.initial with external := m' } := by
    rw [eq]; exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have stdin' : StdinWindow l { l.initial with external := m' } := by
    obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, inputOf hn⟩
  have stdio' := stdioInv_of_stdout_update stdio p spEq pf' outRep' stdin' (by rw [spentEq]; exact stdio.budget)
    (fun w hw => (hWAll w hw).1) fr.bytes
  have p' := p.afterLocalWrites fr (fun w hw => (hWAll w hw).2.1) (fun w hw => (hWAll w hw).2.2.1) (fun w hw => (hWAll w hw).2.2.2.1)
  have quiet : SuccessfulBytes (formatterSink l) stdout [] m m' := by
    intro hClear
    have flEq : memLoad m' stdout 32 = memLoad m stdout 32 := loadLo _ _ (by decide)
    refine ⟨by unfold clearFile at hClear ⊢; rwa [flEq] at hClear, ?_⟩
    change pipeContents l stdout m' = pipeContents l stdout m ++ []
    rw [List.append_nil]; unfold pipeContents
    have pbEq : Spec.Llama2c.pipeBytes { l.initial with external := m' } l.ports.sink =
        Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq]
    have o40 : field m' stdout 40 64 = field m stdout 40 64 := loadLo _ _ (by decide)
    have o56 : field m' stdout 56 64 = field m stdout 56 64 := loadLo _ _ (by decide)
    have pEq : Musl.Stdio.pending m' stdout = Musl.Stdio.pending m stdout := by unfold Musl.Stdio.pending; rw [o40, o56]
    rw [pbEq, pEq, o56]
    apply congrArg (Spec.Llama2c.pipeBytes { l.initial with external := m } l.ports.sink ++ ·)
    apply List.ext_getElem
    · simp [WriteRequest.chunk]
    · intro i hi1 _
      simp only [WriteRequest.chunk, List.getElem_ofFn, List.length_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hi1 ⊢
      apply UInt8.eq_of_toBitVec_eq
      rcases oldOut.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, _, _, wb4⟩
      · unfold Musl.Stdio.pending at hi1; rw [hb0, hp0] at hi1; simp at hi1
      · have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
        have hCap : FileKind.stdout.capacity = 1024 := rfl
        rw [hBuf] at wb1; rw [hBuf, hCap] at wb4
        have hULim : 0x417c08 + 1024 ≤ Memory.userLimit := by decide
        unfold Musl.Stdio.pending at hi1
        have aEq := toNat_add_ofNat (a := field m stdout 56 64) (n := Musl.Stdio.pending m stdout) (by unfold Musl.Stdio.pending; omega) hi1
        have hBufEnd : 0x417c08 + 1024 ≤ 0x419000 := by decide
        exact loadLo _ _ (by change _ + 1 ≤ _; omega)
  exact ⟨p', stdio', inputOf input, spentEq, loadLo, quiet⟩

private theorem afterStdoutFlags_pp {l entry H m remaining}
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
      rw [show Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 by
        rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega]
      exact p.window.at_ (by decide : 2185 ≤ 32712)
    have hSub : Within (stdout, 4) (stdout, Musl.Stdio.fileBytes) := by unfold Within; decide
    have hOutHi : stdout.toNat + 4 ≤ 0x419000 := by decide
    exact ⟨.inr (.inl hSub), .inr (.inr (.inl hSub)), by unfold NumDisjoint; decide, .inr (by dsimp only; omega)⟩
  obtain ⟨_, eq⟩ := fr.eq
  have spEq : (memStore m stdout val).currentSpace? = m.currentSpace? := by rw [eq]; rfl
  have pipesEq : (memStore m stdout val).pipes = m.pipes := by rw [eq]
  have pf' : PipeFrame l { l.initial with external := memStore m stdout val } := by
    rw [eq]; exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have errEq : Musl.Stdio.pending (memStore m stdout val) stderr = Musl.Stdio.pending m stderr := by
    have k (off : Nat) (ho : off = 40 ∨ off = 56) : field (memStore m stdout val) stderr off 64 = field m stderr off 64 := by
      have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by rcases ho with rfl | rfl <;> decide
      apply fr.load hLo; intro w hw; obtain rfl := List.mem_singleton.mp hw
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
    refine ⟨xs, ⟨by change (field _ stdin 16 64).toNat = (field _ stdin 8 64).toNat + xs.length; rw [h8, h16]; exact bytes.extent,
      fun ne => by change Readable _ (field _ stdin 8 64) xs.length; rw [h8]; exact fr.readable (bytes.readable ne),
      fun i hi => by
        change memLoad _ (field _ stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
        have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := bytes.extent
        have hlt : (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat := by omega
        have hB := ChatPersistent.stdinLiveByteBound inRep hlt
        have hEq : memLoad (memStore m stdout val) (field m stdin 8 64 + BitVec.ofNat 64 i) 8 =
            memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 := by
          apply fr.load (Nat.le_trans hB (by decide))
          intro w hw; obtain rfl := List.mem_singleton.mp hw
          rcases inRep.readBounds with ⟨z0, z1⟩ | ⟨r1, _, r3⟩
          · rw [z0, z1] at hlt; simp at hlt
          · have rd := bytes.readable (by intro e; simp [e] at hi)
            have aEq : (field m stdin 8 64 + BitVec.ofNat 64 i).toNat = (field m stdin 8 64).toNat + i :=
              toNat_add_ofNat rd.1 hi
            have hBufEq : (FileKind.buffer stdin .stdin).toNat = 0x4177e8 := by unfold FileKind.buffer; decide
            have hCapEq : FileKind.stdin.capacity = 1024 := rfl
            rw [hBufEq] at r1; rw [hBufEq, hCapEq] at r3
            have hSep : stdout.toNat + 4 ≤ 0x4177e8 := by decide
            exact p.window.injective.apart (Nat.le_trans hB (by decide)) (by decide) (.inr (by dsimp only; omega))
        exact hEq.trans (bytes.bytes i hi)⟩,
      by simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq] using queue⟩
  have stdin' : StdinWindow l { l.initial with external := memStore m stdout val } := by
    obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, inputOf hn⟩
  have stdio' := stdioInv_of_stdout_update stdio p spEq pf' outRep' stdin' (by rw [spentEq]; exact stdio.budget)
    (fun w hw => (hW w hw).1) fr.bytes
  have p' := p.afterLocalWrites fr (fun w hw => (hW w hw).2.1) (fun w hw => (hW w hw).2.2.1) (fun w hw => (hW w hw).2.2.2)
  have above : ∀ x : Ptr, 0x419000 ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte (memStore m stdout val) x = memByte m x := by
    intro x hge hlt; apply fr.bytes x hlt
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    have hOutHi : stdout.toNat + 4 ≤ 0x419000 := by decide
    exact p.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
  exact ⟨p', stdio', inputOf input, spentEq, above⟩

private theorem afterTowriteWin_pp {l entry H m remaining}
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
  have tw := Towrite.enabledRep acc rep
  have hPend0 : Musl.Stdio.pending m stdout = 0 := by
    rcases rep.writeBounds with ⟨hb0, hp0, _⟩ | ⟨wb1, wb2, wb3, _⟩
    · unfold Musl.Stdio.pending; rw [hb0, hp0]; simp
    · rw [hZero] at wb3
      have hBuf : (FileKind.buffer stdout .stdout).toNat = 0x417c08 := by unfold FileKind.buffer; decide
      have hZ0 : (0 : BitVec 64).toNat = 0 := rfl
      rw [hBuf] at wb1; omega
  have flagEq : memLoad (Towrite.win m stdout) stdout 32 = memLoad m stdout 32 := by
    apply fr.load (by simpa only [BitVec.add_zero] using (acc.readAt 0 4 (by decide) (by decide)).1)
    intro w hw
    simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · have h := acc.apartAt 0 4 136 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
    · have h := acc.apartAt 0 4 8 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
    · have h := acc.apartAt 0 4 56 8 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
    · have h := acc.apartAt 0 4 32 16 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)); rw [BitVec.add_zero] at h; exact h
  have hW : ∀ w ∈ Towrite.writes stdout, StdoutWriteRange w ∧ ChatLocalWrite entry w ∧
      NumDisjoint (stdin, Musl.Stdio.fileBytes) w ∧ NumDisjoint (Alloc.sp (chatCaller entry) + 1167, 1) w ∧
      w.1.toNat + w.2 ≤ 0x419000 := by
    intro w hw
    have hLow := p.window.low; have hSb := p.layout.stackBase
    have sentNat : (Alloc.sp (chatCaller entry) + 1167).toNat = (mainBase entry + 968).toNat - 2185 := by
      rw [show Alloc.sp (chatCaller entry) + 1167 = (mainBase entry + 968) - BitVec.ofNat 64 2185 by
        rw [chatCaller_sp_eq]; generalize mainBase entry = x; bv_omega]
      exact p.window.at_ (by decide : 2185 ≤ 32712)
    have hSub : Within w (stdout, Musl.Stdio.fileBytes) := by
      simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> (unfold Within; decide)
    have hOutHi : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have hw2 := hSub.2; dsimp only at hw2
    exact ⟨.inr (.inl hSub), .inr (.inr (.inl hSub)),
      NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub (by unfold NumDisjoint; decide),
      .inr (by dsimp only; omega), by omega⟩
  obtain ⟨_, eq⟩ := fr.eq
  have spEq : (Towrite.win m stdout).currentSpace? = m.currentSpace? := by rw [eq]; rfl
  have pipesEq : (Towrite.win m stdout).pipes = m.pipes := by rw [eq]
  have pf' : PipeFrame l { l.initial with external := Towrite.win m stdout } := by
    rw [eq]; exact ⟨stdio.pipes.stdin, stdio.pipes.stdout, stdio.pipes.stderr, stdio.pipes.identities,
      stdio.pipes.source, stdio.pipes.closed, stdio.pipes.sink, stdio.pipes.reader⟩
  have errEq : Musl.Stdio.pending (Towrite.win m stdout) stderr = Musl.Stdio.pending m stderr := by
    have k (off : Nat) (ho : off = 40 ∨ off = 56) : field (Towrite.win m stdout) stderr off 64 = field m stderr off 64 := by
      have hLo : (stderr + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by rcases ho with rfl | rfl <;> decide
      apply fr.load hLo; intro w hw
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
    rw [pbEq, tw.2, hPend0, errEq]
  have inputOf {rem : List UInt8} (inp : PipeInputWindow l { l.initial with external := m } rem) :
      PipeInputWindow l { l.initial with external := Towrite.win m stdout } rem := by
    have inRep : FileRep m stdin .stdin := stdio.staticIn
    have kIn (off : Nat) (ho : off = 8 ∨ off = 16) : field (Towrite.win m stdout) stdin off 64 = field m stdin off 64 := by
      have hLo : (stdin + BitVec.ofNat 64 off).toNat + 8 ≤ Memory.userLimit := by rcases ho with rfl | rfl <;> decide
      apply fr.load hLo; intro w hw
      have hSub : Within w (stdout, Musl.Stdio.fileBytes) := by
        simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> (unfold Within; decide)
      exact p.window.injective.apart hLo (Nat.le_trans (hW w hw).2.2.2.2 (by decide))
        (NumDisjoint.within ⟨Nat.le_refl _, Nat.le_refl _⟩ hSub (by rcases ho with rfl | rfl <;> (unfold NumDisjoint; decide)))
    have h8 := kIn 8 (.inl rfl); have h16 := kIn 16 (.inr rfl)
    obtain ⟨xs, bytes, queue⟩ := inp
    refine ⟨xs, ⟨by change (field _ stdin 16 64).toNat = (field _ stdin 8 64).toNat + xs.length; rw [h8, h16]; exact bytes.extent,
      fun ne => by change Readable _ (field _ stdin 8 64) xs.length; rw [h8]; exact fr.readable (bytes.readable ne),
      fun i hi => by
        change memLoad _ (field _ stdin 8 64 + BitVec.ofNat 64 i) 8 = _; rw [h8]
        have hExt : (field m stdin 16 64).toNat = (field m stdin 8 64).toNat + xs.length := bytes.extent
        have hlt : (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat := by omega
        have hB := ChatPersistent.stdinLiveByteBound inRep hlt
        have hEq : memLoad (Towrite.win m stdout) (field m stdin 8 64 + BitVec.ofNat 64 i) 8 =
            memLoad m (field m stdin 8 64 + BitVec.ofNat 64 i) 8 := by
          apply fr.load (Nat.le_trans hB (by decide)); intro w hw
          have hSub : Within w (stdout, Musl.Stdio.fileBytes) := by
            simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
              List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> (unfold Within; decide)
          rcases inRep.readBounds with ⟨z0, z1⟩ | ⟨r1, _, r3⟩
          · rw [z0, z1] at hlt; simp at hlt
          · have rd := bytes.readable (by intro e; simp [e] at hi)
            have aEq : (field m stdin 8 64 + BitVec.ofNat 64 i).toNat = (field m stdin 8 64).toNat + i := toNat_add_ofNat rd.1 hi
            have hBufEq : (FileKind.buffer stdin .stdin).toNat = 0x4177e8 := by unfold FileKind.buffer; decide
            have hCapEq : FileKind.stdin.capacity = 1024 := rfl
            rw [hBufEq] at r1; rw [hBufEq, hCapEq] at r3
            have hSep : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x4177e8 := by decide
            have h2 := hSub.2; dsimp only at h2
            exact p.window.injective.apart (Nat.le_trans hB (by decide)) (Nat.le_trans (hW w hw).2.2.2.2 (by decide)) (.inr (by dsimp only; omega))
        exact hEq.trans (bytes.bytes i hi)⟩,
      by simpa only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipesEq] using queue⟩
  have stdin' : StdinWindow l { l.initial with external := Towrite.win m stdout } := by
    obtain ⟨n, hn⟩ := stdio.input; exact ⟨n, inputOf hn⟩
  have stdio' := stdioInv_of_stdout_update stdio p spEq pf' tw.1 stdin' (by rw [spentEq]; exact stdio.budget)
    (fun w hw => (hW w hw).1) fr.bytes
  have p' := p.afterLocalWrites fr (fun w hw => (hW w hw).2.1) (fun w hw => (hW w hw).2.2.1) (fun w hw => (hW w hw).2.2.2.1)
  have above : ∀ x : Ptr, 0x419000 ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte (Towrite.win m stdout) x = memByte m x := by
    intro x hge hlt; apply fr.bytes x hlt; intro w hw
    have hwLe : w.1.toNat + w.2 ≤ 0x419000 := (hW w hw).2.2.2.2
    exact p.window.injective.apart (by omega) (Nat.le_trans hwLe (by decide)) (.inr (by dsimp only; omega))
  exact ⟨p', stdio', inputOf input, spentEq, flagEq, above⟩

private theorem sbk_of_stackWrites_pp {l entry m m' W} (p : ChatPersistent l entry m)
    (fr : KeptBytes m m' W)
    (hW : ∀ w ∈ W, (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧
      w.1.toNat + w.2 ≤ (Alloc.sp (chatCaller entry) - 8).toNat) :
    StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) m m' ∧
    m'.currentSpace? = m.currentSpace? ∧ m'.fileSystem = m.fileSystem ∧
    m'.currentProcess? = m.currentProcess? := by
  have hLow := p.window.low; have hHi := p.window.high
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub_pp _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨_, eq⟩ := fr.eq
  exact ⟨StdoutBytesKept.of_bytes p fr.bytes (fun w hw => .inl (hW w hw)) (by omega),
    by rw [eq]; rfl, by rw [eq], by rw [eq]; rfl⟩

private def PieceCorePost (l : Launch) (entry : KernelState) (H : HeapState)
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
  k.fileSystem = startMem.fileSystem ∧
  TaskAlone k l.tid ∧
  k.currentProcess? = startMem.currentProcess?

private theorem literalSlots_pp {c : Call} {B : Ptr} {m : KernelData}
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
  have eq128 : memLoad m3 (B + 128#64) 32 = u32 (intMax - 0) := by
    have v1 : memLoad m1 (B + 128#64) 32 = u32 (intMax - 0) :=
      memLoad_memStore_kernel Img.code m _ (by decide) (by decide) _ (fr.writeAt 128 4 (by decide) (by decide))
    refine ((k2.trans k3).load (a := B + 128#64) (n := 32) (fr.readAt 128 4 (by decide) (by decide)).1 ?_).trans v1
    intro w hw; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    apply Apart.of_space' k1.space
    rcases hw with rfl | rfl
    · exact fr.apartAt 128 4 136 4 (by decide) (by decide) (by decide) (by decide) (.inl (by decide))
    · exact apSub 128 4 (by decide) (by decide)
  have eq136 : memLoad m3 (B + 136#64) 32 = u32 0 := by
    have v1 : memLoad m2 (B + 136#64) 32 = u32 0 :=
      memLoad_memStore_kernel Img.code m1 _ (by decide) (by decide) _ (k1.writable (fr.writeAt 136 4 (by decide) (by decide)))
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
    savedFrame_of_load_pp hSaved (fr.ofSpace frS.space) (fun off _ hhi =>
      keepSlot off hhi (.inr (by omega)) (.inr (by omega)))⟩

private theorem prefixSlots_pp {B : Ptr} {m : KernelData}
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

private theorem payloadSlots_pp {c : Call} {B : Ptr} {m : KernelData}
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
    savedFrame_of_load_pp hSaved (fr.ofSpace frP.space) (fun off _ hhi => keepSlot off hhi (by omega))⟩

private theorem pieceW2Elem_pp {B ap p : Ptr} {base spN actN n : Nat}
    (hLow : 32712 ≤ base) (hSp : spN = base - 3352) (_hAct : actN = base - 4000)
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

private theorem pieceW2Facts_pp {B ap : Ptr} {base spN actN bSub8N : Nat}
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
    pieceW2Elem_pp (ap := ap) (p := B + BitVec.ofNat 64 off) (n := n) hLow hSp hAct hB hBLow (by rw [aOff]; omega) (by rw [aOff]; omega)
      (by rcases h144 with h1 | h2; exact .inl (by rw [aOff]; omega); exact .inr ⟨by rw [aOff]; omega, by rw [aOff]; omega⟩)
  have mkSub8 := pieceW2Elem_pp (ap := ap) (p := B - 8#64) (n := 8) hLow hSp hAct hB hBLow (by omega) (by omega) (.inl (by omega))
  have mkScan := pieceW2Elem_pp (ap := ap) (p := B - 48#64) (n := 48) hLow hSp hAct hB hBLow (by omega) (by omega) (.inl (by omega))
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

/-! ### `.piece` `EmitEntry` over `stdoutWriterChoiceFull` and `PieceSrcAway` -/

private theorem piecePayloadReadyFull {l entry H sp limit actual vf remaining ptr bs m2 w1}
    (p2 : ChatPersistent l entry m2)
    (stdio2 : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m2 })
    (input2 : PipeInputWindow l { l.initial with external := m2 } remaining)
    (curO2 : m2.current = some l.tid) (hAloneO2 : TaskAlone m2 l.tid) (spO2 : m2.currentSpace? = some sp)
    (hFs : word actual.args 53 = 0x418078) (hDf : (actual.args[22]'(by decide)).get 1 = 0)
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
    (o2ProcEq : m2.currentProcess? = actual.mem.currentProcess?)
    (hPtrCstr : CString actual.mem ptr bs)
    (hPtrAway : PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1))
    (hLen : bs.length ≤ limit) (hLim : limit ≤ 3072)
    (hBudget : Loop.pipeSpent l actual.mem + bs.length ≤ Spec.Llama2c.outMax) :
    DataReady (stdoutWriterChoiceFull l sp limit) m2 w1 (coreBase actual) (0x41309d#64 + 1#64 + 1#64) stdout ptr 0 (stringOutput bs)
      (EmitReady (stdoutWriterChoiceFull l sp limit) actual (coreBase actual) stdout bs.length
        (PieceCorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem)
        [] (0x41309d#64 + 1#64 + 1#64) 0 (Musl.Fmt.Print.Operand.str ptr bs).output.count) := by
  let B := coreBase actual
  have hLow := p2.window.low; have hHi := p2.window.high; have hSb := p2.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p2.window.at_ (by decide : 3352 ≤ 32712)
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub_pp _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p2.window.at_ (by decide : 3360 ≤ 32712)
  have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [hRsp]; exact p2.window.at_ (by decide : 4000 ≤ 32712)
  have bEq : B = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
    dsimp [B]; unfold coreBase; rw [hRsp]; exact bv_sub_sub_pp _ 4000 328
  have bNat : B.toNat = (mainBase entry + 968).toNat - 4328 := by
    rw [bEq]; exact p2.window.at_ (by decide : 4328 ≤ 32712)
  have bSub8 : B - 8#64 = (mainBase entry + 968) - BitVec.ofNat 64 4336 := by
    rw [bEq]; exact bv_sub_sub_pp _ 4328 8
  have bSub8Nat : (B - 8#64).toNat = (mainBase entry + 968).toNat - 4336 := by
    rw [bSub8]; exact p2.window.at_ (by decide : 4336 ≤ 32712)
  have fr2 : Musl.Fmt.Region m2 B 336 := by
    rw [bEq]; exact regionAt_of_window_pp p2.window (k := 4328) (n := 336) (by decide) (by decide)
  have cstrPtr2 : CString m2 ptr bs := cstring_of_sbk hPtrCstr hPtrAway o2Sbk o2SpEq
  have hChunk2 : Musl.Fmt.Print.chunk m2 ptr bs.length = bs := Musl.Fmt.Print.stringChunk cstrPtr2
  have hPayLen : (stringOutput bs).payload.length = bs.length := rfl
  have hULim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have hPtrLenAway : PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr bs.length := by
    simpa only [BitVec.add_zero] using hPtrAway.sub (off := 0) (k := bs.length) (by omega)
  have a136_2 := toNat_add_ofNat fr2.low (by decide : 136 < 336)
  have hPayIn : PayloadInput m2 B stdout ptr (stringOutput bs) := by
    have outRep2 : FileRep m2 stdout .stdout := stdio2.staticOut
    refine ⟨fr2, by rw [bSub8]; exact p2.window.writeAt (k := 4336) (n := 8) (by decide) (by decide),
      o2File, outRep2.readable.sub (Nat.le_refl _) (by decide), clear8_of_32_pp hClearO2,
      hChunk2, Nat.le_trans hPtrLenAway.1 hULim, ?_⟩
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact p2.window.injective.apart (Nat.le_trans hPtrLenAway.1 hULim) (by dsimp only; rw [a136_2]; omega)
        (hPtrLenAway.disj_of_stdoutWrite (.inl ⟨by dsimp only; rw [a136_2]; omega, by dsimp only; rw [a136_2]; omega⟩))
    · exact p2.window.injective.apart (Nat.le_trans hPtrLenAway.1 hULim) (by dsimp only; omega)
        (hPtrLenAway.disj_of_stdoutWrite (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))
  refine ⟨hPayIn, ?_⟩
  intro d3 site3
  have hSub8_2 : Apart m2 B 336 (B - 8#64) 8 :=
    p2.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  obtain ⟨hPayFoot, d3Count, d3File, d3Saved⟩ := payloadSlots_pp fr2 hSub8_2 o2Saved o2File
  rw [← site3.memory] at hPayFoot d3Count d3File d3Saved
  obtain ⟨pD3, stdioD3, inputD3, spentD3, _, quietD3⟩ :=
    afterStackLocalWrites_pp p2 stdio2 input2 hPayFoot (by
      intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨by dsimp only; rw [a136_2]; omega, by dsimp only; rw [a136_2]; omega⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
  have curD3 : d3.mem.current = some l.tid := by obtain ⟨_, eq⟩ := hPayFoot.eq; rw [eq]; exact curO2
  have spD3 : d3.mem.currentSpace? = some sp := by obtain ⟨_, eq⟩ := hPayFoot.eq; rw [eq]; exact spO2
  have d3Ret : d3.Returnable :=
    ⟨by rw [site3.sp, bSub8]; exact pD3.window.readAt (k := 4336) (n := 8) (by decide) (by decide),
     by change d3.ret.toNat < Memory.userLimit; rw [site3.ret]; decide⟩
  have d3Fs : word d3.args 53 = 0x418078 := (congrArg Prod.fst (site3.ctrl.trans orig1.ctrl)).trans hFs
  have d3Df : (d3.args[22]'(by decide)).get 1 = 0 := (congrArg (Value.get 1) (site3.df.trans orig1.df)).trans hDf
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
    exact hPayFoot.readable (cstrPtr2.2.1.sub (Nat.le_refl _) (by omega))
  apply stdoutFwritexUseFull pD3 stdioD3 inputD3 curD3 spD3 site3.file site3.length
    (by unfold Fwritex.src; rw [site3.source]; exact site3.bytes)
    hLen hLim d3Fs d3Df d3Ret
    (off := 4336) (by decide) (by decide) (site3.sp.trans bSub8)
    d3SrcRd (by unfold Fwritex.src; rw [site3.source]; exact hPtrLenAway.mono_rsp (by rw [site3.sp, bSub8Nat]; omega))
    (by rw [spentD3, hPayLen]; omega) quietD3
  intro o3 post3 hAl3 hProc3
  have hAloneD3 : TaskAlone d3.mem l.tid := by
    obtain ⟨_, eq⟩ := hPayFoot.eq; intro u' tk' hu'; rw [eq] at hu'; exact hAloneO2 u' tk' hu'
  obtain ⟨p3, stdio3, input3, spent3, above3, cur3, sp3, _, sbk3, fs3⟩ := post3
  obtain ⟨sbkD3, spD3_, fsD3_, procD3_⟩ := sbk_of_stackWrites_pp p2 hPayFoot (by
    intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by dsimp only; rw [a136_2]; omega, by dsimp only; rw [a136_2]; omega⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩)
  have hAboveB3 : ∀ x : Ptr, B.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
      memByte o3.store x = memByte d3.mem x :=
    fun x hge hlt => above3 x (by rw [site3.sp, bSub8Nat]; omega) hlt
  have fr3 : Musl.Fmt.Region o3.store B 336 := by
    rw [bEq]; exact regionAt_of_window_pp p3.window (k := 4328) (n := 336) (by decide) (by decide)
  have o3LoadB (off bits : Nat) (hlo : off < 336) (hhi : off + bits / 8 ≤ 336) :
      memLoad o3.store (B + BitVec.ofNat 64 off) bits = memLoad d3.mem (B + BitVec.ofNat 64 off) bits := by
    have aOff := toNat_add_ofNat fr3.low hlo
    exact load_from_above_pp hAboveB3 (by rw [aOff]; omega) (by rw [aOff]; omega)
  have o3Saved : Musl.Fmt.Print.SavedFrame actual B o3.store :=
    savedFrame_of_load_pp d3Saved fr3 (fun off _ hhi => o3LoadB off 64 (by omega) (by omega))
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
     cur3.trans curD3, sp3.trans (spD3_.trans o2SpEq), fs3.trans (fsD3_.trans o2FsEq),
     hAl3 hAloneD3, hProc3.trans (procD3_.trans o2ProcEq)⟩⟩

private theorem pieceDirectiveReadyFull {l entry H sp limit actual vf pCall remaining ptr bs m1 w1}
    (p1 : ChatPersistent l entry m1)
    (stdio1 : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := m1 })
    (input1 : PipeInputWindow l { l.initial with external := m1 } remaining)
    (curO1 : m1.current = some l.tid) (hAloneO1 : TaskAlone m1 l.tid) (spO1 : m1.currentSpace? = some sp)
    (hFs : word actual.args 53 = 0x418078) (hDf : (actual.args[22]'(by decide)).get 1 = 0)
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
    (o1ProcEq : m1.currentProcess? = actual.mem.currentProcess?)
    (hGp : memLoad actual.mem (Vfprintf.copy vf) 32 = 8)
    (hBase : memLoad actual.mem (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall)
    (hSlotPtr : memLoad actual.mem (Print.saveArea pCall + 8) 64 = ptr)
    (hPtrNe0 : ptr ≠ 0)
    (hPtrCstr : CString actual.mem ptr bs)
    (hPtrAway : PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1))
    (hLen : bs.length ≤ limit) (hLim : limit ≤ 3072)
    (hBudget : Loop.pipeSpent l actual.mem + bs.length ≤ Spec.Llama2c.outMax) :
    OperandReady (stdoutWriterChoiceFull l sp limit) w1 m1 (coreBase actual) 0x41309d stdout 0
      (EmitReady (stdoutWriterChoiceFull l sp limit) actual (coreBase actual) stdout bs.length
        (PieceCorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem)
        [] (0x41309d#64 + 1#64 + 1#64) 0 (Musl.Fmt.Print.Operand.str ptr bs).output.count)
      (.str ptr bs) := by
  let B := coreBase actual
  have hLow := p1.window.low; have hHi := p1.window.high; have hSb := p1.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p1.window.at_ (by decide : 3352 ≤ 32712)
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub_pp _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p1.window.at_ (by decide : 3360 ≤ 32712)
  have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [hRsp]; exact p1.window.at_ (by decide : 4000 ≤ 32712)
  have bEq : B = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
    dsimp [B]; unfold coreBase; rw [hRsp]; exact bv_sub_sub_pp _ 4000 328
  have bNat : B.toNat = (mainBase entry + 968).toNat - 4328 := by
    rw [bEq]; exact p1.window.at_ (by decide : 4328 ≤ 32712)
  have bSub8 : B - 8#64 = (mainBase entry + 968) - BitVec.ofNat 64 4336 := by
    rw [bEq]; exact bv_sub_sub_pp _ 4328 8
  have bSub8Nat : (B - 8#64).toNat = (mainBase entry + 968).toNat - 4336 := by
    rw [bSub8]; exact p1.window.at_ (by decide : 4336 ≤ 32712)
  have scanEq : (scanScratch B).1 = (mainBase entry + 968) - BitVec.ofNat 64 4376 := by
    unfold scanScratch; rw [bEq]; exact bv_sub_sub_pp _ 4328 48
  have scanNat : (scanScratch B).1.toNat = (mainBase entry + 968).toNat - 4376 := by
    rw [scanEq]; exact p1.window.at_ (by decide : 4376 ≤ 32712)
  have scanNat' : (B - 48#64).toNat = (mainBase entry + 968).toNat - 4376 := scanNat
  have apEq : Vfprintf.copy vf = (mainBase entry + 968) - BitVec.ofNat 64 3952 := by
    unfold Vfprintf.copy Vfprintf.base; rw [hVfRsp]
    change (mainBase entry + 968) - BitVec.ofNat 64 3584 - BitVec.ofNat 64 408 + BitVec.ofNat 64 40 = _
    rw [bv_sub_sub_pp]; exact bv_sub_add_pp _ 3992 40 (by decide)
  have apNat : (Vfprintf.copy vf).toNat = (mainBase entry + 968).toNat - 3952 := by
    rw [apEq]; exact p1.window.at_ (by decide : 3952 ≤ 32712)
  have saEq : Print.saveArea pCall = (mainBase entry + 968) - BitVec.ofNat 64 3544 := by
    change pCall.rsp - BitVec.ofNat 64 (8 * 23) = _
    rw [hPRsp]; exact bv_sub_sub_pp _ 3360 184
  have sa8Eq : Print.saveArea pCall + u64 (8 * (1 : Fin 6).val) = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
    rw [saEq]; exact bv_sub_add_pp _ 3544 8 (by decide)
  have sa8Nat : (Print.saveArea pCall + u64 (8 * (1 : Fin 6).val)).toNat = (mainBase entry + 968).toNat - 3536 := by
    rw [sa8Eq]; exact p1.window.at_ (by decide : 3536 ≤ 32712)
  have fr1 : Musl.Fmt.Region m1 B 336 := by
    rw [bEq]; exact regionAt_of_window_pp p1.window (k := 4328) (n := 336) (by decide) (by decide)
  have o1Gp : memLoad m1 (Vfprintf.copy vf) 32 = 8 :=
    (load_from_above_pp hAboveAct1 (by omega) (by omega)).trans hGp
  have o1Base : memLoad m1 (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall := by
    have a16 : (Vfprintf.copy vf + 16).toNat = (Vfprintf.copy vf).toNat + 16 :=
      toNat_add_ofNat (by omega : (Vfprintf.copy vf).toNat + 24 ≤ Memory.userLimit) (by decide : 16 < 24)
    exact (load_from_above_pp hAboveAct1 (by change _ + 8 ≤ _; rw [a16]; omega) (by rw [a16]; omega)).trans hBase
  have o1SlotPtr : memLoad m1 (Print.saveArea pCall + u64 (8 * (1 : Fin 6).val)) 64 = ptr := by
    have hEq8 : Print.saveArea pCall + u64 (8 * (1 : Fin 6).val) = Print.saveArea pCall + 8 := rfl
    rw [hEq8]
    have sa8N : (Print.saveArea pCall + 8).toNat = (mainBase entry + 968).toNat - 3536 := by
      rw [← hEq8]; exact sa8Nat
    exact (load_from_above_pp hAboveAct1 (by change _ + 8 ≤ _; rw [sa8N]; omega) (by rw [sa8N]; omega)).trans hSlotPtr
  have cstrPtr1 : CString m1 ptr bs := cstring_of_sbk hPtrCstr hPtrAway o1Sbk o1SpEq
  have hULim : AddressSpace.userAddressLimit ≤ Memory.userLimit := by decide
  have hStrArgIn : StringArgInput m1 B 0x41309d stdout (Vfprintf.copy vf) (Print.saveArea pCall) ptr (1 : Fin 6) bs 0 := by
    have outRep1 : FileRep m1 stdout .stdout := stdio1.staticOut
    have tbl1 := pointerTableLoads_pp p1.rodata
    have cstrFmt1 := pieceFormatCString p1.rodata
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
      ⟨fr1, by rw [bSub8]; exact regionAt_of_window_pp p1.window (k := 4336) (n := 8) (by decide) (by decide),
        p1.window.injective.apart hBHi (by omega) (.inr (by dsimp only; omega)),
        p1.window.injective.apart hBHi (by omega) (.inl (by dsimp only; omega)),
        cstrFmt1.2.1.sub (by decide) (by decide +kernel), hLetterVal,
        hAwArg (by decide), o1File, by decide, outRep1.readable.sub (Nat.le_refl _) (by decide),
        clear8_of_32_pp hClearO1, hAwArg (by decide), o1Va,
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
        hAwPars (by decide), tbl1.2.2.2.2.1, tbl1.2.2.2.2.2, hAwArg (by decide)⟩
    have hStrGeo : StringGeometry m1 B ptr bs :=
      ⟨by rw [scanEq]; exact regionAt_of_window_pp p1.window (k := 4376) (n := 48) (by decide) (by decide),
        fr1, p1.window.injective.apart hBHi (by omega) (.inr (by dsimp only; omega)),
        hPtrNe0, cstrPtr1, by unfold intMax; omega,
        p1.window.injective.apart (Nat.le_trans hPtrAway.1 hULim) (by omega)
          (hPtrAway.disj_of_stdoutWrite (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)),
        p1.window.injective.apart (Nat.le_trans hPtrAway.1 hULim) (by omega)
          (hPtrAway.disj_of_stdoutWrite (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))⟩
    have hPtrAwArg : Musl.Fmt.Print.Away m1 ptr (bs.length + 1) (argumentWrites B (Vfprintf.copy vf)) := by
      intro w hw
      simp only [argumentWrites, parserWrites, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact p1.window.injective.apart (Nat.le_trans hPtrAway.1 hULim) (by dsimp only; omega)
          (hPtrAway.disj_of_stdoutWrite (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))
      · exact p1.window.injective.apart (Nat.le_trans hPtrAway.1 hULim) (by dsimp only; omega)
          (hPtrAway.disj_of_stdoutWrite (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))
      · exact p1.window.injective.apart (Nat.le_trans hPtrAway.1 hULim) (by dsimp only; omega)
          (hPtrAway.disj_of_stdoutWrite (.inl ⟨by dsimp only; omega, by dsimp only; omega⟩))
    have hOut1 : stdout.toNat + 1 ≤ 0x419000 := by decide
    refine ⟨hParser, o1SlotPtr, hStrGeo, hPtrAwArg,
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
  obtain ⟨hPrefFoot, d2_56, d2_96, d2_128, d2_136⟩ := prefixSlots_pp midFr hSub8Mid bs.length hPrecMid
  have hS2Mem : d2.mem = Musl.Fmt.Print.prefixLink mid B 0 bs.length := site2.memory
  rw [← hS2Mem] at hPrefFoot d2_56 d2_96 d2_128 d2_136
  let W2 := ([(B + 112#64, 4), (B + 96#64, 4), (B + 136#64, 4), (B + 112#64, 8), (B - 8#64, 8),
    (Vfprintf.copy vf, 4), (B + 192#64, 8), (B + 112#64, 4)] ++ stringChanges B) ++
    [(B + 56#64, 4), (B + 96#64, 4), (B + 128#64, 8), (B - 8#64, 8)]
  have hFr2 : KeptBytes m1 d2.mem W2 := (hDispFoot.trans hStrCh).trans hPrefFoot
  have hW2Facts := pieceW2Facts_pp hLow hHi hSb spNat actNat bNat rfl bSub8Nat scanNat apNat fr1.low
  obtain ⟨pD2, stdioD2, inputD2, spentD2, loadLoD2, quietD2⟩ :=
    afterStackLocalWrites_pp p1 stdio1 input1 hFr2 (fun w hw => (hW2Facts w hw).1)
  have curD2 : d2.mem.current = some l.tid := by obtain ⟨_, eq⟩ := hFr2.eq; rw [eq]; exact curO1
  have spD2 : d2.mem.currentSpace? = some sp := by obtain ⟨_, eq⟩ := hFr2.eq; rw [eq]; exact spO1
  have d2Ret : d2.Returnable :=
    ⟨by rw [site2.sp, bSub8]; exact pD2.window.readAt (k := 4336) (n := 8) (by decide) (by decide),
     by change d2.ret.toNat < Memory.userLimit; rw [site2.ret]; decide⟩
  have d2Fs : word d2.args 53 = 0x418078 := (congrArg Prod.fst (site2.ctrl.trans orig1.ctrl)).trans hFs
  have d2Df : (d2.args[22]'(by decide)).get 1 = 0 := (congrArg (Value.get 1) (site2.df.trans orig1.df)).trans hDf
  have d2File : memLoad d2.mem (B + 144#64) 64 = stdout := by
    have a144 := toNat_add_ofNat fr1.low (by decide : 144 < 336)
    refine (hFr2.load (a := B + 144#64) (n := 64) (by rw [a144]; omega) ?_).trans o1File
    intro w hw; exact p1.window.injective.apart (by rw [a144]; omega) (by have := (hW2Facts w hw).1; omega) (hW2Facts w hw).2.2.1
  have d2Saved : Musl.Fmt.Print.SavedFrame actual B d2.mem := by
    apply savedFrame_of_load_pp o1Saved (fr1.ofSpace hFr2.space)
    intro off hlo hhi
    have aOff := toNat_add_ofNat fr1.low (by omega : off < 336)
    apply hFr2.load (a := B + BitVec.ofNat 64 off) (n := 64) (by rw [aOff]; omega)
    intro w hw; exact p1.window.injective.apart (by rw [aOff]; omega) (by have := (hW2Facts w hw).1; omega) ((hW2Facts w hw).2.2.2 off hlo hhi)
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
  apply stdoutFwritexUseFull pD2 stdioD2 inputD2 curD2 spD2 site2.file site2.length
    (by unfold Fwritex.src; rw [site2.source]; exact site2.bytes)
    (Nat.zero_le _) hLim d2Fs d2Df d2Ret
    (off := 4336) (by decide) (by decide) (site2.sp.trans bSub8)
    (by unfold Fwritex.src; rw [site2.source]; exact ⟨by simp [stringOutput]; decide, fun _ h => by simp [stringOutput] at h⟩)
    (PieceSrcAway.of_rodata pD2 (by unfold Fwritex.src; rw [site2.source]; simp [stringOutput]))
    (by rw [spentD2]; simp [stringOutput]; omega) quietD2
  intro o2 post2 hAl2 hProc2
  have hAloneD2 : TaskAlone d2.mem l.tid := by
    obtain ⟨_, eq⟩ := hFr2.eq; intro u' tk' hu'; rw [eq] at hu'; exact hAloneO1 u' tk' hu'
  obtain ⟨p2, stdio2, input2, spent2, above2, cur2, sp2, flag2, sbk2, fs2⟩ := post2
  obtain ⟨sbkD2, spD2_, fsD2_, procD2_⟩ := sbk_of_stackWrites_pp p1 hFr2 (by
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
    rw [bEq]; exact regionAt_of_window_pp p2.window (k := 4328) (n := 336) (by decide) (by decide)
  have o2LoadB (off bits : Nat) (hlo : off < 336) (hhi : off + bits / 8 ≤ 336) :
      memLoad o2.store (B + BitVec.ofNat 64 off) bits = memLoad d2.mem (B + BitVec.ofNat 64 off) bits := by
    have aOff := toNat_add_ofNat fr2.low hlo
    exact load_from_above_pp hAboveB2 (by rw [aOff]; omega) (by rw [aOff]; omega)
  have o2File : memLoad o2.store (B + 144#64) 64 = stdout := (o2LoadB 144 64 (by decide) (by decide)).trans d2File
  have o2Saved : Musl.Fmt.Print.SavedFrame actual B o2.store :=
    savedFrame_of_load_pp d2Saved fr2 (fun off _ hhi => o2LoadB off 64 (by omega) (by omega))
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
  exact piecePayloadReadyFull p2 stdio2 input2 curO2 (hAl2 hAloneD2) spO2 hFs hDf orig1 hRsp hClearO2 o2File o2Saved o2Spent o2AboveAct
    ((o1Sbk.trans sbkD2).trans (sbk2.mono (by rw [site2.sp, bSub8Nat]; omega)))
    (sp2.trans (spD2_.trans o1SpEq)) (fs2.trans (fsD2_.trans o1FsEq))
    (hProc2.trans (procD2_.trans o1ProcEq))
    hPtrCstr hPtrAway hLen hLim hBudget

private theorem pieceEmitEntryFull {l entry H sp limit actual vf pCall remaining ptr bs}
    (p : ChatPersistent l entry actual.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := actual.mem })
    (input : PipeInputWindow l { l.initial with external := actual.mem } remaining)
    (cur : actual.mem.current = some l.tid) (hAlone : TaskAlone actual.mem l.tid) (hSp : actual.mem.currentSpace? = some sp)
    (hFile : word actual.args 7 = stdout) (hFmt : word actual.args 6 = 0x41309d)
    (hVaArg : word actual.args 2 = Vfprintf.copy vf)
    (hFs : word actual.args 53 = 0x418078) (hDf : (actual.args[22]'(by decide)).get 1 = 0)
    (hRet : actual.Returnable) (hClear : memLoad actual.mem stdout 32 &&& 32#32 = 0)
    (hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584)
    (hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (hRsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000)
    (hGp : memLoad actual.mem (Vfprintf.copy vf) 32 = 8)
    (hBase : memLoad actual.mem (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall)
    (hSlotPtr : memLoad actual.mem (Print.saveArea pCall + 8) 64 = ptr)
    (hPtrNe0 : ptr ≠ 0)
    (hPtrCstr : CString actual.mem ptr bs)
    (hPtrAway : PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1))
    (hLen : bs.length ≤ limit) (hLim : limit ≤ 3072)
    (hBudget : Loop.pipeSpent l actual.mem + bs.length ≤ Spec.Llama2c.outMax) :
    EmitEntry .piece
      ⟨actual, [.str ptr bs], [.arg (.str ptr bs)],
        PieceCorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem,
        stdoutWriterChoiceFull l sp limit⟩ := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub_pp _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have actNat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by
    rw [hRsp]; exact p.window.at_ (by decide : 4000 ≤ 32712)
  have bEq : coreBase actual = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by
    unfold coreBase; rw [hRsp]; exact bv_sub_sub_pp _ 4000 328
  have bNat : (coreBase actual).toNat = (mainBase entry + 968).toNat - 4328 := by
    rw [bEq]; exact p.window.at_ (by decide : 4328 ≤ 32712)
  have bSub8 : coreBase actual - 8#64 = (mainBase entry + 968) - BitVec.ofNat 64 4336 := by
    rw [bEq]; exact bv_sub_sub_pp _ 4328 8
  have bSub8Nat : (coreBase actual - 8#64).toNat = (mainBase entry + 968).toNat - 4336 := by
    rw [bSub8]; exact p.window.at_ (by decide : 4336 ≤ 32712)
  have hTotalEq : (EmitContext.bytes (s := formatterSink l) (writer := Fwritex.stdoutWriterSpecFull)
      ⟨actual, [.str ptr bs], [.arg (.str ptr bs)],
        PieceCorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem,
        stdoutWriterChoiceFull l sp limit⟩ .piece).length = bs.length := by
    simp [EmitContext.bytes, EmitContext.values, Musl.Fmt.renderTemplate, Musl.Fmt.Print.Operand.value, Musl.Fmt.ArgVal.render]
  have hBind : Musl.Fmt.Print.Binds (Musl.Fmt.Print.segments .piece) [.str ptr bs] [.arg (.str ptr bs)] :=
    .arg (.str ptr bs) .nil
  have hRoom : Musl.Fmt.Region actual.mem (coreBase actual) 336 := by
    rw [bEq]; exact regionAt_of_window_pp p.window (k := 4328) (n := 336) (by decide) (by decide)
  refine ⟨rfl, hBind, hRet, hRoom, ?_⟩
  intro m0 hSaved0 hKept0 hFileSlot0 hVaSlot0
  obtain ⟨p0, stdio0, input0, spent0, loadLo0, quiet0⟩ :=
    afterStackLocalWrites_pp p stdio input hKept0 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  have hClear0 : memLoad m0 stdout 32 &&& 32#32 = 0 := by rw [loadLo0 _ _ (by decide)]; exact hClear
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
      rw [bEq]; exact regionAt_of_window_pp p0.window (k := 4328) (n := 336) (by decide) (by decide)
    have hPush0 : Writable Img.code m0 (coreBase actual - 8#64) 8 := by
      rw [bSub8]; exact p0.window.writeAt (k := 4336) (n := 8) (by decide) (by decide)
    have hOut1 : stdout.toNat + 1 ≤ 0x419000 := by decide
    have hAddr1 : ((0x41309d : BitVec 64) + u64 ([] : List UInt8).length + 1#64) = (0x41309d : BitVec 64) + BitVec.ofNat 64 1 := by decide
    refine ⟨hReg0, hPush0, hCstr, fun w _ _ h => by simp at h, by decide +kernel, by simp,
      .inr ⟨by decide +kernel, by rw [hAddr1]; exact hCstr.2.1.sub (by decide) (by decide +kernel), ?_⟩,
      hFileSlot0.trans hFile, by decide, outRep0.readable.sub (Nat.le_refl _) (by decide),
      clear8_of_32_pp hClear0, p0.window.injective.apart (by decide) hBHi (.inl (by dsimp only; omega))⟩
    have b1 := hCstr.2.2 1 (by decide +kernel)
    have hVal : (PrintTemplate.piece.bytes ++ [0])[1]'(by decide +kernel) = 115 := by decide +kernel
    rw [hAddr1, b1, hVal]; decide
  refine ⟨by change SuccessfulBytes (formatterSink l) (word actual.args 7) [] actual.mem m0; rw [hFile]; exact quiet0, ?_⟩
  change EmitReady (stdoutWriterChoiceFull l sp limit) actual (coreBase actual) (word actual.args 7)
    _ _ [.arg (.str ptr bs)] (word actual.args 6) 0 0 m0
  rw [hFile, hFmt, hTotalEq]
  refine ⟨hLitIn0, by unfold intMax; decide, ?_⟩
  intro v0 orig0 _ d1 site1
  obtain ⟨pD1, stdioD1, inputD1, spentD1, loadLoD1, quietD1⟩ :=
    afterStackLocalWrites_pp p0 stdio0 input0 site1.footprint (by
      intro w hw; simp only [parserWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> (dsimp only; omega))
  have curD1 : d1.mem.current = some l.tid := by obtain ⟨_, e0⟩ := hKept0.eq; obtain ⟨_, e1⟩ := site1.footprint.eq; rw [e1, e0]; exact cur
  have spD1 : d1.mem.currentSpace? = some sp := by obtain ⟨_, e0⟩ := hKept0.eq; obtain ⟨_, e1⟩ := site1.footprint.eq; rw [e1, e0]; exact hSp
  have d1Ret : d1.Returnable :=
    ⟨by rw [site1.sp, bSub8]; exact pD1.window.readAt (k := 4336) (n := 8) (by decide) (by decide),
     by change d1.ret.toNat < Memory.userLimit; rw [site1.link]; decide⟩
  have d1Fs : word d1.args 53 = 0x418078 := (congrArg Prod.fst (site1.ctrl.trans orig0.ctrl)).trans hFs
  have d1Df : (d1.args[22]'(by decide)).get 1 = 0 := (congrArg (Value.get 1) (site1.df.trans orig0.df)).trans hDf
  have hSub8_0 : Apart m0 (coreBase actual) 336 (coreBase actual - 8#64) 8 :=
    p0.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
  obtain ⟨_, d1_128, d1_136, d1_144, d1_120, d1Saved⟩ :=
    literalSlots_pp hLitIn0.region hSub8_0 hSaved0 (hFileSlot0.trans hFile) (hVaSlot0.trans hVaArg)
  rw [← site1.memory] at d1_128 d1_136 d1_144 d1_120 d1Saved
  apply stdoutFwritexUseFull pD1 stdioD1 inputD1 curD1 spD1 site1.file site1.length
    (by unfold Fwritex.src; rw [site1.source]; exact site1.bytes)
    (Nat.zero_le _) hLim d1Fs d1Df d1Ret
    (off := 4336) (by decide) (by decide) (site1.sp.trans bSub8)
    (by unfold Fwritex.src; rw [site1.source]; exact ⟨by decide, fun _ h => by simp at h⟩)
    (PieceSrcAway.of_rodata pD1 (by unfold Fwritex.src; rw [site1.source]; decide))
    (by rw [spentD1, spent0]; simp; omega) quietD1
  intro o1 post1 hAl1 hProc1
  have hAloneD1 : TaskAlone d1.mem l.tid := by
    obtain ⟨_, e0⟩ := hKept0.eq; obtain ⟨_, e1⟩ := site1.footprint.eq
    intro u' tk' hu'; rw [e1, e0] at hu'; exact hAlone u' tk' hu'
  obtain ⟨p1, stdio1, input1, spent1, above1, cur1, sp1, flag1, sbk1, fs1⟩ := post1
  obtain ⟨sbk0, sp0_, fs0_, proc0_⟩ := sbk_of_stackWrites_pp p hKept0 (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
  obtain ⟨sbkD1, spD1_, fsD1_, procD1_⟩ := sbk_of_stackWrites_pp p0 site1.footprint (by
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
    rw [bEq]; exact regionAt_of_window_pp p1.window (k := 4328) (n := 336) (by decide) (by decide)
  have o1LoadB (off bits : Nat) (hlo : off < 336) (hhi : off + bits / 8 ≤ 336) :
      memLoad o1.store (coreBase actual + BitVec.ofNat 64 off) bits =
      memLoad d1.mem (coreBase actual + BitVec.ofNat 64 off) bits := by
    have aOff := toNat_add_ofNat fr1.low hlo
    exact load_from_above_pp hAboveB1 (by rw [aOff]; omega) (by rw [aOff]; omega)
  have o1Spent : Loop.pipeSpent l o1.store ≤ Loop.pipeSpent l actual.mem := by
    have h0 : (Fwritex.count d1).toNat = 0 := by unfold Fwritex.count; rw [site1.length]; rfl
    rw [h0, spentD1, spent0, Nat.add_zero] at spent1; exact spent1
  have hClearO1 : memLoad o1.store stdout 32 &&& 32#32 = 0 := by
    rw [flag1 (by unfold Fwritex.count; rw [site1.length]; rfl), loadLoD1 _ _ (by decide)]; exact hClear0
  refine ⟨⟨fr1, (o1LoadB 136 32 (by decide) (by decide)).trans d1_136, by unfold intMax; decide⟩, ?_⟩
  intro w1 orig1 _
  exact pieceDirectiveReadyFull p1 stdio1 input1 (cur1.trans curD1) (hAl1 hAloneD1) (sp1.trans spD1) hFs hDf orig1
    hVfRsp hPRsp hRsp hClearO1
    ((o1LoadB 128 32 (by decide) (by decide)).trans d1_128)
    ((o1LoadB 144 64 (by decide) (by decide)).trans d1_144)
    ((o1LoadB 120 64 (by decide) (by decide)).trans d1_120)
    (savedFrame_of_load_pp d1Saved fr1 (fun off _ hhi => o1LoadB off 64 (by omega) (by omega)))
    o1Spent hAboveAct1
    ((sbk0.trans sbkD1).trans (sbk1.mono (by rw [site1.sp, bSub8Nat]; omega)))
    (sp1.trans (spD1_.trans sp0_)) (fs1.trans (fsD1_.trans fs0_))
    (hProc1.trans (procD1_.trans proc0_))
    hGp hBase hSlotPtr hPtrNe0 hPtrCstr hPtrAway hLen hLim hBudget

/-! ### `printf` → `vfprintf` dry-run and render-run helpers -/

private theorem mask_clear32_48_pp (x : BitVec 32) :
    (x &&& 0xffffffdf#32) &&& ~~~(48 : BitVec 32) = x &&& ~~~(48 : BitVec 32) := by
  rw [BitVec.and_assoc, show (0xffffffdf#32 &&& ~~~(48 : BitVec 32)) = ~~~(48 : BitVec 32) by decide]

private theorem mask_clear32_32_pp (x : BitVec 32) :
    (x &&& 0xffffffdf#32) &&& 32#32 = 0 := by
  rw [BitVec.and_assoc, show (0xffffffdf#32 &&& 32#32) = 0#32 by decide, BitVec.and_zero]; rfl

private theorem mask_or32_48_pp (x y : BitVec 32) :
    (x ||| (y &&& 32#32)) &&& ~~~(48 : BitVec 32) = x &&& ~~~(48 : BitVec 32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  have h0 : (32#32 : BitVec 32).getLsbD i = false ∨ (~~~(48 : BitVec 32)).getLsbD i = false := by
    revert i hi; decide
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> rcases h0 with h32 | h48 <;> simp_all

private theorem towrite_denied_false_pp (x : BitVec 32) (h : x &&& ~~~(48 : BitVec 32) = 5#32) :
    Towrite.denied x = false := by
  unfold Towrite.denied
  have hEq : x.setWidth 8 &&& 8#8 = 0#8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h3 := congrArg (fun v : BitVec 32 => v.getLsbD 3) h
    have hBit3 : x.getLsbD 3 = false := by
      simp only [BitVec.getLsbD_and] at h3; revert h3; cases x.getLsbD 3 <;> decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h3i : i = 3
    · subst h3i; rw [hBit3]; decide
    · have : (8#8 : BitVec 8).getLsbD i = false := by revert i hi h3i; decide
      simp [this]
  simp [hEq]

private theorem reachableTimersQuiet_pp {l entry k}
    (p : ChatPersistent l entry k) (cur : k.current = some l.tid) :
    ReachableTimersQuiet { l.initial with external := k } l.tid := by
  obtain ⟨_, hVT⟩ := p.timers
  intro fd f state deadline hDesc hTgt hArmed
  unfold LinuxUserPrelude.descriptorFile? at hDesc; dsimp only at hDesc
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
        rw [hDesc] at hQ; simp [isArmed, hTgt, hArmed, Option.filter] at hQ

private theorem printfDryRoom_pp {outer c : Call} {above : Nat} (child : Print.Child outer false c)
    (w : Llama2c.Calls.Window c.mem c.rsp 1984 (above + 320)) (hAlign : c.rsp.toNat % 16 = 8) :
    Vfprintf.DryRoom c := by
  have first : Vfprintf.types c = c.rsp - 344 := by unfold Vfprintf.types Vfprintf.base; bv_omega
  have second : Vfprintf.base c + 80 = c.rsp - 328 := by unfold Vfprintf.base; bv_omega
  have copyAt : Vfprintf.copy c = c.rsp - 368 := by unfold Vfprintf.copy Vfprintf.base; bv_omega
  have src : Vfprintf.source c = c.rsp + 16 := by
    rw [Vfprintf.source, child.varargs, child.stack]; change outer.rsp - 208 = outer.rsp - 224 + 16; bv_omega
  have sn : (Vfprintf.source c).toNat = c.rsp.toNat + 16 := by rw [src]; exact toNat_add_ofNat w.high (by omega : 16 < above + 320)
  have tail : (Vfprintf.source c + 16).toNat = c.rsp.toNat + 32 := by rw [src, BitVec.add_assoc]; exact toNat_add_ofNat w.high (by omega : 32 < above + 320)
  have headRead : Readable c.mem (Vfprintf.source c) 16 := w.read.sub (by rw [w.base, sn]; omega) (by rw [w.base, sn]; have := w.low; omega)
  have tailRead : Readable c.mem (Vfprintf.source c + 16) 8 := w.read.sub (by rw [w.base, tail]; omega) (by rw [w.base, tail]; have := w.low; omega)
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

/-! ### Main exported `printf("%s", piece)` admission theorem -/

set_option maxHeartbeats 1200000 in
/-- Admit any `printf("%s", ptr)` call (`bs.length ≤ 32`, with or without `'\n'`,
    from any `PieceSrcAway` location) under `piecePrintfSpec l first` with uniform
    concrete budget `≤ positionPrintBudget`. -/
theorem piecePrintfReady {l entry H} {pCall : Call} {remaining ptr bs}
    (hEntry : Print.Entry pCall)
    (hFmtArg : word pCall.args 7 = 0x41309d)
    (hPieceArg : word pCall.args 6 = ptr)
    (hFs : word pCall.args 53 = 0x418078)
    (hDf : (pCall.args[22]'(by decide)).get 1 = 0)
    (hPRsp : pCall.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3360)
    (p : ChatPersistent l entry pCall.mem)
    (stdio : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := pCall.mem })
    (input : PipeInputWindow l { l.initial with external := pCall.mem } remaining)
    (cur : pCall.mem.current = some l.tid)
    (hAlone : TaskAlone pCall.mem l.tid)
    (hPtrNe0 : ptr ≠ 0)
    (hPtrCstr : CString pCall.mem ptr bs)
    (hPtrAway : PieceSrcAway entry (Alloc.sp (chatCaller entry) - 8) ptr (bs.length + 1))
    (hLen : bs.length ≤ 32)
    (hBudget : Loop.pipeSpent l pCall.mem + bs.length ≤ Spec.Llama2c.outMax) :
    let first := decide (field pCall.mem stdout 32 64 = 0)
    ∃ key : (piecePrintfSpec l first).Ctx,
      (piecePrintfSpec l first).size key ≤ 3100 ∧
      (piecePrintfSpec l first).pre key pCall.args pCall.mem ∧
      (∀ o rs, (piecePrintfSpec l first).post key o rs →
        pCall.Returns o ∧ o.values[22] = pCall.args[22] ∧ Public.history.holds rs ∧
        ChatPersistent l entry o.store ∧
        PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := o.store } ∧
        PipeInputWindow l { l.initial with external := o.store } remaining ∧
        Loop.pipeSpent l o.store ≤ Loop.pipeSpent l pCall.mem + bs.length ∧
        StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem o.store ∧
        o.store.currentSpace? = pCall.mem.currentSpace? ∧
        o.store.fileSystem = pCall.mem.fileSystem ∧
        o.store.current = some l.tid ∧
        TaskAlone o.store l.tid ∧
        o.store.currentProcess? = pCall.mem.currentProcess?) := by
  have hLow := p.window.low; have hHi := p.window.high; have hSb := p.layout.stackBase
  have spNat : (Alloc.sp (chatCaller entry)).toNat = (mainBase entry + 968).toNat - 3352 := by
    rw [chatCaller_sp_eq]; exact p.window.at_ (by decide : 3352 ≤ 32712)
  have sp8Eq : Alloc.sp (chatCaller entry) - 8 = (mainBase entry + 968) - BitVec.ofNat 64 3360 := by
    rw [chatCaller_sp_eq]; exact bv_sub_sub_pp _ 3352 8
  have sp8Nat : (Alloc.sp (chatCaller entry) - 8).toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [sp8Eq]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  have pNat : pCall.rsp.toNat = (mainBase entry + 968).toNat - 3360 := by
    rw [hPRsp]; exact p.window.at_ (by decide : 3360 ≤ 32712)
  obtain ⟨sp, hSp, _⟩ := p.sys.space
  let first := decide (field pCall.mem stdout 32 64 = 0)
  obtain ⟨vf, arrived⟩ := Print.arrival hEntry false
  have hVfRsp : vf.rsp = (mainBase entry + 968) - BitVec.ofNat 64 3584 := by
    rw [arrived.child.stack]; unfold Print.childSlot StackWords.slot; rw [hPRsp]; exact bv_sub_sub_pp _ 3360 224
  have vfNat : vf.rsp.toNat = (mainBase entry + 968).toNat - 3584 := by
    rw [hVfRsp]; exact p.window.at_ (by decide : 3584 ≤ 32712)
  have hVfStream : Vfprintf.stream vf = stdout := arrived.child.file
  have hVfFmt : word vf.args 6 = 0x41309d := arrived.child.fmt.trans hFmtArg
  have hVfFs : word vf.args 53 = 0x418078 := by
    have hEq := congrArg Prod.fst arrived.child.saved.2.2.2.2.2.2
    simpa [word, savedControls] using hEq.trans hFs
  have hVfFr : KeptBytes pCall.mem vf.mem (Print.writes pCall false) :=
    arrived.child.memory ▸ Print.frame pCall false
  have pWrB : ∀ w ∈ Print.writes pCall false,
      (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ pCall.rsp.toNat := by
    intro w hw
    have hex : ∃ k : Nat, 144 ≤ k ∧ k ≤ 224 ∧ w.2 ≤ 8 ∧ w.1 = pCall.rsp - BitVec.ofNat 64 k := by
      rcases List.mem_append.mp hw with spW | hdr
      · obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp spW
        refine ⟨8 * i.val, ?_, by have := i.isLt; omega, Nat.le_refl _, rfl⟩
        simp only [Print.registerSpills, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with h | h | h | h | h <;> cases h <;> decide
      · simp only [Print.headerWrites, List.mem_cons, List.not_mem_nil, or_false] at hdr
        rcases hdr with rfl | rfl | rfl | rfl | rfl
        · exact ⟨208, by decide, by decide, by dsimp only; decide, rfl⟩
        · exact ⟨200, by decide, by decide, by dsimp only; decide, rfl⟩
        · exact ⟨204, by decide, by decide, by dsimp only; decide, by change pCall.rsp - 208 + 4 = pCall.rsp - 204; bv_omega⟩
        · exact ⟨192, by decide, by decide, by dsimp only; decide, rfl⟩
        · exact ⟨224, by decide, by decide, by dsimp only; decide, rfl⟩
    obtain ⟨k, hk1, hk2, hsz, heq⟩ := hex
    have kEq : pCall.rsp - BitVec.ofNat 64 k = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + k) := by
      rw [hPRsp]; exact bv_sub_sub_pp _ 3360 k
    have wNat : w.1.toNat = (mainBase entry + 968).toNat - (3360 + k) := by rw [heq, kEq]; exact p.window.at_ (by omega)
    exact ⟨by omega, by omega⟩
  obtain ⟨pVf, stdioVf, inputVf, spentVf, _, _⟩ :=
    afterStackLocalWrites_pp p stdio input hVfFr (fun w hw => ⟨(pWrB w hw).1, by have := (pWrB w hw).2; omega⟩)
  obtain ⟨sbkVf, spVf, fsVf, procVf⟩ := sbk_of_stackWrites_pp p hVfFr (fun w hw => ⟨(pWrB w hw).1, by rw [sp8Eq, ← hPRsp]; exact (pWrB w hw).2⟩)
  have curVf : vf.mem.current = some l.tid := by obtain ⟨_, eq⟩ := hVfFr.eq; rw [eq]; exact cur
  have hAloneVf : TaskAlone vf.mem l.tid := by obtain ⟨_, eq⟩ := hVfFr.eq; intro u' tk' hu'; rw [eq] at hu'; exact hAlone u' tk' hu'
  have hVfSp : vf.mem.currentSpace? = some sp := spVf.trans hSp
  -- `va_list` values in `vf.mem`
  have hVaVals : memLoad vf.mem (Print.ap pCall) 32 = 8 ∧
      memLoad vf.mem (Print.ap pCall + 16) 64 = Print.saveArea pCall ∧
      memLoad vf.mem (Print.saveArea pCall + 8) 64 = ptr := by
    have hSlot : memLoad vf.mem (Print.saveArea pCall + 8) 64 = word pCall.args 6 := by
      have addr : Print.saveArea pCall + 8 = StackWords.slot pCall (22 : Print.Slot) := by
        change pCall.rsp - 184 + 8 = pCall.rsp - 176; bv_omega
      rw [addr, arrived.child.memory]
      have initial := StackWords.save_load pCall hEntry.room (22 : Print.Slot) (Print.registerSpills pCall false) pCall.mem rfl (by
        intro x hx; simp [Print.registerSpills] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide)
      apply Eq.trans _ (show memLoad (Print.pushed pCall false) (StackWords.slot pCall (22 : Print.Slot)) 64 = word pCall.args 6 from initial)
      apply (Print.headerFrame pCall false).load (hEntry.room.read 22).1
      intro x hx
      apply Apart.of_space' (StackWords.save_kept pCall (Print.registerSpills pCall false) pCall.mem).space
      simp only [Print.headerWrites, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (hEntry.firstApart 22 (by decide)).symm
      · exact hEntry.room.apart 22 25 (by decide)
      · exact (hEntry.secondApart 22 (by decide)).symm
      · exact hEntry.room.apart 22 24 (by decide)
      · exact hEntry.room.apart 22 28 (by decide)
    have slotEq (i : Print.Slot) : StackWords.slot pCall i = (mainBase entry + 968) - BitVec.ofNat 64 (3360 + 8 * i.val) := by
      unfold StackWords.slot; rw [hPRsp]; exact bv_sub_sub_pp _ 3360 (8 * i.val)
    have slotNat (i : Print.Slot) : (StackWords.slot pCall i).toNat = (mainBase entry + 968).toNat - (3360 + 8 * i.val) := by
      have := i.isLt; rw [slotEq i]; exact p.window.at_ (by omega)
    have apNat : (Print.ap pCall).toNat = (mainBase entry + 968).toNat - 3568 := slotNat 26
    have chNat : (Print.childSlot pCall).toNat = (mainBase entry + 968).toNat - 3584 := slotNat 28
    have fpEq : Print.fpSlot pCall = (mainBase entry + 968) - BitVec.ofNat 64 3564 := by
      unfold Print.fpSlot Print.ap; rw [slotEq 26]; exact bv_sub_add_pp _ 3568 4 (by decide)
    have fpNat : (Print.fpSlot pCall).toNat = (mainBase entry + 968).toNat - 3564 := by rw [fpEq]; exact p.window.at_ (by decide : 3564 ≤ 32712)
    have ap16Eq : Print.ap pCall + 16 = StackWords.slot pCall (24 : Print.Slot) := by
      unfold Print.ap; rw [slotEq 26, slotEq 24]; exact bv_sub_add_pp _ 3568 16 (by decide)
    have pushFr := StackWords.save_kept pCall (Print.registerSpills pCall false) pCall.mem
    have kA : KeptBytes (Print.pushed pCall false) (Print.headerA pCall false) [(Print.ap pCall, 4)] := KeptBytes.store ..
    have kB : KeptBytes (Print.headerA pCall false) (Print.headerB pCall false) [(StackWords.slot pCall 25, 8)] := KeptBytes.store ..
    have kC : KeptBytes (Print.headerB pCall false) (Print.headerC pCall false) [(Print.fpSlot pCall, 4)] := KeptBytes.store ..
    have kH : KeptBytes (Print.headerC pCall false) (Print.header pCall false) [(StackWords.slot pCall 24, 8)] := KeptBytes.store ..
    have kL : KeptBytes (Print.header pCall false) (Print.linked pCall false) [(Print.childSlot pCall, 8)] := KeptBytes.store ..
    have gpA : memLoad (Print.headerA pCall false) (Print.ap pCall) 32 = 8 :=
      memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) (8 : BitVec 32) (pushFr.writable hEntry.gpWrite)
    have gpV : memLoad vf.mem (Print.ap pCall) 32 = 8 := by
      rw [arrived.child.memory]
      refine (((kB.trans kC).trans (kH.trans kL)).load (a := Print.ap pCall) (n := 32) (by omega) ?_).trans gpA
      intro w hw; apply Apart.of_space' (kA.space.trans pushFr.space)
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
      rw [arrived.child.memory, ap16Eq]
      refine (kL.load (a := StackWords.slot pCall 24) (n := 64) (by have := slotNat 24; omega) ?_).trans baseH
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      apply Apart.of_space' (((kH.space.trans kC.space).trans (kB.space.trans kA.space)).trans pushFr.space)
      have s24 := slotNat 24; exact p.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    exact ⟨gpV, baseV, hSlot.trans hPieceArg⟩
  obtain ⟨hGpVf, hBaseVf, hSlotVf⟩ := hVaVals
  have hVfRetLow : vf.ret.toNat < Memory.userLimit := by rw [arrived.child.guard hEntry]; decide
  have hDryRoom : Vfprintf.DryRoom vf := by
    have hAlign : vf.rsp.toNat % 16 = 8 := by have := p.abi; omega
    exact printfDryRoom_pp arrived.child (hVfRsp ▸ subWindow_pp pVf.window (k := 3584) (b := 1984) (a := 3264 + 320) (by decide) (by decide)) hAlign
  -- Address helpers for `vf`
  have hVfBase : Vfprintf.base vf = (mainBase entry + 968) - BitVec.ofNat 64 3992 := by
    unfold Vfprintf.base; rw [hVfRsp]; exact bv_sub_sub_pp _ 3584 408
  have hVfCs : Vfprintf.coreSlot vf = (mainBase entry + 968) - BitVec.ofNat 64 4000 := by
    unfold Vfprintf.coreSlot; rw [hVfBase]; exact bv_sub_sub_pp _ 3992 8
  have hVfErr : Vfprintf.errSlot vf = (mainBase entry + 968) - BitVec.ofNat 64 3980 := by
    unfold Vfprintf.errSlot; rw [hVfBase]; exact bv_sub_add_pp _ 3992 12 (by decide)
  have hVfSf : Vfprintf.savedFormat vf = (mainBase entry + 968) - BitVec.ofNat 64 3976 := by
    unfold Vfprintf.savedFormat; rw [hVfBase]; exact bv_sub_add_pp _ 3992 16 (by decide)
  have hVfCp : Vfprintf.copy vf = (mainBase entry + 968) - BitVec.ofNat 64 3952 := by
    unfold Vfprintf.copy; rw [hVfBase]; exact bv_sub_add_pp _ 3992 40 (by decide)
  have hVfCp16 : Vfprintf.copy vf + 16 = (mainBase entry + 968) - BitVec.ofNat 64 3936 := by
    rw [hVfCp]; exact bv_sub_add_pp _ 3952 16 (by decide)
  have hVfB56 : Vfprintf.base vf + 56 = (mainBase entry + 968) - BitVec.ofNat 64 3936 := by
    rw [hVfBase]; exact bv_sub_add_pp _ 3992 56 (by decide)
  have hSa8 : Print.saveArea pCall + 8 = (mainBase entry + 968) - BitVec.ofNat 64 3536 := by
    change StackWords.slot pCall (23 : Print.Slot) + 8 = _
    unfold StackWords.slot; rw [hPRsp, bv_sub_sub_pp]; exact bv_sub_add_pp _ (3360 + 8 * 23) 8 (by decide)
  have sfNat : (Vfprintf.savedFormat vf).toNat = (mainBase entry + 968).toNat - 3976 := by rw [hVfSf]; exact p.window.at_ (by decide : 3976 ≤ 32712)
  have cpNat : (Vfprintf.copy vf).toNat = (mainBase entry + 968).toNat - 3952 := by rw [hVfCp]; exact p.window.at_ (by decide : 3952 ≤ 32712)
  have cp16Nat : (Vfprintf.copy vf + 16).toNat = (mainBase entry + 968).toNat - 3936 := by rw [hVfCp16]; exact p.window.at_ (by decide : 3936 ≤ 32712)
  have errNat : (Vfprintf.errSlot vf).toNat = (mainBase entry + 968).toNat - 3980 := by rw [hVfErr]; exact p.window.at_ (by decide : 3980 ≤ 32712)
  have csNat : (Vfprintf.coreSlot vf).toNat = (mainBase entry + 968).toNat - 4000 := by rw [hVfCs]; exact p.window.at_ (by decide : 4000 ≤ 32712)
  have sa8Nat : (Print.saveArea pCall + 8).toNat = (mainBase entry + 968).toNat - 3536 := by rw [hSa8]; exact p.window.at_ (by decide : 3536 ≤ 32712)
  have hDryWrB : (∀ w ∈ Vfprintf.dryWrites vf, (mainBase entry + 968).toNat - 32712 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ vf.rsp.toNat) ∧
      (∀ w ∈ Vfprintf.typeWrites vf ++ [(Vfprintf.copy vf, 16), (Vfprintf.base vf + 56, 8), (Vfprintf.coreSlot vf, 8)],
        (mainBase entry + 968).toNat - 4000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3888 ∧
        NumDisjoint (Vfprintf.savedFormat vf, 8) w) := by
    have mkOff (off n : Nat) (h1 : off ≤ 3992) : (Vfprintf.base vf + BitVec.ofNat 64 off).toNat = (mainBase entry + 968).toNat - (3992 - off) := by
      have eq : Vfprintf.base vf + BitVec.ofNat 64 off = (mainBase entry + 968) - BitVec.ofNat 64 (3992 - off) := by rw [hVfBase]; exact bv_sub_add_pp _ 3992 off h1
      rw [eq]; exact p.window.at_ (by omega)
    have tNat : (Vfprintf.types vf).toNat = (mainBase entry + 968).toNat - 3928 := by
      unfold Vfprintf.types; exact mkOff 64 16 (by decide)
    have b96Nat : (Vfprintf.base vf + 96).toNat = (mainBase entry + 968).toNat - 3896 := mkOff 96 8 (by decide)
    have b80Nat : (Vfprintf.base vf + 80).toNat = (mainBase entry + 968).toNat - 3912 := mkOff 80 16 (by decide)
    have b56Nat : (Vfprintf.base vf + 56).toNat = (mainBase entry + 968).toNat - 3936 := mkOff 56 8 (by decide)
    have hTail : ∀ w ∈ Vfprintf.typeWrites vf ++ [(Vfprintf.copy vf, 16), (Vfprintf.base vf + 56, 8), (Vfprintf.coreSlot vf, 8)],
        (mainBase entry + 968).toNat - 4000 ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ (mainBase entry + 968).toNat - 3888 ∧
        NumDisjoint (Vfprintf.savedFormat vf, 8) w := by
      intro w hw; simp only [Vfprintf.typeWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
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
    · rcases List.mem_append.mp hSrc with hSpW | hTp
      · obtain ⟨⟨i, _⟩, hi, rfl⟩ := List.mem_map.mp hSpW
        have hb : 1 ≤ i.val := by simp only [Vfprintf.spills, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with h | h | h | h | h | h | h <;> cases h <;> decide
        have eqI : StackWords.slot vf i = (mainBase entry + 968) - BitVec.ofNat 64 (3584 + 8 * i.val) := by unfold StackWords.slot; rw [hVfRsp]; exact bv_sub_sub_pp _ 3584 (8 * i.val)
        have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by rw [eqI]; exact p.window.at_ (by have := i.isLt; omega)
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      · have h := hTail w (List.mem_append_left _ hTp); exact ⟨by omega, by omega⟩
    · have h := hTail w (List.mem_append_right _ hRem); exact ⟨by omega, by omega⟩
  have hDryMemVals : Vfprintf.Footer vf (Vfprintf.dryMem vf) ∧
      memLoad (Vfprintf.dryMem vf) (Vfprintf.savedFormat vf) 64 = word vf.args 6 ∧
      memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf) 32 = 8 ∧
      memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall ∧
      memLoad (Vfprintf.dryMem vf) (Print.saveArea pCall + 8) 64 = ptr := by
    have sfEq : Vfprintf.savedFormat vf = StackWords.slot vf (49 : Vfprintf.Slot) := by
      rw [hVfSf]; unfold StackWords.slot; rw [hVfRsp, bv_sub_sub_pp]; rfl
    have b56Eq : Vfprintf.base vf + 56 = Vfprintf.copy vf + 16 := hVfB56.trans hVfCp16.symm
    have hPushFr := StackWords.save_kept vf (Vfprintf.spills vf) vf.mem
    have hTailFr : KeptBytes (Vfprintf.pushed vf) (Vfprintf.dryMem vf)
        (Vfprintf.typeWrites vf ++ [(Vfprintf.copy vf, 16), (Vfprintf.base vf + 56, 8), (Vfprintf.coreSlot vf, 8)]) :=
      (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..)).trans
        (((KeptBytes.store ..).trans (KeptBytes.store ..)).trans (KeptBytes.store ..))
    have footDry : Vfprintf.Footer vf (Vfprintf.dryMem vf) := by
      apply (Vfprintf.Footer.pushed hDryRoom.room hVfRetLow).kept hTailFr
      intro i hi w hw; have tb := hDryWrB.2 w hw
      have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
        unfold StackWords.slot; rw [hVfRsp, bv_sub_sub_pp]; exact pVf.window.at_ (by omega)
      exact Apart.of_space' hPushFr.space (pVf.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega)))
    have sfPush : memLoad (Vfprintf.pushed vf) (Vfprintf.savedFormat vf) 64 = word vf.args 6 := by
      rw [sfEq]
      exact StackWords.save_load vf hDryRoom.room (49 : Vfprintf.Slot) (Vfprintf.spills vf) vf.mem rfl (by
        intro q hq; simp only [Vfprintf.spills, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h | h | h | h | h <;> (rw [h]; dsimp only; decide))
    have sfDry : memLoad (Vfprintf.dryMem vf) (Vfprintf.savedFormat vf) 64 = word vf.args 6 := by
      refine (hTailFr.load (a := Vfprintf.savedFormat vf) (n := 64) (by omega) ?_).trans sfPush
      intro w hw; exact Apart.of_space' hPushFr.space (pVf.window.injective.apart (by omega) (by have := (hDryWrB.2 w hw); omega) (hDryWrB.2 w hw).2.2)
    have hSrcVf : Vfprintf.source vf = Print.ap pCall := arrived.child.varargs
    have b56Nat : (Vfprintf.base vf + 56).toNat = (mainBase entry + 968).toNat - 3936 := by
      rw [hVfB56]; exact p.window.at_ (by decide : 3936 ≤ 32712)
    obtain ⟨cp128, cpBase⟩ := Vfprintf.dryCopy hDryRoom
      (pVf.window.injective.apart (by omega) (by omega) (.inl (by dsimp only; omega)))
      (pVf.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega)))
      (pVf.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega)))
    have cp32 : memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf) 32 = 8 := by
      rw [memLoad32_eq_setWidth_128_pp, cp128, ← memLoad32_eq_setWidth_128_pp, hSrcVf, hGpVf]
    have cp16 : memLoad (Vfprintf.dryMem vf) (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall := by
      rw [← b56Eq, cpBase, hSrcVf, hBaseVf]
    have slotDry : memLoad (Vfprintf.dryMem vf) (Print.saveArea pCall + 8) 64 = ptr := by
      refine ((Vfprintf.dryFrame vf).load (a := Print.saveArea pCall + 8) (n := 64) (by omega) ?_).trans hSlotVf
      intro w hw; have ab := hDryWrB.1 w hw
      exact pVf.window.injective.apart (by omega) (by omega) (.inr (by dsimp only; omega))
    exact ⟨footDry, sfDry, cp32, cp16, slotDry⟩
  -- Dry-run post facts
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
      memLoad checked.store (Print.saveArea pCall + 8) 64 = ptr ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem checked.store ∧
      checked.store.current = vf.mem.current ∧
      checked.store.currentSpace? = some sp ∧
      checked.store.fileSystem = pCall.mem.fileSystem ∧
      checked.store.tasks = vf.mem.tasks ∧
      checked.store.currentProcess? = pCall.mem.currentProcess? := by
    intro d childD dMem checked hDry
    have hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 := childD.sp.trans hVfCs
    have hDFr : KeptBytes vf.mem d.mem (Vfprintf.dryWrites vf) := dMem ▸ Vfprintf.dryFrame vf
    obtain ⟨pD, stdioD, inputD, spentD, loadLoD, _⟩ :=
      afterStackLocalWrites_pp pVf stdioVf inputVf hDFr (fun w hw => ⟨(hDryWrB.1 w hw).1, by have := (hDryWrB.1 w hw).2; omega⟩)
    obtain ⟨sbkD, spD, fsD, procD⟩ := sbk_of_stackWrites_pp pVf hDFr (fun w hw => ⟨(hDryWrB.1 w hw).1, by have := (hDryWrB.1 w hw).2; omega⟩)
    have hCbEq : coreBase d = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by unfold coreBase; rw [hDRsp]; exact bv_sub_sub_pp _ 4000 328
    have hCbNat : (coreBase d).toNat = (mainBase entry + 968).toNat - 4328 := by rw [hCbEq]; exact pD.window.at_ (by decide : 4328 ≤ 32712)
    have hChkFr := hDry.2.2.2
    obtain ⟨pChk, stdioChk, inputChk, spentChk, loadLoChk, _⟩ :=
      afterStackLocalWrites_pp pD stdioD inputD hChkFr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨sbkChk, spChk, fsChk, procChk⟩ := sbk_of_stackWrites_pp pD hChkFr (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    obtain ⟨footD, sfD, gpD, baseD, slotD⟩ := hDryMemVals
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
        unfold StackWords.slot; rw [hVfRsp, bv_sub_sub_pp]; exact pD.window.at_ (by omega)
      exact pD.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
    have hCurChk : checked.store.current = vf.mem.current := by
      obtain ⟨_, e1⟩ := hDFr.eq; obtain ⟨_, e2⟩ := hChkFr.eq; rw [e2, e1]
    have hTasksChk : checked.store.tasks = vf.mem.tasks := by
      obtain ⟨_, e1⟩ := hDFr.eq; obtain ⟨_, e2⟩ := hChkFr.eq; rw [e2, e1]
    have hF32 : field checked.store stdout 32 64 = field pCall.mem stdout 32 64 := by
      have eq1 : field checked.store stdout 32 64 = field d.mem stdout 32 64 := loadLoChk _ _ (by decide)
      have eq2 : field d.mem stdout 32 64 = field vf.mem stdout 32 64 := loadLoD _ _ (by decide)
      have eq3 : field vf.mem stdout 32 64 = field pCall.mem stdout 32 64 := by
        have hOut32 : (stdout + 32#64).toNat + 8 ≤ 0x419000 := by decide
        apply hVfFr.load (by decide); intro w hw
        exact p.window.injective.apart (by decide) (by have := (pWrB w hw).2; omega) (.inl (by have := (pWrB w hw).1; dsimp only; omega))
      exact eq1.trans (eq2.trans eq3)
    exact ⟨pChk, stdioChk, inputChk, spentChk.trans (spentD.trans spentVf), hF32, footChk,
      (load_from_above_pp hChkAbove4000 (by omega) (by omega)).trans sfD,
      (load_from_above_pp hChkAbove4000 (by omega) (by omega)).trans gpD,
      (load_from_above_pp hChkAbove4000 (by omega) (by omega)).trans baseD,
      (load_from_above_pp hChkAbove4000 (by omega) (by omega)).trans slotD,
      (sbkVf.trans sbkD).trans sbkChk, hCurChk, spChk.trans (spD.trans hVfSp), fsChk.trans (fsD.trans fsVf), hTasksChk,
      procChk.trans (procD.trans procVf)⟩
  -- Render-memory setup (`Vfprintf.renderMem`)
  have afterRenderMem : ∀ (bFirst : Bool) {mChk : KernelData},
      ChatPersistent l entry mChk →
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mChk } →
      PipeInputWindow l { l.initial with external := mChk } remaining →
      bFirst = decide (field mChk stdout 32 64 = 0) →
      memLoad mChk (Vfprintf.savedFormat vf) 64 = word vf.args 6 →
      Vfprintf.BufferRoom bFirst vf mChk ∧
      ChatPersistent l entry (Vfprintf.renderMem bFirst vf mChk) ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := Vfprintf.renderMem bFirst vf mChk } ∧
      PipeInputWindow l { l.initial with external := Vfprintf.renderMem bFirst vf mChk } remaining ∧
      Loop.pipeSpent l (Vfprintf.renderMem bFirst vf mChk) = Loop.pipeSpent l mChk ∧
      memLoad (Vfprintf.renderMem bFirst vf mChk) stdout 32 &&& 32#32 = 0 ∧
      memLoad (Vfprintf.renderMem bFirst vf mChk) (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk ∧
      (∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte (Vfprintf.renderMem bFirst vf mChk) x = memByte mChk x) ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk (Vfprintf.renderMem bFirst vf mChk) ∧
      (Vfprintf.renderMem bFirst vf mChk).current = mChk.current ∧
      (Vfprintf.renderMem bFirst vf mChk).currentSpace? = mChk.currentSpace? ∧
      (Vfprintf.renderMem bFirst vf mChk).fileSystem = mChk.fileSystem ∧
      (Vfprintf.renderMem bFirst vf mChk).tasks = mChk.tasks ∧
      (Vfprintf.renderMem bFirst vf mChk).currentProcess? = mChk.currentProcess? := by
    intro bFirst mChk pChk stdioChk inputChk hFirst hSf
    have hOutLim : stdout.toNat + Musl.Stdio.fileBytes ≤ 0x419000 := by decide
    have repChk := stdioChk.staticOut
    have hClrMask := mask_clear32_48_pp (memLoad mChk stdout 32)
    obtain ⟨pClr, stdioClr, inputClr, spentClr, abClr⟩ := afterStdoutFlags_pp pChk stdioChk inputChk _ hClrMask
    have hClrEq : Vfprintf.cleared vf mChk = memStore mChk stdout (memLoad mChk stdout 32 &&& 0xffffffdf#32) := by
      unfold Vfprintf.cleared; rw [hVfStream]; rfl
    have kClr : KeptBytes mChk (Vfprintf.cleared vf mChk) [(stdout, 4)] := by rw [hClrEq]; exact KeptBytes.store ..
    have kErr : KeptBytes (Vfprintf.cleared vf mChk) (Vfprintf.flagsSaved vf mChk) [(Vfprintf.errSlot vf, 4)] := KeptBytes.store ..
    obtain ⟨pFS, stdioFS, inputFS, spentFS, loadLoFS, _⟩ :=
      afterStackLocalWrites_pp (hClrEq ▸ pClr) (hClrEq ▸ stdioClr) (hClrEq ▸ inputClr) kErr (by
        intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
    have fsClear : memLoad (Vfprintf.flagsSaved vf mChk) stdout 32 &&& 32#32 = 0 := by
      rw [loadLoFS _ _ (by decide), hClrEq]
      have wr0 : Writable Img.code mChk stdout 4 := (pChk.stdoutAccess repChk).writeAt 0 4 (by decide) (by decide)
      rw [memLoad_memStore_kernel Img.code mChk stdout (by decide) (by decide) _ wr0]; exact mask_clear32_32_pp _
    have fsErr : memLoad (Vfprintf.flagsSaved vf mChk) (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk := by
      have wrE : Writable Img.code (Vfprintf.cleared vf mChk) (Vfprintf.errSlot vf) 4 := by
        rw [hVfErr]; exact (hClrEq ▸ pClr).window.writeAt (k := 3980) (n := 4) (by decide) (by decide)
      exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ wrE
    have fsAb : ∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
        memByte (Vfprintf.flagsSaved vf mChk) x = memByte mChk x := by
      intro x hge hlt
      have h1 : memByte (Vfprintf.flagsSaved vf mChk) x = memByte (Vfprintf.cleared vf mChk) x := by
        apply kErr.bytes x hlt; intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact (hClrEq ▸ pClr).window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      exact h1.trans (by rw [hClrEq]; exact abClr x (by omega) hlt)
    have fsSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk (Vfprintf.flagsSaved vf mChk) :=
      (StdoutBytesKept.of_bytes pChk kClr.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)).trans
        (StdoutBytesKept.of_bytes (hClrEq ▸ pClr) kErr.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl (by dsimp only; omega)) (by omega))
    have fsMeta : (Vfprintf.flagsSaved vf mChk).current = mChk.current ∧
        (Vfprintf.flagsSaved vf mChk).currentSpace? = mChk.currentSpace? ∧
        (Vfprintf.flagsSaved vf mChk).fileSystem = mChk.fileSystem ∧
        (Vfprintf.flagsSaved vf mChk).tasks = mChk.tasks ∧
        (Vfprintf.flagsSaved vf mChk).currentProcess? = mChk.currentProcess? := by
      obtain ⟨_, eC⟩ := kClr.eq; obtain ⟨_, eE⟩ := kErr.eq
      exact ⟨by rw [eE, eC], by rw [eE, eC]; rfl, by rw [eE, eC], by rw [eE, eC], by rw [eE, eC]; rfl⟩
    have finishLink {mB : KernelData}
        (pB : ChatPersistent l entry mB) (stdioB : PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mB })
        (inputB : PipeInputWindow l { l.initial with external := mB } remaining)
        (spentB : Loop.pipeSpent l mB = Loop.pipeSpent l mChk)
        (bClear : memLoad mB stdout 32 &&& 32#32 = 0) (bErr : memLoad mB (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk)
        (bAb : ∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit → memByte mB x = memByte mChk x)
        (bSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk mB)
        (bMeta : mB.current = mChk.current ∧ mB.currentSpace? = mChk.currentSpace? ∧ mB.fileSystem = mChk.fileSystem ∧
          mB.tasks = mChk.tasks ∧ mB.currentProcess? = mChk.currentProcess?) :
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
        (Vfprintf.linked .buffered vf mB).fileSystem = mChk.fileSystem ∧
        (Vfprintf.linked .buffered vf mB).tasks = mChk.tasks ∧
        (Vfprintf.linked .buffered vf mB).currentProcess? = mChk.currentProcess? := by
      have kCs : KeptBytes mB (Vfprintf.linked .buffered vf mB) [(Vfprintf.coreSlot vf, 8)] := KeptBytes.store ..
      obtain ⟨pR, stdioR, inputR, spentR, loadLoR, _⟩ :=
        afterStackLocalWrites_pp pB stdioB inputB kCs (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
      have abCs : ∀ x : Ptr, (mainBase entry + 968).toNat - 3980 ≤ x.toNat → x.toNat < Memory.userLimit →
          memByte (Vfprintf.linked .buffered vf mB) x = memByte mB x := by
        intro x hge hlt; apply kCs.bytes x hlt; intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact pB.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      obtain ⟨_, eCs⟩ := kCs.eq
      have abCsAll : ∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
          memByte (Vfprintf.linked .buffered vf mB) x = memByte mChk x := by
        intro x hge hlt
        have h1 : memByte (Vfprintf.linked .buffered vf mB) x = memByte mB x :=
          abCs x (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hge) hlt
        exact h1.trans (bAb x hge hlt)
      exact ⟨pR, stdioR, inputR, spentR.trans spentB, by rw [loadLoR _ _ (by decide)]; exact bClear,
        (load_from_above_pp abCs (by omega) (by omega)).trans bErr, abCsAll,
        bSbk.trans (StdoutBytesKept.of_bytes pB kCs.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl (by dsimp only; omega)) (by omega)),
        by rw [eCs]; exact bMeta.1, by rw [eCs]; exact bMeta.2.1, by rw [eCs]; exact bMeta.2.2.1,
        by rw [eCs]; exact bMeta.2.2.2.1, (currentProcess_of_kept_pw kCs).trans bMeta.2.2.2.2⟩
    have fsField32 : field (Vfprintf.flagsSaved vf mChk) stdout 32 64 = field mChk stdout 32 64 := by
      have eq1 : field (Vfprintf.flagsSaved vf mChk) stdout 32 64 = field (Vfprintf.cleared vf mChk) stdout 32 64 := loadLoFS _ _ (by decide)
      have eq2 : field (Vfprintf.cleared vf mChk) stdout 32 64 = field mChk stdout 32 64 := by
        apply kClr.load (by decide); intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact pChk.window.injective.apart (by decide) (by decide) (by unfold NumDisjoint; decide)
      exact eq1.trans eq2
    cases bFirst with
    | false =>
      have hNe0 : field mChk stdout 32 64 ≠ 0 := by intro hz; rw [hz] at hFirst; simp at hFirst
      have hRoomF : Vfprintf.BufferRoom false vf mChk := by
        change Vfprintf.BufferedRoom vf mChk
        refine ⟨hVfStream ▸ pChk.stdoutAccess repChk, hVfStream ▸ repChk.lock,
          (by rw [hVfErr]; exact pChk.window.writeAt (k := 3980) (n := 4) (by decide) (by decide)),
          by rw [hVfStream, repChk.size]; decide,
          by rw [hVfStream, fsField32]; exact hNe0,
          (by rw [hVfSf]; exact pFS.window.readAt (k := 3976) (n := 8) (by decide) (by decide)),
          (load_from_above_pp fsAb (by change _ + 8 ≤ _; omega) (by omega)).trans hSf,
          (by rw [hVfCs]; exact pFS.window.writeAt (k := 4000) (n := 8) (by decide) (by decide))⟩
      exact ⟨hRoomF, finishLink pFS stdioFS inputFS (spentFS.trans (hClrEq ▸ spentClr)) fsClear fsErr fsAb fsSbk fsMeta⟩
    | true =>
      have hEq0 : field mChk stdout 32 64 = 0 := of_decide_eq_true hFirst.symm
      have kML : KeptBytes (Vfprintf.flagsSaved vf mChk) (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) [(Vfprintf.coreSlot vf, 8)] :=
        KeptBytes.store ..
      obtain ⟨pML, stdioML, inputML, spentML, loadLoML, _⟩ :=
        afterStackLocalWrites_pp pFS stdioFS inputFS kML (by intro w hw; obtain rfl := List.mem_singleton.mp hw; dsimp only; omega)
      have mlField32 : field (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout 32 64 = 0 :=
        (loadLoML _ _ (by decide)).trans (fsField32.trans hEq0)
      obtain ⟨pEn, stdioEn, inputEn, spentEn, flEn, abEn⟩ := afterTowriteWin_pp pML stdioML inputML mlField32
      have hEnEq : Vfprintf.enabled .buffered vf mChk = Towrite.win (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout := by
        unfold Vfprintf.enabled Vfprintf.modeResult; rw [hVfStream]
      have abML : ∀ x : Ptr, (mainBase entry + 968).toNat - 3980 ≤ x.toNat → x.toNat < Memory.userLimit →
          memByte (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) x = memByte (Vfprintf.flagsSaved vf mChk) x := by
        intro x hge hlt; apply kML.bytes x hlt; intro w hw; obtain rfl := List.mem_singleton.mp hw
        exact pFS.window.injective.apart (by omega) (by dsimp only; omega) (.inr (by dsimp only; omega))
      have enClear : memLoad (Vfprintf.enabled .buffered vf mChk) stdout 32 &&& 32#32 = 0 := by
        rw [hEnEq, flEn, loadLoML _ _ (by decide)]; exact fsClear
      have enErr : memLoad (Vfprintf.enabled .buffered vf mChk) (Vfprintf.errSlot vf) 32 = Vfprintf.oldError vf mChk := by
        rw [hEnEq]
        exact (load_from_above_pp (fun x hge hlt => abEn x (by omega) hlt) (by omega) (by omega)).trans
          ((load_from_above_pp abML (by omega) (by omega)).trans fsErr)
      have enAb : ∀ x : Ptr, (mainBase entry + 968).toNat - 3976 ≤ x.toNat → x.toNat < Memory.userLimit →
          memByte (Vfprintf.enabled .buffered vf mChk) x = memByte mChk x := by
        intro x hge hlt
        rw [hEnEq]
        have h1 : memByte (Towrite.win (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout) x =
            memByte (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) x :=
          abEn x (Nat.le_trans hSb (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hge)) hlt
        have h2 : memByte (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) x =
            memByte (Vfprintf.flagsSaved vf mChk) x :=
          abML x (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) hge) hlt
        exact h1.trans (h2.trans (fsAb x hge hlt))
      have kTw := Towrite.frame (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout
      have enSbk : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mChk (Vfprintf.enabled .buffered vf mChk) := by
        rw [hEnEq]
        refine (fsSbk.trans (StdoutBytesKept.of_bytes pFS kML.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inl (by dsimp only; omega)) (by omega))).trans ?_
        apply StdoutBytesKept.of_bytes pML kTw.bytes _ (by omega)
        intro w hw; simp only [Towrite.writes, Towrite.markedWrites, Towrite.windowWrites, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact .inr (.inl (by unfold Within; decide))
      have enMeta : (Vfprintf.enabled .buffered vf mChk).current = mChk.current ∧
          (Vfprintf.enabled .buffered vf mChk).currentSpace? = mChk.currentSpace? ∧
          (Vfprintf.enabled .buffered vf mChk).fileSystem = mChk.fileSystem ∧
          (Vfprintf.enabled .buffered vf mChk).tasks = mChk.tasks ∧
          (Vfprintf.enabled .buffered vf mChk).currentProcess? = mChk.currentProcess? := by
        obtain ⟨_, eML⟩ := kML.eq; obtain ⟨_, eTw⟩ := kTw.eq
        exact ⟨by rw [hEnEq, eTw, eML]; exact fsMeta.1, by rw [hEnEq, eTw, eML]; exact fsMeta.2.1,
          by rw [hEnEq, eTw, eML]; exact fsMeta.2.2.1, by rw [hEnEq, eTw, eML]; exact fsMeta.2.2.2.1,
          by rw [hEnEq]; exact (currentProcess_of_kept_pw kTw).trans ((currentProcess_of_kept_pw kML).trans fsMeta.2.2.2.2)⟩
      have mlDenied : Towrite.denied (memLoad (Vfprintf.modeLink .buffered vf (Vfprintf.flagsSaved vf mChk)) stdout 32) = false :=
        towrite_denied_false_pp _ (by simpa [field, FileKind.baseFlags] using stdioML.staticOut.flags)
      have hRoomT : Vfprintf.BufferRoom true vf mChk := by
        change Vfprintf.FreshRoom .buffered vf mChk
        refine ⟨hVfStream ▸ pChk.stdoutAccess repChk, hVfStream ▸ repChk.lock,
          (by rw [hVfErr]; exact pChk.window.writeAt (k := 3980) (n := 4) (by decide) (by decide)),
          ⟨(fun hz => by rw [hVfStream, repChk.size] at hz; cases hz), (fun h => by cases h)⟩,
          (fun _ => by rw [hVfStream, fsField32]; exact hEq0),
          ⟨hVfStream ▸ pFS.stdoutAccess stdioFS.staticOut,
           (by rw [hVfCs]; exact pFS.window.readAt (k := 4000) (n := 8) (by decide) (by decide)),
           (by rw [hVfCs]; exact pFS.window.writeAt (k := 4000) (n := 8) (by decide) (by decide)),
           (fun h => by cases h),
           (by rw [hVfStream]; exact pFS.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))),
           hVfStream ▸ mlDenied⟩,
          (by rw [hVfSf]; exact (hEnEq ▸ pEn).window.readAt (k := 3976) (n := 8) (by decide) (by decide)),
          (load_from_above_pp enAb (by change _ + 8 ≤ _; omega) (by omega)).trans hSf,
          (by rw [hVfCs]; exact (hEnEq ▸ pEn).window.writeAt (k := 4000) (n := 8) (by decide) (by decide))⟩
      exact ⟨hRoomT, finishLink (mB := Vfprintf.enabled .buffered vf mChk) (hEnEq ▸ pEn) (hEnEq ▸ stdioEn) (hEnEq ▸ inputEn)
        (by rw [hEnEq]; exact spentEn.trans (spentML.trans (spentFS.trans (hClrEq ▸ spentClr))))
        enClear enErr enAb enSbk enMeta⟩
  -- Build `fmtCtx` and `pCtx`
  let rCtx : Call → EmitContext (formatterSink l) Fwritex.stdoutWriterSpecFull := fun actual =>
    ⟨actual, [.str ptr bs], [.arg (.str ptr bs)],
     PieceCorePost l entry H actual.rsp (Vfprintf.copy vf) 4 remaining (Loop.pipeSpent l actual.mem + bs.length) actual.mem,
     stdoutWriterChoiceFull l sp 32⟩
  let fmtCtx : Vfprintf.FormatContext (Musl.Fmt.Print.drySpec .piece)
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece) :=
    ⟨vf, id, rCtx, 1244, 1856⟩
  let pCtx : Print.Context (Vfprintf.bufferedSpecWithTimers (dry := Musl.Fmt.Print.drySpec .piece) l.initial l.tid (fun _ => 1244)
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece) first) :=
    ⟨pCall, vf, fmtCtx⟩
  have hRenderPost : ∀ {actual mid rs},
      (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece).post
        (rCtx actual) mid rs →
      actual.Returns mid ∧ ChatPersistent l entry mid.store ∧
      PipeStdioInv l (FileHeap.owns H) [] { l.initial with external := mid.store } ∧
      PipeInputWindow l { l.initial with external := mid.store } remaining ∧
      Loop.pipeSpent l mid.store ≤ Loop.pipeSpent l actual.mem + bs.length ∧
      (∀ x : Ptr, actual.rsp.toNat ≤ x.toNat → x.toNat < Memory.userLimit →
        NumDisjoint (x, 1) (Vfprintf.copy vf, 4) → memByte mid.store x = memByte actual.mem x) ∧
      StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) actual.mem mid.store ∧
      mid.store.currentSpace? = actual.mem.currentSpace? ∧
      mid.store.fileSystem = actual.mem.fileSystem ∧
      ReachableTimersQuiet { l.initial with external := mid.store } l.tid ∧
      Public.history.holds rs ∧
      mid.store.current = some l.tid ∧
      TaskAlone mid.store l.tid ∧
      mid.store.currentProcess? = actual.mem.currentProcess? := by
    intro actual mid rs ⟨k, elapsed, end_, resK, quietM, _, trace⟩
    obtain ⟨pK, stdioK, inputK, spentK, abK, sbkK, curK, spK, fsK, aloneK, procK⟩ := resK
    exact ⟨end_.1, pK.afterTimers elapsed, Loop.stdioAfterTimers stdioK elapsed,
      Guide.windowAfterTimers elapsed inputK, by rw [Guide.spentAfterTimers l elapsed]; exact spentK,
      fun x hge hlt hd => (memByte_afterTimers_pp elapsed x).trans (abK x hge hlt hd),
      sbkK.trans (fun x _ _ _ _ _ => memByte_afterTimers_pp elapsed x),
      elapsed.memory.1.trans spK, (fs_afterTimers_pp elapsed).trans fsK, quietM, returnTraceFull_replyRule trace,
      (current_afterTimers_pp elapsed).trans curK, taskAlone_afterTimers_pp elapsed aloneK,
      (currentProcess_afterTimers_pw elapsed).trans procK⟩
  -- `Vfprintf.TimedFormatRoom`
  have hRoom : Vfprintf.TimedFormatRoom l.initial l.tid (fun _ => 1244) fmtCtx first := by
    refine ⟨⟨hDryRoom, ?_, fun _ _ _ _ _ h => h.1⟩, fun _ _ _ _ => Nat.le_refl _, ?_, ?_⟩
    · intro d childD dMem _
      have hDRsp : d.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 := childD.sp.trans hVfCs
      have hDFr : KeptBytes vf.mem d.mem (Vfprintf.dryWrites vf) := dMem ▸ Vfprintf.dryFrame vf
      obtain ⟨pD, _, _, _, _, _⟩ :=
        afterStackLocalWrites_pp pVf stdioVf inputVf hDFr (fun w hw => ⟨(hDryWrB.1 w hw).1, by have := (hDryWrB.1 w hw).2; omega⟩)
      have hCbEq : coreBase d = (mainBase entry + 968) - BitVec.ofNat 64 4328 := by unfold coreBase; rw [hDRsp]; exact bv_sub_sub_pp _ 4000 328
      have hCbNat : (coreBase d).toNat = (mainBase entry + 968).toNat - 4328 := by rw [hCbEq]; exact pD.window.at_ (by decide : 4328 ≤ 32712)
      have hDryMem : DryMemory .piece d := by
        have hCstr := pieceFormatCString pD.rodata
        have tbl := pointerTableLoads_pp pD.rodata
        have hFmtLen : (PrintTemplate.piece.bytes.length + 1) = 3 := by decide +kernel
        have hPcHi : (0x41309d : BitVec 64).toNat + 3 ≤ 0x419000 := by decide
        refine ⟨by rw [hCbEq]; exact regionAt_of_window_pp pD.window (k := 4328) (n := 336) (by decide) (by decide),
          ⟨(childD.format.trans hVfFmt) ▸ hCstr, by rw [childD.format.trans hVfFmt, hFmtLen]; exact pD.window.injective.apart (by decide) (by omega) (.inl (by dsimp only; omega))⟩, ?_⟩
        change DryTable d (coreBase d) .pointer
        refine ⟨⟨tbl.1, tbl.2.1.trans (Musl.Fmt.Print.tableValues .pointer).1.symm, ?_⟩⟩
        intro w hw; obtain rfl := List.mem_singleton.mp hw
        have hSw : (stateWord .pointer).addr.toNat + (stateWord .pointer).size ≤ 0x419000 := by decide +kernel
        exact pD.window.injective.apart (Nat.le_trans hSw (by decide)) (by dsimp only; omega) (.inl (by dsimp only; omega))
      have dRet : d.Returnable := by
        refine ⟨by rw [hDRsp]; exact pD.window.readAt (k := 4000) (n := 8) (by decide) (by decide), ?_⟩
        change d.ret.toNat < Memory.userLimit
        rw [Vfprintf.dryGuard hDryRoom childD dMem]; decide
      exact ⟨⟨rfl, rfl⟩, dRet, childD.file, hDryMem⟩
    · intro d childD dMem _ checked hDry
      obtain ⟨pChk, stdioChk, inputChk, _, f32Eq, _, sfChk, _, _, _, _, curChk, _, _, tasksChk, _⟩ :=
        dryPostFacts d childD dMem checked hDry
      have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
      obtain ⟨bufRoom, _⟩ := afterRenderMem first pChk stdioChk inputChk hFirstChk sfChk
      exact ⟨by rw [hDry.2.1]; decide, bufRoom, curChk, tasksChk⟩
    · intro d childD dMem _ checked hDry actual childA _ aMem arrA
      obtain ⟨pChk, stdioChk, inputChk, spentChk, f32Eq, footChk, sfChk, gpChk, baseChk, slotChk, sbkChk, curChk, spChk, _, tasksChk, _⟩ :=
        dryPostFacts d childD dMem checked hDry
      have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
      obtain ⟨bufRoom, pAct, stdioAct, inputAct, spentAct, clearAct, errAct, abAct, sbkAct, curAct, spAct, _, tasksAct, _⟩ :=
        afterRenderMem first pChk stdioChk inputChk hFirstChk sfChk
      rw [← aMem] at pAct stdioAct inputAct spentAct clearAct errAct abAct sbkAct curAct spAct tasksAct
      have hARsp : actual.rsp = (mainBase entry + 968) - BitVec.ofNat 64 4000 := childA.sp.trans hVfCs
      have hANat : actual.rsp.toNat = (mainBase entry + 968).toNat - 4000 := by rw [hARsp]; exact pAct.window.at_ (by decide : 4000 ≤ 32712)
      have hAFs : word actual.args 53 = 0x418078 := by
        have hEq := congrArg Prod.fst childA.ctrl
        simpa [word, savedControls] using hEq.trans hVfFs
      have hADf : (actual.args[22]'(by decide)).get 1 = 0 := by
        obtain ⟨sA, tA, uA, nA, entVf, entCore, stepsA⟩ := arrA
        have dfEq := Output.Direction.toChild entVf entCore stepsA
        obtain ⟨tP, uP, entP, entVf', stepsP⟩ := arrived.path
        have dfP := Output.Direction.toChild entP entVf' stepsP
        have h1 : actual.args[22] = pCall.args[22] := dfEq.trans dfP
        rw [h1]; exact hDf
      have hARet : actual.Returnable := by
        refine ⟨by rw [hARsp]; exact pAct.window.readAt (k := 4000) (n := 8) (by decide) (by decide), ?_⟩
        change actual.ret.toNat < Memory.userLimit
        rw [Vfprintf.outputGuard .buffered childA aMem bufRoom.link]; decide
      have hGpA : memLoad actual.mem (Vfprintf.copy vf) 32 = 8 :=
        (load_from_above_pp abAct (by change _ + 4 ≤ _; omega) (by omega)).trans gpChk
      have hBaseA : memLoad actual.mem (Vfprintf.copy vf + 16) 64 = Print.saveArea pCall :=
        (load_from_above_pp abAct (by change _ + 8 ≤ _; omega) (by omega)).trans baseChk
      have hSlotA : memLoad actual.mem (Print.saveArea pCall + 8) 64 = ptr :=
        (load_from_above_pp abAct (by change _ + 8 ≤ _; omega) (by omega)).trans slotChk
      have hPtrCstrA : CString actual.mem ptr bs :=
        cstring_of_sbk hPtrCstr hPtrAway (sbkChk.trans sbkAct) (spAct.trans (spChk.trans hSp.symm))
      have hSize : (Musl.Fmt.Print.emitSpecWithTimers l.initial l.tid (formatterSink l) Fwritex.stdoutWriterSpecFull .piece).size
          (rCtx actual) ≤ 1856 := by
        dsimp only [rCtx, Musl.Fmt.Print.emitSpecWithTimers, Musl.Fmt.Print.emitSpec, stdoutWriterChoiceFull,
          Musl.Fmt.Print.itemCost, Musl.Fmt.Print.Operand.scanCost, Musl.Fmt.Print.Item.chunks,
          Musl.Fmt.Print.Operand.output, stringOutput, Musl.Fmt.Print.OutputPlan.chunks]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change 32 + (24 + (1400 + 9 * bs.length + 108)) + 3 ≤ 1856
        omega
      refine ⟨hSize, ⟨⟨rfl, rfl⟩, ?_, fun k hk => reachableTimersQuiet_pp hk.1 hk.2.2.2.2.2.2.1⟩, ?_⟩
      · exact pieceEmitEntryFull pAct stdioAct inputAct
          (curAct.trans (curChk.trans curVf))
          (by intro u' tk' hu'; change actual.mem.tasks.get? u' = some tk' at hu'; rw [tasksAct, tasksChk] at hu'; exact hAloneVf u' tk' hu')
          (spAct.trans spChk)
          (childA.file.trans hVfStream) (childA.format.trans hVfFmt) childA.copied hAFs hADf hARet
          clearAct hVfRsp hPRsp hARsp hGpA hBaseA hSlotA hPtrNe0 hPtrCstrA hPtrAway hLen (by decide)
          (by rw [spentAct, spentChk]; exact hBudget)
      · intro mid rs hPostM
        obtain ⟨abiM, pM, stdioM, _, _, abM, _, _, _, hQuietM, _, _, _⟩ := hRenderPost hPostM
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
              unfold StackWords.slot; rw [hVfRsp]; exact bv_sub_sub_pp _ 3584 (8 * i.val)
            rw [sEq]; exact pM.window.readAt (k := 3584 + 8 * i.val) (n := 8) (by omega) (by omega)),
            fun i hi => ?_, hVfRetLow⟩
          have sNat : (StackWords.slot vf i).toNat = (mainBase entry + 968).toNat - (3584 + 8 * i.val) := by
            unfold StackWords.slot; rw [hVfRsp, bv_sub_sub_pp]; exact pM.window.at_ (by omega)
          have eqR : memLoad (Vfprintf.restored vf mid.store) (StackWords.slot vf i) 64 = memLoad mid.store (StackWords.slot vf i) 64 := by
            apply hRestFr.load (a := StackWords.slot vf i) (n := 64) (by omega)
            intro w hw; obtain rfl := List.mem_singleton.mp hw
            exact pM.window.injective.apart (by omega) (by decide) (.inr (by dsimp only; omega))
          have eqM : memLoad mid.store (StackWords.slot vf i) 64 = memLoad actual.mem (StackWords.slot vf i) 64 := by
            apply memLoad_congr; intro j hj
            have addr := toNat_add_ofNat (by omega : (StackWords.slot vf i).toNat + 8 ≤ Memory.userLimit) (by omega : j < 8)
            exact abM (StackWords.slot vf i + BitVec.ofNat 64 j) (by omega) (by omega) (.inr (by dsimp only; omega))
          have eqA : memLoad actual.mem (StackWords.slot vf i) 64 = memLoad checked.store (StackWords.slot vf i) 64 :=
            load_from_above_pp abAct (by change _ + 8 ≤ _; omega) (by omega)
          exact eqR.trans (eqM.trans (eqA.trans (footChk.value i hi)))
        exact ⟨abiM, ⟨hVfStream ▸ pM.stdoutAccess stdioM.staticOut,
          by rw [hVfErr]; exact pM.window.readAt (k := 3980) (n := 4) (by decide) (by decide),
          hFootRest⟩, hErrMid, hQuietM⟩
  refine ⟨pCtx, by dsimp only [pCtx, fmtCtx, piecePrintfSpec, Musl.Stdio.withDirection, Print.wrapWithTimers, Print.wrap, Vfprintf.bufferedSpecWithTimers]; decide, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl⟩, hEntry, arrived, ⟨⟨rfl, rfl⟩, hRoom⟩, ?_⟩
    intro midVf rs ⟨abiVf, d, checked, actual, mid, childD, dMem, hDry, childA, aMem, hPostM, _, _, elapsedVf, hErrMid, _, _, _⟩
    obtain ⟨pChk, stdioChk, inputChk, _, f32Eq, _, sfChk, _, _, _, sbkChk, _, _, _, _⟩ := dryPostFacts d childD dMem checked hDry
    have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
    obtain ⟨_, _, _, _, _, _, _, _, sbkAct, _, _, _, _⟩ := afterRenderMem first pChk stdioChk inputChk hFirstChk sfChk
    rw [← aMem] at sbkAct
    obtain ⟨_, pMid, stdioMid, inputMid, _, _, sbkMid, _, _, _, _, _, _⟩ := hRenderPost hPostM
    have kRest : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by
      unfold Vfprintf.restored; rw [hVfStream]; exact KeptBytes.store ..
    have sbkRest : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mid.store (Vfprintf.restored vf mid.store) :=
      StdoutBytesKept.of_bytes pMid kRest.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
    have sbkVfOut : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) pCall.mem midVf.store :=
      ((sbkChk.trans sbkAct).trans (sbkMid.trans sbkRest)).trans (fun x _ _ _ _ _ => memByte_afterTimers_pp elapsedVf x)
    have hRestMask : ((memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) &&& ~~~(48 : BitVec 32)) =
        (memLoad mid.store stdout 32 &&& ~~~(48 : BitVec 32)) := by
      rw [hErrMid]; unfold Vfprintf.oldError; rw [hVfStream]; exact mask_or32_48_pp _ _
    have pR := (afterStdoutFlags_pp pMid stdioMid inputMid _ hRestMask).1
    have hRestEq : Vfprintf.restored vf mid.store =
        memStore mid.store stdout (memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) := by
      unfold Vfprintf.restored; rw [hVfStream]
    have pVfOut : ChatPersistent l entry midVf.store := (hRestEq.symm ▸ pR).afterTimers elapsedVf
    have hAb := sbkVfOut.above p (by omega)
    refine ⟨abiVf, by rw [hPRsp]; exact pVfOut.window.readAt (k := 3360) (n := 8) (by decide) (by decide), ?_⟩
    dsimp only [pCtx]
    exact load_from_above_pp (fun x hge hlt => hAb x (by omega) hlt) (by omega) (by omega)
  · intro o rs ⟨⟨abiP, midVf, _, hPostVf, _, elapsedP⟩, dfP⟩
    obtain ⟨_, d, checked, actual, mid, childD, dMem, hDry, childA, aMem, hPostM, _, _, elapsedVf, hErrMid, _, _, _⟩ := hPostVf
    obtain ⟨pChk, stdioChk, inputChk, spentChk, f32Eq, _, sfChk, _, _, _, sbkChk, _, spChk, fsChk, _, procChk⟩ :=
      dryPostFacts d childD dMem checked hDry
    have hFirstChk : first = decide (field checked.store stdout 32 64 = 0) := by dsimp only [first]; rw [f32Eq]
    obtain ⟨_, _, _, _, spentAct, _, _, _, sbkAct, _, spAct, fsAct, _, procAct⟩ := afterRenderMem first pChk stdioChk inputChk hFirstChk sfChk
    rw [← aMem] at spentAct sbkAct spAct fsAct procAct
    obtain ⟨_, pMid, stdioMid, inputMid, spentMid, _, sbkMid, spMid, fsMid, _, hHist, curMid, aloneMid, procMid⟩ := hRenderPost hPostM
    have hRestMask : ((memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) &&& ~~~(48 : BitVec 32)) =
        (memLoad mid.store stdout 32 &&& ~~~(48 : BitVec 32)) := by
      rw [hErrMid]; unfold Vfprintf.oldError; rw [hVfStream]; exact mask_or32_48_pp _ _
    obtain ⟨pR, stdioR, inputR, spentR, _⟩ := afterStdoutFlags_pp pMid stdioMid inputMid _ hRestMask
    have hRestEq : Vfprintf.restored vf mid.store =
        memStore mid.store stdout (memLoad mid.store stdout 32 ||| memLoad mid.store (Vfprintf.errSlot vf) 32) := by
      unfold Vfprintf.restored; rw [hVfStream]
    rw [← hRestEq] at pR stdioR inputR spentR
    have kRest : KeptBytes mid.store (Vfprintf.restored vf mid.store) [(stdout, 4)] := by rw [hRestEq]; exact KeptBytes.store ..
    have sbkRest : StdoutBytesKept entry (Alloc.sp (chatCaller entry) - 8) mid.store (Vfprintf.restored vf mid.store) :=
      StdoutBytesKept.of_bytes pMid kRest.bytes (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact .inr (.inl (by unfold Within; decide))) (by omega)
    have hElapsedAll : TimersExpired (Vfprintf.restored vf mid.store) o.store := timersExpired_trans_pp elapsedVf elapsedP
    have spO : o.store.currentSpace? = pCall.mem.currentSpace? := by
      obtain ⟨_, eqR⟩ := kRest.eq
      exact hElapsedAll.memory.1.trans ((by rw [eqR]; rfl : (Vfprintf.restored vf mid.store).currentSpace? = mid.store.currentSpace?).trans
        (spMid.trans (spAct.trans (spChk.trans hSp.symm))))
    have fsO : o.store.fileSystem = pCall.mem.fileSystem := by
      obtain ⟨_, eqR⟩ := kRest.eq
      exact (fs_afterTimers_pp hElapsedAll).trans ((by rw [eqR] : (Vfprintf.restored vf mid.store).fileSystem = mid.store.fileSystem).trans
        (fsMid.trans (fsAct.trans fsChk)))
    have curO : o.store.current = some l.tid := by
      obtain ⟨_, eqR⟩ := kRest.eq
      exact (current_afterTimers_pp hElapsedAll).trans ((by rw [eqR] : (Vfprintf.restored vf mid.store).current = mid.store.current).trans curMid)
    have aloneO : TaskAlone o.store l.tid := by
      obtain ⟨_, eqR⟩ := kRest.eq
      have hRest : TaskAlone (Vfprintf.restored vf mid.store) l.tid := fun u' tk' hu' => by
        rw [eqR] at hu'; exact aloneMid u' tk' hu'
      exact taskAlone_afterTimers_pp hElapsedAll hRest
    have procO : o.store.currentProcess? = pCall.mem.currentProcess? :=
      (currentProcess_afterTimers_pw hElapsedAll).trans ((currentProcess_of_kept_pw kRest).trans
        (procMid.trans (procAct.trans procChk)))
    exact ⟨abiP, dfP, hHist, pR.afterTimers hElapsedAll, Loop.stdioAfterTimers stdioR hElapsedAll,
      Guide.windowAfterTimers hElapsedAll inputR,
      by rw [Guide.spentAfterTimers l hElapsedAll, spentR]; rw [spentAct, spentChk] at spentMid; exact spentMid,
      ((sbkChk.trans sbkAct).trans (sbkMid.trans sbkRest)).trans (fun x _ _ _ _ _ => memByte_afterTimers_pp hElapsedAll x),
      spO, fsO, curO, aloneO, procO⟩

end ProvableZdr.Llama2c.ChatLoop
