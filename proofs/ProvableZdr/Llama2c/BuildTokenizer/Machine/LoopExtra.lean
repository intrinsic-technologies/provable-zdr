import ProvableZdr.Llama2c.BuildTokenizer.Machine.HeadLanding
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadCall
import ProvableZdr.Llama2c.BuildTokenizer.Machine.RowCompose
import ProvableZdr.Llama2c.BuildTokenizer.Machine.TablePayment
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainPieceMalloc
import ProvableZdr.Llama2c.Game.Carry

/-! Loop-invariant extra facts (`LoopExtra` and `LoopFileState`) carried alongside
`LoopHead` across all 32,000 piece iterations without modifying `Loop.lean`:
- `AmortizedReceipts`: universal potential invariant on all `Receipts` histories,
  which inductively maintains `PieceReceipts` (`J.dataPages ≤ beforeSamplerPages`)
  across all 32,000 small piece `malloc`s;
- `LoopPC.reentry`: `Reentry` for every block in the piece loop (`b12`–`b20`);
- `loopHeadEnter`: VM re-entry from `LoopHead` at block 12 (`0x404440`) with
  `RecordRegs` ready for Stage 1 (`scoreRead`);
- `tokHeadExtra`: lifts `HeaderDone` + initial `LoopExtra` through `headWalk` to
  `LoopHead (LoopFileState l entry H₀)` at record `0`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img Llama2c.MapWeights
open Prelude.Execution.CallingConvention (mxcsrControlBits)

set_option maxRecDepth 16000

/-! ### Reentry at every loop block (`b12` through `b20`) -/

inductive LoopPC where
  | b12 | b13 | b14 | b15 | b16 | b17 | b18 | b19 | b20

def LoopPC.addr : LoopPC → BitVec 64
  | .b12 => 0x404440
  | .b13 => 0x404459
  | .b14 => 0x404463
  | .b15 => 0x40447a
  | .b16 => 0x404480
  | .b17 => 0x404499
  | .b18 => 0x4044af
  | .b19 => 0x4044b5
  | .b20 => 0x4044d3

private noncomputable def LoopPC.bytes (site : LoopPC) :=
  chunkedRead Img.load1Section.bytes (site.addr.toNat - 0x401000) 4

private theorem LoopPC.inside (site : LoopPC) :
    ∀ x ∈ codeRange site.addr site.bytes, x ∈ Img.code :=
  codeRange_sub_section (s := Img.load1Section) (.head _) (site.addr.toNat - 0x401000) 4
    rfl (by decide +kernel) (by cases site <;> decide +kernel) (by cases site <;> rfl)

/-- Every block-entry instruction of the piece loop (`b12`–`b20`) is ordinary and
    resumes from its physical thread state. -/
theorem LoopPC.reentry (site : LoopPC) {x : State Img.image} {tid u}
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) (pc : x.machine.RIP = site.addr) :
    Reentry x.machine := by
  obtain ⟨task, found, user⟩ := run.user
  obtain ⟨_, cpl, ready, _⟩ := (ag.tasks tid _ run.position).user found user
  obtain ⟨⟨sid, resident, all_⟩, processor, syscall⟩ := ag.machine ⟨tid, _, run.position⟩
  obtain ⟨t, found', space⟩ := all_ tid _ run.position
  cases Option.some.inj (found'.symm.trans found)
  have code := codeIn_of_space run.current found space resident
  have clear : (ThreadContext.capture x.machine).Repeat_String_Operation = false := by
    apply Bool.eq_false_iff.mpr
    intro repeats
    apply (ready.rep repeats).not_of_codeIn code (ib := site.bytes)
    · cases site <;> decide +kernel
    · rw [pc]; exact site.inside
    · cases site <;> decide +kernel
    · cases site <;> decide +kernel
  refine ⟨cpl, ready.threadReady clear, processor, syscall, ?_⟩
  intro img linked task' cur
  have taskAt : x.machine.external.currentTask? = some task := by
    simp [KernelData.currentTask?, run.current, found]
  cases Option.some.inj (taskAt.symm.trans cur)
  rw [space]
  unfold CodeInSpace at resident ⊢
  rwa [linked]

/-! ### Amortized receipt-history invariant across the 32,000 piece allocations -/

/-- Universal amortized page-census invariant for every `Receipts` history at
    piece index `i`. Because `Budget.CallCharge` includes the amortized
    telescoping inequality (`charge.2`) for every successful `n ≤ 28` request,
    this stays tight across all 32,000 piece `malloc`s and immediately implies
    `PieceReceipts` (`J.dataPages ≤ beforeSamplerPages`). -/
def AmortizedReceipts (l : Launch) (ds : List Decision) (i : Nat) : Prop :=
  ∀ J fixed encodes, Receipts l ds J fixed encodes →
    15 * J.dataPages ≤ 15 * (beforePieces.reverse.map Budget.need).sum + 24 * i + 24 * Budget.vacancies J

theorem AmortizedReceipts.ofFront {l ds} (h : FrontBound l ds 3) :
    AmortizedReceipts l ds 0 := by
  intro J fixed encodes hist
  have le : J.dataPages ≤ (beforePieces.reverse.map Budget.need).sum := h J fixed encodes hist
  omega

theorem AmortizedReceipts.travel {l ds turns i} (h : AmortizedReceipts l ds i)
    (gap : NoReturn l ds turns) : AmortizedReceipts l (ds ++ turns) i :=
  fun J fixed encodes hist => h J fixed encodes (receiptsBeforeGap hist gap)

theorem AmortizedReceipts.pieceReceipts {l ds i} (h : AmortizedReceipts l ds i) (le : i ≤ 32000) :
    PieceReceipts l ds := by
  intro J fixed encodes hist
  have pot := h J fixed encodes hist
  have vac := Budget.vacancies_le J
  unfold beforeSamplerPages
  omega

theorem AmortizedReceipts.pageAllowance {l ds i} (h : AmortizedReceipts l ds i) (le : i ≤ 32000) :
    PageAllowance l ds beforeSamplerPages :=
  h.pieceReceipts le

private theorem noReturnAppend {l a t1 t2}
    (g1 : NoReturn l a t1) (g2 : NoReturn l (a ++ t1) t2) : NoReturn l a (t1 ++ t2) := by
  intro entry stop rest eq gt n ret
  by_cases le : stop.length ≤ (a ++ t1).length
  · have preStop : stop <+: a ++ t1 :=
      List.prefix_of_prefix_length_le
        (show stop <+: a ++ (t1 ++ t2) from ⟨rest, eq.symm⟩)
        (show a ++ t1 <+: a ++ (t1 ++ t2) from ⟨t2, by simp [List.append_assoc]⟩) le
    obtain ⟨rest', hrest'⟩ := preStop
    exact g1 entry stop rest' hrest'.symm gt n ret
  · exact g2 entry stop rest (by simpa only [List.append_assoc] using eq) (by omega) n ret

private theorem mapperPopsEmpty {l ds a} (h : MapperPops l ds a []) :
    ∃ turns, a = ds ++ turns ∧ NoReturn l ds turns := by
  generalize hns : ([] : List Nat) = ns at h
  induction h with
  | start => exact ⟨[], by simp, fun _ _ _ eq gt _ _ => by simp at eq; have := congrArg List.length eq; simp at this; omega⟩
  | @travel a' ns' prior turns gap ih =>
    obtain ⟨t0, rfl, g0⟩ := ih hns
    exact ⟨t0 ++ turns, by simp [List.append_assoc], noReturnAppend g0 gap⟩
  | malloc _ _ _ =>
    cases List.append_eq_nil_iff.mp hns.symm |>.2

theorem AmortizedReceipts.malloc {l entry finish i n}
    (h : AmortizedReceipts l entry i) (small : n ≤ 28)
    (nz : reg (atPrefix l finish) .rax ≠ 0)
    (actual : ReturnedCall l entry finish (some n))
    (which : ∀ e req, ReturnedCall l e finish req →
      ∃ turns, e = entry ++ turns ∧ NoReturn l entry turns ∧ req = some n) :
    AmortizedReceipts l finish (i + 1) := by
  intro J fixed encodes history
  generalize ending : finish = stop at history
  induction history with
  | start => exact Nat.zero_le _
  | @travel a H ns k prior turns gap ih =>
    cases turns with
    | nil => exact ih (by simpa using ending)
    | cons d rest =>
      exact (gap entry finish [] (by simpa using ending.symm)
        (by rw [ending]; simp) _ actual).elim
  | fixed prior returned _ _ charge _ =>
    subst_vars
    obtain ⟨turns, rfl, gap, eq⟩ := which _ _ returned
    cases eq
    have prev := h.travel gap _ _ _ prior
    have tele := charge.2 small nz
    omega
  | encode prior returned _ _ charge _ =>
    subst_vars
    obtain ⟨turns, rfl, gap, eq⟩ := which _ _ returned
    cases eq
    omega
  | free _ returned _ _ _ _ =>
    subst_vars
    obtain ⟨_, _, _, eq⟩ := which _ _ returned
    cases eq

/-- Advance `AmortizedReceipts` across a single successful small piece `malloc`
    witnessed by `TablePayment.paid` (`MapperPops l entry finish [n]`). -/
theorem AmortizedReceipts.ofMapperPop {l entry finish i n}
    (h : AmortizedReceipts l entry i) (small : n ≤ 28)
    (nz : reg (atPrefix l finish) .rax ≠ 0)
    (ret : ReturnedCall l entry finish (some n))
    (pops : MapperPops l entry finish [n]) :
    AmortizedReceipts l finish (i + 1) := by
  generalize hns : [n] = ns at pops
  induction pops with
  | start => cases hns
  | @travel a ns' prior turns gap ih =>
    cases turns with
    | nil =>
      simp only [List.append_nil] at ret nz ⊢
      exact ih nz ret hns
    | cons d rest =>
      exact (gap entry (a ++ d :: rest) [] (by simp) (by simp) _ ret).elim
  | @malloc a b ns' m prior actual which _ =>
    have ⟨hnil, hnm⟩ : ns' = [] ∧ m = n := by
      cases ns' with
      | nil => simpa using hns.symm
      | cons x xs => simp at hns
    subst hnil; subst hnm
    obtain ⟨t0, rfl, g0⟩ := mapperPopsEmpty prior
    exact (h.travel g0).malloc small nz actual which

/-! ### Timer transport helpers -/

theorem timersSpaceEq {a b : KernelData} (times : TimersExpired a b) :
    Memory.space b = Memory.space a := by
  have h := congrArg Memory.space (timers_rest times)
  exact h

theorem timersPipesEq {a b : KernelData} (times : TimersExpired a b) :
    b.pipes = a.pipes := by
  have h := congrArg KernelData.pipes (timers_rest times)
  exact h

theorem timersMemByteEq {a b : KernelData} (times : TimersExpired a b) (p : Ptr) :
    memByte b p = memByte a p := by
  have h := congrArg (fun k : KernelData => memByte k p) (timers_rest times)
  exact h

theorem timersMemLoadEq {a b : KernelData} (times : TimersExpired a b) (p : Ptr) (bits : Nat) :
    memLoad b p bits = memLoad a p bits := by
  have h := congrArg (fun k : KernelData => memLoad k p bits) (timers_rest times)
  exact h

theorem timersInjective {a b : KernelData} (times : TimersExpired a b) (inj : AllInjective a) :
    AllInjective b := by
  have rest := timers_rest times
  rw [← rest] at inj
  exact inj

/-! ### Extra loop-carried invariants (`LoopExtra` and `LoopFileState`) -/

/-- The stdio/rodata/stdin-EOF image facts carried into `fclose` and `.tokenizerBack`. -/
def StdioImageFacts (l : Launch) (s : KernelState) : Prop :=
  RodataAtLaunch s.external ∧
  memLoad s.external 0x416fd8 64 = 0x40ef2c ∧
  ((Musl.Stdio.field s.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 →
    Spec.Llama2c.pipeBytes s l.ports.source = [])

theorem StdioImageFacts.timers {l} {s : KernelState} {k : KernelData}
    (h : StdioImageFacts l s) (times : TimersExpired s.external k) :
    StdioImageFacts l {s with external := k} := by
  have pipes := timersPipesEq times
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun p n lo hi => readableTimers (h.1.access p n lo hi) times,
      fun p lo hi => (timersMemByteEq times p).trans (h.1.byte p lo hi),
      timersInjective times h.1.inj⟩
  · exact (timersMemLoadEq times 0x416fd8 64).trans h.2.1
  · intro eof
    have eof' : (Musl.Stdio.field s.external Musl.Stdio.stdin 0 32 &&& 16) ≠ 0 := by
      unfold Musl.Stdio.field at eof ⊢
      rwa [timersMemLoadEq times _ 32] at eof
    have eqPipe : Spec.Llama2c.pipeBytes {s with external := k} l.ports.source =
        Spec.Llama2c.pipeBytes s l.ports.source := by
      simp only [Spec.Llama2c.pipeBytes, KernelData.pipe?, pipes]
    rw [eqPipe]
    exact h.2.2 eof'

theorem StdioImageFacts.sameStore {l} {s s' : KernelState}
    (h : StdioImageFacts l s) (ext : s'.external = s.external) :
    StdioImageFacts l s' := by
  cases s; cases s'; cases ext; exact h

/-- Loop-invariant facts carried across every record `0 .. 32000` alongside
    `FileState` and `TokFrame`. Satisfies `LoopCloseExtra` at record 32,000
    and pre-threads the 4 upcoming `.chat` upstream fields (`zero`, `mxcsr`,
    `entryAllocs`, `entryBytes`, `gs`). -/
structure LoopExtra (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (s : KernelState) (fp : Ptr) (i : Nat) : Prop where
  physical : Calls.AllocatorReplies.PhysicalFacts l s
  amortized : AmortizedReceipts l ds i
  zero : (Memory.space s.external).mappingAt? 0 = none
  fpNotEntry : ∀ n, (fp, n) ∉ H₀.allocs
  vocabNotEntry : let p := memLoad s.external (reg (atPrefix l entry) .rsp + 8 + 368) 64
    p ≠ 0 → ∀ n, (p, n) ∉ H₀.allocs
  scoresNotEntry : let p := memLoad s.external (reg (atPrefix l entry) .rsp + 8 + 368 + 8) 64
    p ≠ 0 → ∀ n, (p, n) ∉ H₀.allocs
  stdioImage : StdioImageFacts l s
  mxcsr : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s))[39].get 32) =
    mxcsrControlBits ((argsOf (Machine.ThreadContext.capture (atPrefix l entry)))[39].get 32)
  entryAllocs : ∀ r ∈ H₀.allocs, r ∈ J.allocs
  entryBytes : BytesKept (atPrefix l entry).external s.external H₀.allocs
  gs : Readable s.external 0x417324 4 ∧ memLoad s.external 0x417324 32 = 64

/-- `fpNotEntry` + `FileStateAt` + `TokFrame.fresh` immediately discharges `fpFresh`. -/
theorem LoopExtra.fpFresh {l entry H₀ ds J s fp i depth}
    (extra : LoopExtra l entry H₀ ds J s fp i)
    (file : FileStateAt l J s fp (Build.filePos i))
    (frame : TokFrame l entry H₀ ds J s depth) :
    ∀ j < 26, ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external
      (reg (atPrefix l entry) .rsp + 8 + 80) j ≠ fp := by
  obtain ⟨_, own, _, _⟩ := file.stdio.heapFiles ⟨fp, .tokenizer⟩ List.mem_cons_self
  exact frame.fresh (fp, allocationBytes) own (extra.fpNotEntry allocationBytes)

theorem LoopExtra.timers {l entry H₀ ds J fp i} {s : KernelState} {k : KernelData}
    (h : LoopExtra l entry H₀ ds J s fp i) (times : TimersExpired s.external k) :
    LoopExtra l entry H₀ ds J {s with external := k} fp i := by
  have sp := timersSpaceEq times
  have ld (a : BitVec 64) (bits : Nat) : memLoad k a bits = memLoad s.external a bits :=
    timersMemLoadEq times a bits
  refine ⟨PhysicalFacts.timers h.physical times, h.amortized, sp ▸ h.zero, h.fpNotEntry,
    by simpa only [ld] using h.vocabNotEntry, by simpa only [ld] using h.scoresNotEntry,
    h.stdioImage.timers times, h.mxcsr, h.entryAllocs, ?_,
    ⟨readableTimers h.gs.1 times, (ld 0x417324 32).trans h.gs.2⟩⟩
  intro r hr idx hidx
  exact (timersMemByteEq times _).trans (h.entryBytes r hr idx hidx)

theorem LoopExtra.reframe {l entry H₀ ds J fp i} {s s' : KernelState}
    (h : LoopExtra l entry H₀ ds J s fp i) (ext : s'.external = s.external)
    (mxcsr : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s'))[39].get 32) =
      mxcsrControlBits ((argsOf (Machine.ThreadContext.capture s))[39].get 32)) :
    LoopExtra l entry H₀ ds J s' fp i := by
  refine ⟨h.physical.backing (by rw [ext]) ⟨by rw [ext], fun _ _ _ _ => by rw [ext]⟩
      (by rw [ext]; exact h.physical.space.allocated) (by rw [ext]; exact h.physical.apart),
    h.amortized, ext ▸ h.zero, h.fpNotEntry, ext ▸ h.vocabNotEntry, ext ▸ h.scoresNotEntry,
    h.stdioImage.sameStore ext, mxcsr.trans h.mxcsr, h.entryAllocs, ext ▸ h.entryBytes, ext ▸ h.gs⟩

theorem LoopExtra.travel {l entry H₀ ds turns J s fp i}
    (h : LoopExtra l entry H₀ ds J s fp i) (gap : NoReturn l ds turns) :
    LoopExtra l entry H₀ (ds ++ turns) J s fp i :=
  { h with amortized := h.amortized.travel gap }

/-- Enriched file predicate instantiated into `LoopHead` across all 32,000 records. -/
def LoopFileState (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (ds : List Decision) (J : HeapState) (s : KernelState) (fp : Ptr) (i : Nat) : Prop :=
  FileState l ds J s fp i ∧ LoopExtra l entry H₀ ds J s fp i

/-- Project a `LoopHead (LoopFileState ...)` back to the base `LoopHead (FileState l)`. -/
def LoopHead.toFileState {l entry H₀ ds i J fp}
    (head : LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds i J fp) :
    LoopHead (FileState l) (TokFrame l entry H₀) l entry ds i J fp :=
  { head with file := head.file.1 }

/-! ### VM re-entry at any `LoopHead` with `i < 32000` (block 12, `0x404440`) -/

private theorem block12Pc :
    image.blockAddr "build_tokenizer" 12 = some 0x404440 := by
  change (image.entry "build_tokenizer").map _ = some 0x404440
  have linked : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩ := rfl
  rw [linked]
  change some (place_build_tokenizer.pc Fn.build_tokenizer.fn.code
    (Fn.build_tokenizer.fn.code.firsts.get 12 + 0)) = some 0x404440
  decide +kernel

private theorem loopEntryStackOk : instrs.lifting.StackOk "build_tokenizer" entryStack := by
  have tokEntry : image.entry "build_tokenizer" = some ⟨Fn.build_tokenizer.fn, place_build_tokenizer⟩ := rfl
  have mainEntry : image.entry "main" = some ⟨Fn.main.fn, place_main⟩ := rfl
  exact ⟨_, tokEntry, .call mainEntry rfl (by decide +kernel) (.nil (by decide +kernel))⟩

/-- Re-enter the lifted VM at block 12 (`0x404440`) from any `LoopHead` with `i < 32000`,
    recovering `Agrees`, `Running`, `OnlyTask`, and `Build.RecordRegs`. -/
theorem loopHeadEnter {FileState} {l entry H₀ ds i J fp}
    (head : LoopHead FileState (TokFrame l entry H₀) l entry ds i J fp) (lt : i < 32000) :
    let s := atPrefix l ds
    let v := argsOf (Machine.ThreadContext.capture s)
    let x := launchThread image s l.tid (some (loopThread v s.external))
    x.machine = s ∧ Agrees instrs.lifting x ∧ Running x l.tid (loopThread v s.external) ∧
      OnlyTask x.machine l.tid ∧
      Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 v := by
  intro s v x
  have atPc : AtPC l s 0x404440 := by
    have hpc := head.pc
    simp only [lt, ↓reduceIte] at hpc
    exact hpc
  obtain ⟨task, found, user⟩ := atPc.user
  have entered : Thread.enter image "build_tokenizer" 12 v s.external entryStack =
      some (loopThread v s.external) := by
    rw [Thread.enter_of_func Build.lookup]; rfl
  have agree := head.frame.reentry.enterAt instrs rfl atPc.current found user
    (block12Pc.trans (congrArg some atPc.rip.symm)) loopEntryStackOk
    (by intro r hr; cases hr <;> rename_i h <;> cases h) entered
  have only : OnlyTask s l.tid := by
    obtain ⟨t', _, staged, _, _⟩ := head.frame.kernel.staged
    intro id u hu
    have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hu
    rw [staged.alone, List.mem_singleton] at mem
    exact congrArg Prod.fst mem
  have regs : Build.RecordRegs (mainCaller (atPrefix l entry)) i fp 0x418078 v := by
    have h4 : Llama2c.word v 4 = reg s .rsp := (argsOf_get64 _ 4 (by decide))
    have h3 : Llama2c.word v 3 = reg s .rbx := (argsOf_get64 _ 3 (by decide))
    have h5 : Llama2c.word v 5 = reg s .rbp := (argsOf_get64 _ 5 (by decide))
    have h12 : Llama2c.word v 12 = reg s .r12 := (argsOf_get64 _ 12 (by decide))
    have h13 : Llama2c.word v 13 = reg s .r13 := (argsOf_get64 _ 13 (by decide))
    refine ⟨h3.trans head.registers.2.1, ?_, ?_,
      h12.trans head.registers.2.2.1, h13.trans head.registers.2.2.2.1,
      head.frame.fs, head.frame.df⟩
    · rw [h5, head.registers.2.2.2.2, head.objectAtEntry, mainCaller_rsp]; bv_omega
    · rw [h4, head.registers.1, head.stackAtEntry, mainCaller_rsp]; bv_omega
  exact ⟨rfl, agree.1, agree.2, only, regs⟩

/-! ### Lifting `HeaderDone` + initial `LoopExtra` through `headWalk` -/

private theorem liveAt10_39 : (39, 39) ∈ entryMap (Fn.build_tokenizer.live 10) := by decide +kernel
private theorem liveAt12_39 : (39, 39) ∈ entryMap (Fn.build_tokenizer.live 12) := by decide +kernel

/-- B4 with `LoopExtra`: from `HeaderDone` + initial `LoopExtra` at block 10,
    run `headWalk` to `LoopHead (LoopFileState l entry H₀)` at record `0`. -/
theorem tokHeadExtra {l} (pipe : PipeDevice l) {entry H₀ ds x J tables fp b}
    (cut : CutState l .tokenizer entry H₀) (done : HeaderDone l entry H₀ ds J x tables fp)
    (extra0 : LoopExtra l entry H₀ ds J x.machine fp 0)
    (next : ∀ {ds' J'}, LoopHead (LoopFileState l entry H₀) (TokFrame l entry H₀) l entry ds' 0 J' fp →
      TokCont l entry ds' (atPrefix l ds') b) :
    TokCont l entry ds x.machine (b + (4 + armedCount l.initial.external)) := by
  obtain ⟨v, run₀⟩ := done.running
  have walked := headWalk (done.source run₀) done.exhausted done.state done.agrees run₀ done.only (b := b)
    (fun {now y th} hpos ag run only pc => by
      obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only'⟩ := hpos
      have same := runningUnique run active.running
      subst same
      have act0 : AtThread l.tid x (headThread v x.machine.external) := ⟨done.agrees, run₀⟩
      have r15 : reg x.machine .r15 = Llama2c.word v 15 :=
        (argsOf_get64 _ 15 (by decide)).symm.trans (congrArg (Value.get 64) (headVal act0 15 (by decide) (by decide)))
      have count : (Llama2c.word v 15).setWidth 32 = 32000 := r15 ▸ done.count
      have src : HeadSource l entry H₀ x v := ⟨⟨ds, J, done.frame⟩, done.physical.safe, count⟩
      have apart := (src.retimed times).1.filesApart
      rcases Nat.lt_or_ge j 4 with lt | ge
      · exact ((headInside count apart path lt).2.2.1 pc).elim
      obtain rfl : j = 4 := by omega
      obtain ⟨w, rfl, bx, kept⟩ := headEnd count path
      have ext : y.machine.external = k := active.relation.store.symm
      have mxcsrY : mxcsrControlBits ((argsOf (Machine.ThreadContext.capture y.machine))[39].get 32) =
          mxcsrControlBits ((argsOf (Machine.ThreadContext.capture x.machine))[39].get 32) := by
        have y39 : (argsOf (Machine.ThreadContext.capture y.machine))[39] = w[39] := by
          rw [argsOf_get, Reg.ofContext_capture]
          exact (active.relation.boundary.at_knows 39 39 liveAt12_39).2.symm
        have x39 : (argsOf (Machine.ThreadContext.capture x.machine))[39] = v[39] := by
          rw [argsOf_get, Reg.ofContext_capture]
          exact (act0.relation.boundary.at_knows 39 39 liveAt10_39).2.symm
        rw [y39, x39, kept.get 39 (by decide) (by decide)]
      have keep (i : Nat) (hi : i < Reg.count) (m10 : i ∈ ([4, 5, 12, 13, 15, 22, 53] : List Nat))
          (m12 : i ∈ ([3, 4, 5, 12, 13, 15, 22, 53] : List Nat)) (out : i ∉ ([3, 19, 20, 21] : List Nat)) :
          (argsOf (Machine.ThreadContext.capture y.machine))[i] = (argsOf (Machine.ThreadContext.capture x.machine))[i] :=
        (loopVal active i hi m12).trans ((kept.get i hi out).trans (headVal act0 i hi m10).symm)
      have gpr (i : Nat) (hi : i < 16) (m10 : i ∈ ([4, 5, 12, 13, 15, 22, 53] : List Nat))
          (m12 : i ∈ ([3, 4, 5, 12, 13, 15, 22, 53] : List Nat)) (out : i ∉ ([3, 19, 20, 21] : List Nat)) :
          (Machine.ThreadContext.capture y.machine).GPR[i] = (Machine.ThreadContext.capture x.machine).GPR[i] :=
        (argsOf_get64 _ i hi).symm.trans ((congrArg (Value.get 64) (keep i (by unfold Reg.count; omega) m10 m12 out)).trans
          (argsOf_get64 _ i hi))
      have rsp : reg y.machine .rsp = reg x.machine .rsp := gpr 4 (by decide) (by decide) (by decide) (by decide)
      have rbp : reg y.machine .rbp = reg x.machine .rbp := gpr 5 (by decide) (by decide) (by decide) (by decide)
      have r12 : reg y.machine .r12 = reg x.machine .r12 := gpr 12 (by decide) (by decide) (by decide) (by decide)
      have r13 : reg y.machine .r13 = reg x.machine .r13 := gpr 13 (by decide) (by decide) (by decide) (by decide)
      have r15' : reg y.machine .r15 = reg x.machine .r15 := gpr 15 (by decide) (by decide) (by decide) (by decide)
      have fs : Llama2c.word (argsOf (Machine.ThreadContext.capture y.machine)) 53 =
          Llama2c.word (argsOf (Machine.ThreadContext.capture x.machine)) 53 :=
        congrArg (Value.get 64) (keep 53 (by decide) (by decide) (by decide) (by decide))
      have df : (argsOf (Machine.ThreadContext.capture y.machine))[22].get 1 =
          (argsOf (Machine.ThreadContext.capture x.machine))[22].get 1 :=
        congrArg (Value.get 1) (keep 22 (by decide) (by decide) (by decide) (by decide))
      have rbx : reg y.machine .rbx = BitVec.ofNat 64 (4 * 0) := by
        have := (argsOf_get64 _ 3 (by decide)).symm.trans (congrArg (Value.get 64) (loopVal active 3 (by decide) (by decide)))
        rw [bx] at this; exact this
      have re := loopReentry ag run (ripOfPc ag run pc)
      have moved := done.frame.timers done.physical.safe times
      have frame := (moved.1.reframe (s' := y.machine) ext rsp rbp fs df re).travel (outsideGap outside)
      have file := (done.file.timers times).reframe (s' := y.machine) ext
      have closedStart := done.frame.outside cut.closed
      have gap := OrdinaryTravel.noReturn outside.noEntry closedStart.noCrossing
      have heap := HeapAt.retime done.heap closedStart outside (by rw [done.state, state, ext]; exact times)
      have object := objectTimers done.object times
      rw [← ext, done.frame.rbp] at object
      have pieces := FrontBound.pieces done.receipts closedStart outside
      have at_ : AtPC l (atPrefix l (ds ++ p)) 0x404440 := by
        rw [state]
        obtain ⟨task, found, user⟩ := run.user
        exact ⟨⟨ds ++ p, outside.exhausted, state⟩, run.current, ⟨task, found, user⟩, ripOfPc ag run pc⟩
      have extraY : LoopExtra l entry H₀ (ds ++ p) J y.machine fp 0 :=
        ((extra0.timers times).reframe ext mxcsrY).travel gap
      rw [← state] at frame file extraY rsp rbp r12 r13 r15' rbx object
      rw [← state]
      apply next (ds' := ds ++ p) (J' := J)
      exact {
        exhausted := outside.exhausted
        pc := at_
        index := by decide
        stack := reg (atPrefix l entry) .rsp
        object := reg (atPrefix l entry) .rsp + 8 + 368
        stackAtEntry := rfl
        objectAtEntry := rfl
        registers := ⟨frame.rsp, rbx, r12.trans done.fpAt, r13.trans done.bytes, frame.rbp⟩
        firstLimit := fun _ => r15' ▸ done.count
        frame := frame
        heap := heap
        account := done.account.done
        pieceReceipts := pieces
        tables := tables
        tableAlloc := ⟨done.ownership.vocab.imp_right (·.1), done.ownership.scores.imp_right (·.1)⟩
        records := .inl rfl
        separate := by
          intro i hi
          simp only
          rw [transformerFieldKept frame.kept hi]
          intro nonzero
          refine ⟨?_, ?_, fun _ k => (Nat.not_lt_zero _ k).elim⟩
          · rcases done.ownership.vocab with zero | ⟨mem, new⟩
            · rw [zero]; exact nonzero
            · exact fun h => (frame.fresh _ mem (new _) i hi) h
          · rcases done.ownership.scores with zero | ⟨mem, new⟩
            · rw [zero]; exact nonzero
            · exact fun h => (frame.fresh _ mem (new _) i hi) h
        objectWords := object
        file := ⟨file, extraY⟩
        pipe := pipe })
  exact indexedToCutWeaken walked (by have := done.frame.kernel.armedBound; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
