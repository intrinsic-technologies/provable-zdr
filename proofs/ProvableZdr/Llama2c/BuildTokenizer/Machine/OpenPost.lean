import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadPost
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FopenReturn
import ProvableZdr.Llama2c.BuildTokenizer.Machine.OpenLookup
import ProvableZdr.Llama2c.BuildTokenizer.BuildBeforeOpen
import ProvableZdr.Llama2c.BuildTokenizer.BuildMainOpen
import ProvableZdr.Llama2c.Calls.FopenTimerSite

/-! The FILE/heap interface of the builder's fopen (B2), in the style of
`ReadPost`. `OpenReady` admits the call at its entry; `OpenPost` gives the
heap, accounts and memory after its RET, and the new FILE when it is non-NULL;
`FailedOpenExit` runs the open diagnostic from block 24. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Musl.Stdio Img

/-- The builder state at the public fopen entry reached from `TablesBack` by
    blocks 2–6 (`BytePieces.beforeOpen`): the store before the walk `k` (with
    any expiries), the walk's stores and the CALL's return word. -/
structure OpenEntryFacts (l : Launch) (entry : List Decision) (H₀ : HeapState) (ds : List Decision)
    (J : HeapState) (y : State image) (v w : Regs) (k : KernelData) (tables : Tables) : Prop where
  frame : TokFrame l entry H₀ ds J y.machine 80
  heap : HeapAt l ds J
  physical : Calls.AllocatorReplies.PhysicalFacts l y.machine
  files : BeforeFopen l entry J {y.machine with external := k}
  account : FrontAccount l J 2
  receipts : FrontBound l ds 2
  ownership : TableOwnership H₀ J tables
  args : Build.BytePieces.OpenArgs v w
  store : y.machine.external = Build.BytePieces.openedMem v k
  memory : FrontMemory (atPrefix l entry) H₀ y.machine.external

/-- **fopen readiness** (fopen owner): a context for the actual call. -/
def OpenReady (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {ds J} {y : State image} {v w k tables}, OpenEntryFacts l entry H₀ ds J y v w k tables →
    ∃ a : Fopen.Context, a.caller = ⟨w,y.machine.external⟩ ∧ a.H = J ∧ a.token = true ∧
      a.caller.ret = 0x404402 ∧ Fopen.TimerReady a

/-- The readiness witness at one concrete `fopen` activation.  The caller-side
    facts are supplied separately because they are constructed by the main-row
    owner at the call site. -/
theorem openReadyOf
    {l : Launch} {entry : List Decision} {H₀ : HeapState}
    {ds : List Decision} {J : HeapState} {y : State image} {v w : Regs}
    {k : KernelData} {tables : Tables}
    (e : OpenEntryFacts l entry H₀ ds J y v w k tables)
    {be : Build.OpenEnv} {caller outer : Call} {keep : List Range}
    (b : Build.BeforeMainOpen be caller outer keep v k)
    (same : be.heap = J) :
    ∃ a : Fopen.Context, a.caller = ⟨w,y.machine.external⟩ ∧ a.H = J ∧ a.token = true ∧
      a.caller.ret = 0x404402 ∧ Fopen.TimerReady a := by
  let d := Build.openCtx v w k
  have r := b.layoutAt e.args
  have wr := (Build.mainScoresRoom b.heap b.regs (by decide)).2
  have pc : d.ret = 0x404402 := Build.openGuard e.args wr
  have readable := r.heap.window.readAt (k:=0) (n:=8) (by decide) (by have := r.top; omega)
  have ret : d.Returnable := ⟨by simpa using readable, pc ▸ (by decide)⟩
  let a : Fopen.Context :=
    ⟨d, l.initial, l.tid, be.input, l.ports.model, l.ports.tokenizer, true,
      be.env, be.heap, be.tp, Llama2c.ReadCheckpoint.openKeep d be.above, 0⟩
  have kept {x : Range} (h : x ∈ Llama2c.ReadCheckpoint.openStaticKeep) : x ∈ a.keep :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  have globals {x : Range} (h : x ∈ Llama2c.Calls.fdopenGlobals) : x ∈ a.keep :=
    kept (List.mem_append_left _ (List.mem_append_right _ h))
  have modeEq : OpenEntry.mode d = Llama2c.ReadCheckpoint.readMode := e.args.mode
  have childAlign : Nat.mod (d.rsp - BitVec.ofNat 64 96).toNat 16 = 8 := by
    rw [BitVec.toNat_sub]
    apply (Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)).trans
    change HMod.hMod (18446744073709551520 + d.rsp.toNat) 16 = 8
    rw [Nat.add_mod, show HMod.hMod (18446744073709551520 : Nat) 16 = 0 by decide,
      show HMod.hMod d.rsp.toNat 16 = 8 from r.align]
  have hCaller : Llama2c.Calls.FopenCaller a 1120 be.above := by
    refine ⟨r.heap.window, Nat.le_refl _, r.top, r.heap, r.geometry.codeEq, r.fs, r.geometry.errnoOut,
      r.geometry.stackForeign, modeEq ▸ r.literals.mode, r.geometry.dataOut (by decide),
      modeEq ▸ r.geometry.dataOut (by decide : Llama2c.ReadCheckpoint.readMode.toNat + 10 ≤ Llama2c.Calls.dataBase + Llama2c.Calls.dataLen),
      ?_, ?_, childAlign, r.fileRoom,
      fun _ hx => Llama2c.ReadCheckpoint.openKeepScratch r.heap.window r.geometry.stackBase hx⟩
    · intro i hi
      apply List.mem_append_left
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), rfl⟩
    · intro i hi
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
  have hStatics : Llama2c.Calls.FopenStatics a 1120 be.above := by
    have lim : ∀ x ∈ Llama2c.Calls.fdopenGlobals,
        x.1.toNat + x.2 ≤ Llama2c.Calls.dataBase + Llama2c.Calls.dataLen := by decide +kernel
    refine ⟨r.geometry.instructions, fun x hx => r.geometry.dataOut (lim x hx), kept (by decide), ?_,
      fun x hx => globals hx, Llama2c.Calls.dataForeign r.geometry.data (by decide) (by decide),
      r.stdio.listHead.2, r.stdio.noThreads.2, r.literals.reader, r.stdio.links,
      r.stdio.needLocks.2, r.stdio.listLock.2⟩
    exact modeEq ▸ kept (by decide : (Llama2c.ReadCheckpoint.readMode, 10) ∈ Llama2c.ReadCheckpoint.openStaticKeep)
  refine ⟨a, congrArg (Call.mk w) e.store.symm, same, rfl, pc, ?_⟩
  refine hCaller.timerReady hStatics rfl ret r.df r.path ?_
  intro k' v' sameFS req room
  have fs : k'.fileSystem = l.initial.external.fileSystem := by
    rw [sameFS]
    change (Build.BytePieces.openedMem v k).fileSystem = _
    rw [← e.store]
    exact e.frame.kernel.fileSystem
  exact tokenizerFopenLookup req room fs

/-- **After fopen's RET** (fopen owner). For every outcome: the heap after the
    nested FILE allocation (if any) on the RET's prefix, the frame's memory,
    the caller-frame ranges `K`, and the allocations kept and fresh against the
    transformer. For a non-NULL FILE: the third front request's account and
    census, and the FILE at byte 0. -/
def OpenPost (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {ds J} {y : State image} {v w k tables} {a : Fopen.Context} {q i} {y1 : State image} {out rs} (K : List Range),
    OpenEntryFacts l entry H₀ ds J y v w k tables →
    a.caller = ⟨w,y.machine.external⟩ → a.H = J → a.token = true →
    (∀ r ∈ K, Llama2c.Calls.InWindow (reg (atPrefix l entry) .rsp+8+968) 1048 56 r) →
    CallLegs.WalkReceipts l (ds ++ (q ++ [.run i])) ds (ds ++ (q ++ [.run i])) →
    NativeReplies l ds (ds ++ q) rs →
    (Ladder.trace P l.initial ((ds ++ q) ++ [.run i])).ending = .exhausted →
    atPrefix l ((ds ++ q) ++ [.run i]) = y1.machine → out.store = y1.machine.external →
    (Fopen.timerSpec l.tid).post a out rs →
    ∃ J', HeapAt l ((ds ++ q) ++ [.run i]) J' ∧ TokMem l entry J' out.store ∧
      BytesKept y.machine.external out.store K ∧ (∀ r ∈ J.allocs, r ∈ J'.allocs) ∧
      (∀ r ∈ J'.allocs, r ∉ H₀.allocs → ∀ j < 26,
        ProvableZdr.Llama2c.Main.Cleanup.transformerField (atPrefix l entry).external (reg (atPrefix l entry) .rsp+8+80) j ≠ r.1) ∧
      J'.ctx.initDone ≠ 0 ∧
      (Llama2c.word out.values 0 ≠ 0 →
        FrontAccount l J' 3 ∧ FrontBound l ((ds ++ q) ++ [.run i]) 3 ∧
        FileStateAt l J' {y1.machine with external := out.store} (Llama2c.word out.values 0) 0) ∧
      (Llama2c.word out.values 0 = 0 → Concrete.StdioInv l {y1.machine with external := out.store} J')

/-- **The failed-open diagnostic** (FILE owner): at block 24 after a NULL
    fopen, with the frame, heap, physical facts and the unopened stdio state,
    charging only the budget after the `fprintf` call (`FailedOpenExit` charges
    the whole diagnostic). -/
def FailedOpenExitTail (l : Launch) (entry : List Decision) (H₀ : HeapState) : Prop :=
  ∀ {ds J} {z : State image} {w}, TokFrame l entry H₀ ds J z.machine 72 → HeapAt l ds J →
    Calls.AllocatorReplies.PhysicalFacts l z.machine → Concrete.StdioInv l z.machine J →
    (Ladder.trace P l.initial ds).ending = .exhausted → atPrefix l ds = z.machine →
    Agrees instrs.lifting z → Running z l.tid (Build.block 24 Fn.build_tokenizer.b24 w z.machine.external entryStack) →
    OnlyTask z.machine l.tid → DiagnosticFinish l ds (atPrefix l entry) z.machine

end ProvableZdr.Llama2c.BuildTokenizer.Machine
