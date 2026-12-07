import ProvableZdr.Llama2c.CallLegs.AnnotatedSites
import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureCertificate
import ProvableZdr.Mallocng.ScratchDepth.Interior.InvocationBound
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts
import ProvableZdr.Mallocng.ScratchDepth.Interior.GenericPhysicalStep

/-! Generic native interiors for closed library code.

The closure is deliberately supplied by the caller. A tokenizer, checkpoint
reader, or chat proof can therefore use the same walk, certificate, expiry
continuation, scoped handoff, and whole-row walk interfaces with its own
direct-call closure and registered layout, including arbitrary static depth
bounds, closed-set `DeadBlock` exclusion, optional per-function static
reachability (`reach`), `DeadRspNeutral` blocks, `DeadJumpOk` edges,
frame-pointer epilogue blocks (`EpilogueFpBlock`), and arbitrary returning
syscall families (`read`, `readv`, `write`, `writev`, `lseek`, `open`, `close`,
`fcntl`, `ioctl`, `brk`, `mmap`, `mprotect`, `munmap`, `futex`, and retries).

### Scoped vs. unscoped handoff interfaces

- **`ScopedHandoff` / `ScopedFileCallHandoff` / `ScopedStdioInterior`**
  (and `scopedToCutAndSites`, `scopedFileCallToCut`, `scopedStdioInterior_of_walk`)
  scope the callee's interior invariant strictly to `AllocatorInterior` (and the
  single RET transition into `IndexedResume`). This is the sound interface for
  nested library calls (`fopen`, `fread`, `fclose` inside `read_checkpoint` or
  `build_tokenizer`), where post-RET caller instructions may execute `malloc` or
  `free` before reaching the enclosing row's `stop` cut, and where the expiry
  continuation budget includes the post-RET `reserve` plus remaining interior
  steps plus `armedCount`.
- **`FileCallHandoff` / `StdioInterior`** (unscoped `NativeHandoff` +
  `CallerFrame`) are kept for callers that supply a full outer `RowWalk` up to
  `stop` (discharged via `fileCallHandoff_of_rowWalk` / `stdioInterior_of_rowWalk`)
  and for whole-row calls whose `stop` holds immediately at the post-RET state
  (also served directly by `wholeRowWalk_of_walk` for `RowWalk` + `SitesFrom`).
-/

namespace ProvableZdr.Llama2c.Musl.Stdio.Interior

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Spec ProvableZdr.Spec.Llama2c ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete
open ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Mallocng
open ProvableZdr.Mallocng.ScratchDepth.Interior

/-! ## Generic closure registration -/

/-- A checked block for a caller-supplied closure member predicate, guarded by
    non-deadness so dead blocks (`cutBlock`, traps, empty switches, dead cycles)
    whose entry maps still carry RSP need not be tabulated. -/
def BlockCertificateFor (maxDepth : Nat) (depthAt : Sym → Nat → Nat) (member : Sym → Prop)
    (F : Func KernelData) (f : Sym) (b : Nat)
    (is : InstrsOn KernelData Target Target.sig Reg.count) : Prop :=
  (4,4) ∈ is.map → ¬ DeadBlock F b → ∃ ds, CheckedBlockAt maxDepth depthAt member f b code is ds

/-- Generic registration evidence for one member of a direct-call closure.
    `reach`, `isNeutral`, and `isEpilogue` default to unrestricted reachability
    and no dead-RSP blocks so ordinary closures pay zero boilerplate while
    functions like `printf_core` can register partial static reachability,
    `DeadRspNeutral` blocks, `DeadJumpOk`, and `EpilogueFpBlock`. -/
structure RegisteredFor (depthAt : Sym → Nat → Nat) (maxDepth : Nat) (member : Sym → Prop) (f : Sym)
    (reach : Sym → Nat → Prop := fun _ _ => True)
    (isNeutral : Sym → Nat → Prop := fun _ _ => False)
    (isEpilogue : Sym → Nat → Nat → Nat → Prop := fun _ _ _ _ => False) : Prop where
  present : ∃ e, image.entry f = some e
  entryDepth : ∀ e, image.entry f = some e → depthAt f e.func.entry = 0
  reachClosed : ∀ e, image.entry f = some e → ReachClosed e.func (reach f) := by
    intro e _; exact reachClosed_true e.func
  table : ∀ e (found : image.entry f = some e) b,
    reach f b → (e.func.blocks b).isSome = true →
    BlockCertificateFor maxDepth depthAt member e.func f b ((instrs.fn f e found).instrs b)
  deadJump : ∀ e (found : image.entry f = some e) b,
    reach f b → (e.func.blocks b).isSome = true →
    (4,4) ∈ ((instrs.fn f e found).instrs b).map → ¬ DeadBlock e.func b →
    DeadJumpOk (fun b' => isNeutral f b' ∨ ∃ fpOff fpDelta, isEpilogue f b' fpOff fpDelta)
      code ((instrs.fn f e found).instrs b) := by
        intro _ _ _ _ _ _ _
        exact DeadJumpOk.vacuous fun _ h => by rcases h with h | ⟨_, _, h⟩ <;> exact h
  neutral : ∀ e (found : image.entry f = some e) b,
    reach f b → (e.func.blocks b).isSome = true → isNeutral f b →
    DeadRspNeutral maxDepth depthAt f b code ((instrs.fn f e found).instrs b) := by
      intro _ _ _ _ _ h; exact h.elim
  epilogue : ∀ e (found : image.entry f = some e) b fpOff fpDelta,
    reach f b → (e.func.blocks b).isSome = true → isEpilogue f b fpOff fpDelta →
    EpilogueFpBlock maxDepth depthAt member
      (fun b' => isNeutral f b' ∨ ∃ o d, isEpilogue f b' o d)
      f b code fpOff fpDelta ((instrs.fn f e found).instrs b) := by
      intro _ _ _ _ _ _ _ h; exact h.elim
  live : ∀ e (found : image.entry f = some e) b,
    reach f b → (e.func.blocks b).isSome = true →
    (4,4) ∈ ((instrs.fn f e found).instrs b).map ∨
    isNeutral f b ∨
    (∃ fpOff fpDelta, isEpilogue f b fpOff fpDelta) ∨
    DeadBlock e.func b
  locality : ∀ e, image.entry f = some e →
    ∀ b, reach f b → ∀ body, e.func.blocks b = some body → ExpiryLocal code body

/-- Convenience constructor for ordinary closures (`reach = True`, no neutral
    or epilogue blocks) from a 2-way `live ∨ DeadBlock` proof. -/
theorem RegisteredFor.ofPlain {depthAt : Sym → Nat → Nat} {maxDepth : Nat}
    {member : Sym → Prop} {f : Sym}
    (present : ∃ e, image.entry f = some e)
    (entryDepth : ∀ e, image.entry f = some e → depthAt f e.func.entry = 0)
    (table : ∀ e (found : image.entry f = some e) b, (e.func.blocks b).isSome = true →
      BlockCertificateFor maxDepth depthAt member e.func f b ((instrs.fn f e found).instrs b))
    (live : ∀ e (found : image.entry f = some e) b, (e.func.blocks b).isSome = true →
      (4,4) ∈ ((instrs.fn f e found).instrs b).map ∨ DeadBlock e.func b)
    (locality : ∀ e, image.entry f = some e → ∀ b body, e.func.blocks b = some body → ExpiryLocal code body) :
    RegisteredFor depthAt maxDepth member f where
  present := present
  entryDepth := entryDepth
  table e found b _ present := table e found b present
  live e found b _ present :=
    match live e found b present with
    | .inl hl => .inl hl
    | .inr hd => .inr (.inr (.inr hd))
  locality e found b _ body hbody := locality e found b body hbody

private theorem neutralInstrs_mono {depthAt₁ depthAt₂ : Sym → Nat → Nat} {f : Sym}
    {cm : X86.UserProcess.CodeMap} {d n : Nat} {is : InstrsOn KernelData Target Target.sig n}
    (hd : ∀ k, depthAt₁ f k = depthAt₂ f k)
    (h : NeutralInstrs depthAt₁ f cm d is) :
    NeutralInstrs depthAt₂ f cm d is := by
  induction h with
  | @last _ _ _ _ _ body keep loc =>
    refine .last keep fun v k => ?_
    have hv := loc v k
    cases htr : body.eval (dialect cm) v k <;> simp only [htr] at hv ⊢
    case jump loc' =>
      rcases loc' with ⟨tgt, _, _⟩
      cases tgt <;> simp only [] at hv ⊢
      exact (hd _).symm.trans hv
    all_goals exact hv
  | cons keep _ ih => exact .cons keep ih

/-- Lift `RegisteredFor` to a larger depth bound and member superset (keeping
    `reach`, `isNeutral`, `isEpilogue` unchanged). -/
theorem RegisteredFor.mono {depthAt₁ depthAt₂ : Sym → Nat → Nat} {max₁ max₂ : Nat}
    {m₁ m₂ : Sym → Prop} {f : Sym}
    {reach : Sym → Nat → Prop} {isNeutral : Sym → Nat → Prop}
    {isEpilogue : Sym → Nat → Nat → Nat → Prop}
    (hmax : max₁ ≤ max₂) (hd : ∀ k, depthAt₁ f k = depthAt₂ f k) (hm : ∀ g, m₁ g → m₂ g)
    (h : RegisteredFor depthAt₁ max₁ m₁ f reach isNeutral isEpilogue) :
    RegisteredFor depthAt₂ max₂ m₂ f reach isNeutral isEpilogue where
  present := h.present
  entryDepth e found := (hd e.func.entry).symm.trans (h.entryDepth e found)
  reachClosed := h.reachClosed
  table e found b hreach present hlive hnd := by
    obtain ⟨ds, hcb⟩ := h.table e found b hreach present hlive hnd
    exact ⟨ds, CheckedBlockAt.mono hmax hd hm hcb⟩
  deadJump := h.deadJump
  neutral e found b hreach present hneut := by
    have dn := h.neutral e found b hreach present hneut
    exact ⟨hd b ▸ Nat.le_trans dn.within hmax,
      neutralInstrs_mono hd (hd b ▸ dn.neutral)⟩
  epilogue e found b fpOff fpDelta hreach present hep :=
    EpilogueFpBlock.mono hmax hd hm (h.epilogue e found b fpOff fpDelta hreach present hep)
  live := h.live
  locality := h.locality

/-- Lift an allocator `Registered f` certificate into `RegisteredFor` for any
    enclosing closure whose `depthAt` agrees with `allocatorDepth` on `f`,
    whose `maxDepth ≥ 248`, and whose `reach`/`isNeutral`/`isEpilogue` are
    trivial on `f`. -/
theorem RegisteredFor.ofAllocator {depthAt : Sym → Nat → Nat} {maxDepth : Nat}
    {member : Sym → Prop} {f : Sym}
    {reach : Sym → Nat → Prop} {isNeutral : Sym → Nat → Prop}
    {isEpilogue : Sym → Nat → Nat → Nat → Prop}
    (hmax : 248 ≤ maxDepth)
    (hd : ∀ k, allocatorDepth f k = depthAt f k)
    (hm : ∀ g, g ∈ allocatorNames → member g)
    (hreach : reach f = fun _ => True)
    (hneut : ∀ b, ¬ isNeutral f b)
    (hep : ∀ b fpOff fpDelta, ¬ isEpilogue f b fpOff fpDelta)
    (h : Registered f) :
    RegisteredFor depthAt maxDepth member f reach isNeutral isEpilogue where
  present := h.present
  entryDepth e found := (hd e.func.entry).symm.trans (h.entryDepth e found)
  reachClosed e _ := by rw [hreach]; exact reachClosed_true e.func
  table e found b _ present hlive _ := by
    obtain ⟨ds, hcb⟩ := h.table e found b present hlive
    exact ⟨ds, CheckedBlockAt.mono hmax hd hm hcb⟩
  deadJump _ _ _ _ _ _ _ := DeadJumpOk.vacuous fun b' hdead => by
    rcases hdead with hn | ⟨o, d, he⟩
    · exact hneut b' hn
    · exact hep b' o d he
  neutral _ _ b _ _ hn := (hneut b hn).elim
  epilogue _ _ b o d _ _ he := (hep b o d he).elim
  live e found b _ present :=
    match h.live e found b present with
    | .inl hl => .inl hl
    | .inr hd => .inr (.inr (.inr hd))
  locality e found b _ body hbody := h.locality e found b body hbody

/-- A direct-call closure and the generated layout obligations for its members. -/
structure ClosureNames where
  names : List Sym
  member : Sym → Prop
  names_mem : ∀ f, member f ↔ f ∈ names
  depthAt : Sym → Nat → Nat
  maxDepth : Nat
  maxDepthImage : 0x401000 + maxDepth + 8 ≤ 0x412056
  reach : Sym → Nat → Prop := fun _ _ => True
  isNeutral : Sym → Nat → Prop := fun _ _ => False
  isEpilogue : Sym → Nat → Nat → Nat → Prop := fun _ _ _ _ => False
  registered : ∀ f, member f → RegisteredFor depthAt maxDepth member f reach isNeutral isEpilogue

/-- A closure certificate is kept beside its name list so the PC and write
    obligations cannot silently refer to a different closure. -/
structure Closure where
  names : ClosureNames
  certificate : ClosureCertificate
  certificateMember : ∀ f, names.member f → certificate.Member f

/-- The allocator layout induced by the supplied generic `RegisteredFor`
    proofs. -/
noncomputable def layout (C : Closure) : AllocatorLayout instrs where
  member := C.names.member
  depthAt := C.names.depthAt
  maxDepth := C.names.maxDepth
  maxDepthImage := C.names.maxDepthImage
  reach := C.names.reach
  isNeutral := C.names.isNeutral
  isEpilogue := C.names.isEpilogue
  entryDepth f e member found := (C.names.registered f member).entryDepth e found
  reachClosed f e member found := (C.names.registered f member).reachClosed e found
  retRspLive f e _ found := image_retRspLive f e found
  argRspLive f e _ found := image_argRspLive f e found
  locality f e member found b hreach body hb :=
    (C.names.registered f member).locality e found b hreach body hb
  checked f e found b member hreach present atStart notDead :=
    (C.names.registered f member).table e found b hreach present atStart notDead
  deadJump f e found b member hreach present atStart notDead :=
    (C.names.registered f member).deadJump e found b hreach present atStart notDead
  neutral f e found b member hreach present hneut :=
    (C.names.registered f member).neutral e found b hreach present hneut
  epilogue f e found b fpOff fpDelta member hreach present hep :=
    (C.names.registered f member).epilogue e found b fpOff fpDelta hreach present hep

/-- Every statically reachable block in a caller-supplied closure is classified
    by its generated liveness table. -/
theorem layoutClassifies (C : Closure) : Classifies (layout C) := by
  intro f e found b member hreach present
  exact (C.names.registered f member).live e found b hreach present

/-- The local write-preservation shape used by a closure certificate. It is
    kept in this module so closure users do not depend on a main-row prefix file. -/
def OpKeeps {n} (preserved : KernelData → KernelData → Prop) (op : OpOn KernelData n) : Prop :=
  ∀ args m value k, op.eval Img.code args m = some (value,k) →
    ∀ start, preserved start m → preserved start k

def BodyKeeps {n} (preserved : KernelData → KernelData → Prop) : Body KernelData n → Prop
  | .terminate _ => True
  | .letOp op _ tail => OpKeeps preserved op ∧ BodyKeeps preserved tail

/-- The file-page and writable-memory preservation certificate for a closure. -/
def ClosureWrites (preserved : KernelData → KernelData → Prop) (C : Closure) : Prop :=
  ∀ {f e}, C.names.member f → C.certificate.Member f → Img.image.entry f = some e →
    ∀ b body, e.func.blocks b = some body → BodyKeeps preserved body

/-- The decode/observe obligations attached to one closure member. The fields
    are propositions so each native proof can refine the table with the exact
    decoder and callback equations for its call family. -/
structure DecodeObserveTable (C : Closure) where
  decode : ∀ {f}, f ∈ C.names.names → Prop
  observe : ∀ {f}, f ∈ C.names.names → Prop
  reply : ∀ {f}, f ∈ C.names.names → Prop
  expiry : ∀ {f}, f ∈ C.names.names → Prop

/-! ## Generic closure walk, PC exclusion, receipts, and ranked return -/

/-- A closure walk state records the generic native walk state and the
    certificate's user-PC classification at every running prefix. -/
def WalkedState (C : Closure) {mayFault : Bool} (l : Launch)
    (i : GenericInvocation (layout C) mayFault)
    (now : List Decision) (x : State image) : Prop :=
  GenericWalkState i x ∧
    ∀ {t}, Running x l.tid t → C.certificate.userPC t.fn (atPrefix l now).RIP

theorem WalkedState.userPC (C : Closure) {mayFault : Bool} {l : Launch}
    {i : GenericInvocation (layout C) mayFault} {now : List Decision} {x : State image}
    (state : GenericWalkState i x) (anchor : atPrefix l now = x.machine) (tid : i.tid = l.tid) :
    ∀ {t}, Running x l.tid t → C.certificate.userPC t.fn (atPrefix l now).RIP := by
  intro t current
  rw [← tid] at current
  cases state with
  | user ag run _ _ _ _ active _ =>
    cases current.position.symm.trans run.position
    have mem : C.certificate.Member t.fn := C.certificateMember t.fn active.member
    have pc := C.certificate.runningPC ag run mem
    rw [anchor]
    exact pc
  | pending _ _ call _ _ _ _ _ =>
    cases current.position.symm.trans call.pending.position

theorem WalkedState.location (C : Closure) {mayFault : Bool} {l : Launch}
    {i : GenericInvocation (layout C) mayFault} {now : List Decision} {x : State image}
    (state : WalkedState C l i now x) :
    C.certificate.Location i.tid i.outer x :=
  state.1.location C.certificateMember

/-- The entry-anchored state walk for any registered closure `C`. -/
def Walked (C : Closure) (l : Launch) (entry : List Decision)
    (start : State image) (stack : List (Frame KernelData)) : Prop :=
  ∃ (mayFault : Bool) (i : GenericInvocation (layout C) mayFault),
    i.tid = l.tid ∧ i.outer = stack ∧ i.sp = rsp start.machine ∧
    ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
      WalkedState C l i now x ∧ atPrefix l entry = start.machine

theorem Walked.toGeneric {C : Closure} {l entry start stack}
    (w : Walked C l entry start stack) : GenericWalked (layout C) l entry start stack := by
  obtain ⟨mayFault, i, tid, outer, sp, states⟩ := w
  exact ⟨mayFault, i, tid, outer, sp, fun inside => ⟨(states inside).1.1, (states inside).2⟩⟩

theorem Walked.ofGeneric {C : Closure} {l entry start stack}
    (w : GenericWalked (layout C) l entry start stack) : Walked C l entry start stack := by
  obtain ⟨mayFault, i, tid, outer, sp, states⟩ := w
  refine ⟨mayFault, i, tid, outer, sp, fun inside => ?_⟩
  obtain ⟨st, anchor⟩ := states inside
  exact ⟨⟨st, WalkedState.userPC C st inside.physical.2 tid⟩, anchor⟩

theorem Walked.stackBound {C : Closure} {l entry start stack}
    (w : Walked C l entry start stack) : AllocatorStackBound l instrs entry start stack :=
  w.toGeneric.stackBound

theorem Walked.agrees {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (inside : AllocatorInterior l instrs entry start stack now x) :
    Agrees instrs.lifting x :=
  w.toGeneric.agrees inside

theorem Walked.onlyTask {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (inside : AllocatorInterior l instrs entry start stack now x) :
    OnlyTask x.machine l.tid :=
  w.toGeneric.onlyTask inside

theorem Walked.callFacts {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (inside : AllocatorInterior l instrs entry start stack now x) :
    CallFacts x.machine.external :=
  w.toGeneric.callFacts inside

theorem Walked.runningMember {C : Closure} {l entry start stack now x t}
    (w : Walked C l entry start stack) (inside : AllocatorInterior l instrs entry start stack now x)
    (run : Running x l.tid t) : C.names.member t.fn :=
  w.toGeneric.runningMember inside run

theorem Walked.runningReach {C : Closure} {l entry start stack now x t}
    (w : Walked C l entry start stack) (inside : AllocatorInterior l instrs entry start stack now x)
    (run : Running x l.tid t) : C.names.reach t.fn t.label :=
  w.toGeneric.runningReach inside run

theorem Walked.runningLocal {C : Closure} {l entry start stack now x t}
    (w : Walked C l entry start stack) (inside : AllocatorInterior l instrs entry start stack now x)
    (run : Running x l.tid t) : ExpiryLocal code t.cursor.body :=
  w.toGeneric.runningLocal inside run

theorem Walked.location {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (inside : AllocatorInterior l instrs entry start stack now x) :
    C.certificate.Location l.tid stack x :=
  w.toGeneric.location inside C.certificateMember

theorem Walked.interiorPC {C : Closure} {l entry start stack}
    (w : Walked C l entry start stack) : C.certificate.InteriorPC l entry start stack :=
  w.toGeneric.interiorPC C.certificateMember

theorem Walked.firstRet {C : Closure} {l entry start stack f}
    {S : CallsSpec false} {c : S.Ctx} {args t}
    (w : Walked C l entry start stack)
    (contract : SatisfiesCalls image f S) (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs)) :
    FirstRetPost l entry start stack S c :=
  genericFirstRet_of_walk contract pre enter run only w.toGeneric noExit stable

theorem Walked.rankedReturn {C : Closure} {l entry start stack f}
    {S : CallsSpec false} {c : S.Ctx} {args t} {Trace : List (KernelState × Decision) → Prop}
    (w : Walked C l entry start stack)
    (contract : SatisfiesCalls image f S) (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (tracePrefix : ∀ o a b, S.post c o (a ++ b) → Trace a)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs))
    (reindex : ∀ o rs seen, S.post c o rs → Trace seen → S.post c o seen) :
    GenericRankedReturn l entry start stack S c :=
  genericRankedReturn_of_walk contract pre enter run only w.toGeneric tracePrefix noExit stable reindex

theorem Walked.rankedReturnLogged {C : Closure} {l entry start stack f}
    {S : CallsSpec false} {c : S.Ctx} {args t}
    (w : Walked C l entry start stack)
    (contract : SatisfiesCalls image f S) (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs)) :
    GenericRankedReturnLogged l entry start stack S c :=
  genericRankedReturnLogged_of_walk contract pre enter run only w.toGeneric noExit stable

/-- A closure whose `userPC` excludes the three public heap entry points
    (`malloc = 0x40639d`, `calloc = 0x406040`, `free = 0x406127`) never enters
    a public heap call at any interior prefix (user or pending-syscall). -/
def ExcludesHeapEntries (C : Closure) : Prop :=
  ∀ f pc, C.certificate.userPC f pc → pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x406127

theorem Walked.notHeapEntry {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (excl : ExcludesHeapEntries C)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    ¬ OrdinaryTravel.HeapEntry l now := by
  rintro ⟨pc, n, atPc, req⟩
  have ripEq : (atPrefix l now).RIP = pc := atPc.rip
  have hne : pc ≠ 0x40639d ∧ pc ≠ 0x406040 ∧ pc ≠ 0x406127 := by
    cases loc : w.location inside with
    | user run _ =>
      have hpc := (w.interiorPC inside).2 run
      rw [ripEq] at hpc
      exact excl _ pc hpc
    | pending _ _ _ kpc =>
      have hk : pc = Machine.syscallEntry :=
        ripEq.symm.trans ((congrArg (fun s : KernelState => s.RIP) inside.physical.2).trans kpc)
      rw [hk]
      decide
  unfold publicRequest at req
  simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte] at req
  exact nomatch req

theorem Walked.prefix_of_interior {l entry start stack now x}
    (inside : AllocatorInterior l instrs entry start stack now x) : entry <+: now := by
  induction inside with
  | entryState _ _ => exact List.prefix_refl _
  | step _ _ _ ih => exact ih.trans ⟨_, rfl⟩

/-- Every interior prefix of a heap-excluding closure satisfies
    `OrdinaryTravel.NoEntry l entry now`. -/
theorem Walked.noEntry {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (excl : ExcludesHeapEntries C)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    OrdinaryTravel.NoEntry l entry now := by
  induction inside with
  | entryState _ _ =>
    intro ds h1 h2 lt
    exact (Nat.not_lt_of_ge h1.length_le lt).elim
  | @step prev x' y d prior _ _ ih =>
    intro ds h1 h2 lt
    simp only [List.length_append, List.length_singleton] at lt
    have lePrev : ds <+: prev :=
      List.prefix_of_prefix_length_le h2 ⟨[d], rfl⟩ (by omega)
    by_cases heq : ds.length = prev.length
    · obtain rfl := lePrev.eq_of_length_le (by omega)
      exact w.notHeapEntry excl prior
    · exact ih ds h1 lePrev (by omega)

/-- `OrdinaryTravel.NoEntry` also extends across one final step `d` (such as
    the matching RET `.run i`), because strict prefixes of `now ++ [d]` are
    all prefixes of `now`. -/
theorem Walked.noEntry_next {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (excl : ExcludesHeapEntries C)
    (inside : AllocatorInterior l instrs entry start stack now x) (d : Decision) :
    OrdinaryTravel.NoEntry l entry (now ++ [d]) := by
  intro ds h1 h2 lt
  simp only [List.length_append, List.length_singleton] at lt
  have leNow : ds <+: now := List.prefix_of_prefix_length_le h2 ⟨[d], rfl⟩ (by omega)
  by_cases heq : ds.length = now.length
  · obtain rfl := leNow.eq_of_length_le (by omega)
    exact w.notHeapEntry excl inside
  · exact w.noEntry excl inside ds h1 leNow (by omega)

theorem Walked.walkReceipts_of_noEntry {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (excl : ExcludesHeapEntries C)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    CallLegs.WalkReceipts l now entry now :=
  .gap (Walked.prefix_of_interior inside) (w.noEntry excl inside)

theorem Walked.walkReceipts_next_of_noEntry {C : Closure} {l entry start stack now x}
    (w : Walked C l entry start stack) (excl : ExcludesHeapEntries C)
    (inside : AllocatorInterior l instrs entry start stack now x) (d : Decision) :
    CallLegs.WalkReceipts l (now ++ [d]) entry (now ++ [d]) :=
  .gap ((Walked.prefix_of_interior inside).trans ⟨[d], rfl⟩) (w.noEntry_next excl inside d)

/-! ## Generic admitted walk theorems -/

/-- General admitted walk for any registered closure `C`, supporting
    `CallsSpec mayFault`, frame-pointer epilogues (`fpAt`), and any returning
    syscall family (`replyOk`). -/
theorem stdio_admitted_walk_mayFault (C : Closure) {f : Sym} {mayFault : Bool}
    {S : CallsSpec mayFault} {c : S.Ctx}
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {args : Values Value Reg.count}
    {t : Thread KernelData}
    (member : f ∈ C.names.names) (contract : SatisfiesCalls image f S)
    (pre : S.pre c args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (noFault : mayFault = true → ∀ u rs, ¬ S.fault instrs.knows c l.tid u rs)
    (fpAt : ∀ {x u}, Agrees instrs.lifting x → Running x l.tid u →
      Active (layout C) (rsp start.machine) stack u x.machine →
      Callers (layout C).member stack u.stack →
      EpilogueFpAt (layout C) (rsp start.machine) stack u x.machine)
    (replyOk : ∀ {n acc x z g site cont stk regs answers u},
      Agrees instrs.lifting x → PendingCall x l.tid g site cont stk regs →
      CallFacts x.machine.external →
      (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c stack l.tid genericRecordReply []) n
        (acc ++ genericRecordReply x.machine (.reply answers)) u →
      rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + C.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked C l entry start stack :=
  Walked.ofGeneric (generic_admitted_walk (layoutClassifies C) contract
    ((C.names.names_mem f).mpr member) pre quiet kvm noExit noFault fpAt replyOk
    enter ag run only floor sockets zombies)

/-- Generic admitted-walk statement for any registered closure `C` and any
    returning `CallsSpec false` (arbitrary syscall family + optional epilogue
    frame-pointer invariant). -/
def stdio_admitted_walk (C : Closure) : Prop :=
  ∀ {f : Sym} {S : CallsSpec false} {c : S.Ctx}
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {args : Values Value Reg.count}
    {t : Thread KernelData},
    f ∈ C.names.names → SatisfiesCalls image f S →
    (∀ c' args' k', S.pre c' args' k' → CurrentQuiet k' ∧ NoKvm k') →
    (∀ {x u}, Agrees instrs.lifting x → Running x l.tid u →
      Active (layout C) (rsp start.machine) stack u x.machine →
      Callers (layout C).member stack u.stack →
      EpilogueFpAt (layout C) (rsp start.machine) stack u x.machine) →
    (∀ {n acc x z g site cont stk regs answers u},
      Agrees instrs.lifting x → PendingCall x l.tid g site cont stk regs →
      CallFacts x.machine.external →
      (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c stack l.tid genericRecordReply []) n
        (acc ++ genericRecordReply x.machine (.reply answers)) u →
      rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external) →
    S.pre c args start.machine.external →
    (∀ tid u rs, ¬ S.exit c tid u rs) →
    Thread.enterFn image f args start.machine.external stack = some t →
    Agrees instrs.lifting start → Running start l.tid t → OnlyTask start.machine l.tid →
    0x401000 + C.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat →
    (∀ id, start.machine.external.socket? id = none) →
    NoExternalZombie start.machine.external →
    Walked C l entry start stack

/-- Universal proof of `stdio_admitted_walk C` for any registered closure `C`. -/
theorem stdio_admitted_walk_of_contract (C : Closure) : stdio_admitted_walk C := by
  intro f S c l entry start stack args t member contract environment fpAt replyOk
    pre noExit enter ag run only floor sockets zombies
  obtain ⟨quiet, kvm⟩ := environment c args _ pre
  exact stdio_admitted_walk_mayFault C member contract pre quiet kvm (noExit l.tid)
    (fun h => by cases h) fpAt replyOk enter ag run only floor sockets zombies

/-- Specialization of `stdio_admitted_walk_of_contract` for closures without
    frame-pointer epilogue blocks whose replies satisfy a per-reply invariant `R`
    (covering `read`, `readv`, `write`, `writev`, `lseek`, `open`, `close`,
    `fcntl`, `ioctl`, `brk`, `mmap`, `mprotect`, `munmap`, `futex`). -/
theorem stdio_admitted_walk_of_trace (C : Closure)
    (noEp : ∀ f b fpOff fpDelta, ¬ C.names.isEpilogue f b fpOff fpDelta)
    {f : Sym} {S : CallsSpec false} {c : S.Ctx}
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {args : Values Value Reg.count}
    {t : Thread KernelData} {R : KernelState × Decision → Prop}
    (member : f ∈ C.names.names) (contract : SatisfiesCalls image f S)
    (environment : ∀ c' args' k', S.pre c' args' k' → CurrentQuiet k' ∧ NoKvm k')
    (trace : ∀ o rs, S.post c o rs → ∀ r ∈ rs, R r)
    (preserves : ∀ {x z g site cont stk regs answers u},
      Agrees instrs.lifting x → PendingCall x l.tid g site cont stk regs →
      CallFacts x.machine.external →
      (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [] →
      Running z l.tid u → R (x.machine, .reply answers) →
      rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external)
    (pre : S.pre c args start.machine.external)
    (noExit : ∀ tid u rs, ¬ S.exit c tid u rs)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + C.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked C l entry start stack :=
  stdio_admitted_walk_of_contract C member contract environment
    (fun _ _ _ _ => EpilogueFpAt.vacuous noEp)
    (replyOk_of_trace trace (noExit l.tid) (fun h => by cases h) preserves)
    pre noExit enter ag run only floor sockets zombies

/-- Specialization of `stdio_admitted_walk_of_contract` for allocator-only
    (`HeapTrace`) closures without frame-pointer epilogues. -/
theorem stdio_admitted_walk_of_heapTrace (C : Closure)
    (noEp : ∀ f b fpOff fpDelta, ¬ C.names.isEpilogue f b fpOff fpDelta)
    {f : Sym} {S : CallsSpec false} {c : S.Ctx}
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {args : Values Value Reg.count}
    {t : Thread KernelData}
    (member : f ∈ C.names.names) (contract : SatisfiesCalls image f S)
    (environment : ∀ c' args' k', S.pre c' args' k' → CurrentQuiet k' ∧ NoKvm k')
    (traces : ∀ c', ∃ selected rule, ∀ o rs, S.post c' o rs → HeapTrace selected rule rs)
    (pre : S.pre c args start.machine.external)
    (noExit : ∀ tid u rs, ¬ S.exit c tid u rs)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + C.names.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    Walked C l entry start stack := by
  obtain ⟨selected, rule, htrace⟩ := traces c
  exact stdio_admitted_walk_of_contract C member contract environment
    (fun _ _ _ _ => EpilogueFpAt.vacuous noEp)
    (replyOk_of_heapTrace htrace (noExit l.tid))
    pre noExit enter ag run only floor sockets zombies

/-! ## Generic scoped rank, motion, expiry invariant, and scoped handoff -/

/-- Ordinary decisions left in a closed library call, including the final RET.
    Generalizes `Cleanup.AllocatorRank` to any registered closure. -/
inductive ScopedRank (l : Launch) (S : CallsSpec false) (c : S.Ctx) (stack : List (Frame KernelData)) :
    Nat → List (KernelState × Decision) → State image → Prop where
  | running {n acc x u} (ag : Agrees instrs.lifting x) (run : Running x l.tid u) (alone : OnlyTask x.machine l.tid)
      (suffix : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc u) :
      ScopedRank l S c stack (n + 1) acc x
  | pending {n acc x args fn f site cont frames ready regs mem} (keeps : ExpiryKeeps ready)
      (call : CallAt instrs.lifting l.tid args fn f site cont frames ready x regs mem)
      (answers : ∀ y regs m, CallAt instrs.lifting l.tid args fn f site cont frames ready y regs m →
        ReplyEvery instrs.knows l.tid y)
      (resume : ∀ y regs m a z u, CallAt instrs.lifting l.tid args fn f site cont frames ready y regs m →
        (linuxUserVM image instrs.knows).step y (.reply a) = .next z [] → Running z l.tid u →
        CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n
          (acc ++ ReplyHistory y.machine (.reply a)) u) :
      ScopedRank l S c stack (n + 2) acc x

theorem ScopedRank.positive {l S c stack n acc x} (h : ScopedRank l S c stack n acc x) : 0 < n := by
  cases h <;> omega

private theorem ScopedRank.facts {l S c stack n acc x}
    (h : ScopedRank l S c stack n acc x) (reads : PendingReadOpen x.machine l.tid)
    (calls : PendingCallAllowed x.machine l.tid) :
    StateFacts x.machine l.tid := by
  cases h with
  | running ag run _ _ => exact StateFacts.of_running ag run
  | pending _ call _ _ => exact StateFacts.of_pendingCall_reads call.pending reads calls

theorem ScopedRank.agrees {l S c stack n acc x} (h : ScopedRank l S c stack n acc x) :
    Agrees instrs.lifting x := by
  cases h with
  | running ag _ _ _ => exact ag
  | pending _ call _ _ => exact call.agrees

theorem ScopedRank.expiry {l entry start stack S c now x y n acc file answers}
    (checked : GenericRankedReturn l entry start stack S c)
    (inside : AllocatorInterior l instrs entry start stack now x)
    (rank : ScopedRank l S c stack n acc x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    ScopedRank l S c stack n acc y := by
  cases rank with
  | running ag run alone suffix =>
    obtain ⟨ag', run', alone', suffix'⟩ := checked.running inside ag run alone suffix go
    exact .running ag' run' alone' suffix'
  | pending keeps call every resume =>
    rcases call.agrees.trigger_every file answers with rejected | ⟨_, _, _, time, found, target, armed, fired, _⟩
    · rw [rejected] at go; contradiction
    rw [fired] at go
    cases go
    exact .pending keeps (call.expired instrs keeps time found target armed) every resume

theorem ScopedRank.expiryLogged {l entry start stack S c now x y n acc file answers}
    (checked : GenericRankedReturnLogged l entry start stack S c)
    (inside : AllocatorInterior l instrs entry start stack now x)
    (log : NativeReplies l entry now acc)
    (rank : ScopedRank l S c stack n acc x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    ScopedRank l S c stack n acc y := by
  cases rank with
  | running ag run alone suffix =>
    obtain ⟨ag', run', alone', suffix'⟩ := checked.running inside log ag run alone suffix go
    exact .running ag' run' alone' suffix'
  | pending keeps call every resume =>
    rcases call.agrees.trigger_every file answers with rejected | ⟨_, _, _, time, found, target, armed, fired, _⟩
    · rw [rejected] at go; contradiction
    rw [fired] at go
    cases go
    exact .pending keeps (call.expired instrs keeps time found target armed) every resume

/-- A productive ordinary decision either returns to the caller or strictly
    decreases the invocation's rank while staying in `AllocatorInterior`. -/
def ScopedMove (l : Launch) (S : CallsSpec false) (c : S.Ctx) (entry : List Decision)
    (start : State image) (stack : List (Frame KernelData))
    (stop : List Decision → State image → Prop)
    (now : List Decision) (x : State image) (n : Nat) (acc : List (KernelState × Decision))
    (d : Decision) : Prop :=
  Engine.step P x.machine d = .reject ∨
    (∃ tid, d = .schedule tid ∧ (linuxUserVM image instrs.knows).step x d = .next x []) ∨
    ∃ y, (linuxUserVM image instrs.knows).step x d = .next y [] ∧
      ((∃ a, d = .reply a) ∨ y.machine.external.openFiles = x.machine.external.openFiles) ∧
      (stop (now ++ [d]) y ∨ ∃ k < n, AllocatorInterior l instrs entry start stack (now ++ [d]) y ∧
        ScopedRank l S c stack k (replyAfter acc x.machine d) y)

/-- Step-level classification of ordinary (non-external) decisions inside any
    registered closure, checking the first physical RET via `FirstRetPost` so
    `AllocatorInterior` is strictly preserved across every non-RET step. -/
theorem ScopedRank.ordinary {l S c entry start stack now x n acc stop}
    (inside : AllocatorInterior l instrs entry start stack now x)
    (replies : NativeReplies l entry now acc)
    (first : FirstRetPost l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (replyAdv : ∀ a y, (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] → Advance x.machine)
    (rank : ScopedRank l S c stack n acc x)
    (finish : ∀ {u o}, Agrees instrs.lifting x → Running x l.tid u →
      ReturnThread image stack o u → S.post c o acc →
      ∃ v, Thread.ret image stack o = .next v ∧
        ∀ i y, (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
          Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          stop (now ++ [.run i]) y) :
    Advance x.machine ∧ ∀ d, NoOutsidePipeActions d → ¬ External d → ScopedMove l S c entry start stack stop now x n acc d := by
  cases rank with
  | @running steps _ _ u ag run alone suffix =>
    by_cases last : ∃ o, ReturnThread image stack o u
    · obtain ⟨o, ret⟩ := last
      obtain ⟨v, pop, back⟩ := finish ag run ret (first inside replies run ret)
      have inst := ret.step.trans pop
      obtain ⟨_, enabled, _⟩ := instrs.run_step inst ag run {}
      refine ⟨advanceOfProductive (step_next enabled).1 rfl, ?_⟩
      intro d passive other
      rcases ag.lone_running instrs run alone inst d with reject | ⟨rfl, sched⟩ |
        ⟨i, y, rfl, go, hr, ha, ho, same⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact .inl (step_reject.mp reject)
      · exact .inr (.inl ⟨_, rfl, sched⟩)
      · exact .inr (.inr ⟨y, go, .inr same.openFiles, .inl (back i y go ha hr ho)⟩)
      all_goals first | exact (other trivial).elim | exact passive.elim
    have before (i) : ¬ AllocatorRetDecision l stack x (.run i) := by
      rintro ⟨_, t, o, _, active, ret⟩
      cases run.position.symm.trans active.position
      exact last ⟨o, ret⟩
    cases suffix with
    | stop endAt =>
      rcases endAt.returnOrStop with ⟨o, _, ret, _⟩ | ⟨_, rs, exit, _⟩
      · exact (last ⟨o, ret⟩).elim
      · exact (noExit _ rs exit).elim
    | step inst tail =>
      obtain ⟨_, enabled, _⟩ := instrs.run_step inst ag run {}
      refine ⟨advanceOfProductive (step_next enabled).1 rfl, ?_⟩
      intro d passive other
      rcases ag.lone_running instrs run alone inst d with reject | ⟨rfl, sched⟩ |
        ⟨i, y, rfl, go, hr, ha, ho, same⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact .inl (step_reject.mp reject)
      · exact .inr (.inl ⟨_, rfl, sched⟩)
      · exact .inr (.inr ⟨y, go, .inr same.openFiles,
          .inr ⟨_, Nat.lt_succ_self _, inside.step (before i) go, .running ha hr ho tail⟩⟩)
      all_goals first | exact (other trivial).elim | exact passive.elim
    | @call m _ t args store f fn site cont frames pred keep inst sys ready every tail =>
      obtain ⟨_, enabled, _⟩ := ag.run_call instrs run inst sys {}
      refine ⟨advanceOfProductive (step_next enabled).1 rfl, ?_⟩
      intro d passive other
      rcases ag.lone_call instrs run alone inst sys d with reject | ⟨rfl, sched⟩ |
        ⟨i, y, rfl, go, ha, ho, phase, regs, pending, number, values⟩ |
        ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact .inl (step_reject.mp reject)
      · exact .inr (.inl ⟨_, rfl, sched⟩)
      · obtain ⟨task, found, user⟩ := run.user
        have stored := ((ag.tasks l.tid _ run.position).user found user).2.2.2.2.2
        have atCall : CallAt instrs.lifting l.tid args fn f site cont frames pred y regs x.machine.external :=
          ⟨ha, pending, number, values, ho, stored ▸ ready, phase⟩
        have hfiles : y.machine.external.openFiles = x.machine.external.openFiles := by
          obtain ⟨_, _, _, _, _, heq⟩ := phase
          rw [heq]; rfl
        exact .inr (.inr ⟨y, go, .inr hfiles,
          .inr ⟨m + 2, Nat.lt_succ_self _, inside.step (before i) go, .pending keep atCall every tail⟩⟩)
      all_goals first | exact (other trivial).elim | exact passive.elim
  | @pending m _ _ args fn f site cont frames pred regs mem keep call every tail =>
    obtain ⟨a₀, z₀, enabled⟩ := (every _ _ _ call).some
    refine ⟨replyAdv a₀ z₀ enabled, ?_⟩
    intro d passive other
    rcases call.pending.any call.agrees d with reject | ⟨rfl, sched⟩ | ⟨a, rfl⟩ |
      ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .inl (step_reject.mp reject)
    · exact .inr (.inl ⟨_, rfl, sched⟩)
    · rcases (every _ _ _ call).every a with reject | ⟨z, u, go, run, solo, _⟩
      · exact .inl (step_reject.mp reject)
      have before : ¬ AllocatorRetDecision l stack x (.reply a) := by
        rintro ⟨_, _, _, bad, _⟩; cases bad
      exact .inr (.inr ⟨z, go, .inl ⟨a, rfl⟩,
        .inr ⟨m + 1, Nat.lt_succ_self _, inside.step before go,
          .running (call.agrees.of_step instrs.runRule go) run solo (tail _ _ _ a z u call go run)⟩⟩)
    all_goals first | exact (other trivial).elim | exact passive.elim

/-- A zero-reserve `ExpiryInvariant` for states that already satisfy `stop`
    (for example, whole-row calls where `stop` holds immediately at the
    post-RET state). -/
def trivialStopExpiry (l : Launch) (stop : KernelState → Prop)
    (stopTrigger : ∀ {s file answers t}, stop s →
      Engine.step P s (.trigger file answers) = .next t [] → stop t)
    (stopCount : ∀ {s d t es}, stop s → (∀ file answers, d ≠ .trigger file answers) →
      Engine.step P s d = .next t es → armedCount t.external ≤ armedCount s.external) :
    ExpiryInvariant l stop where
  live s _ := stop s
  facts h before := (before h).elim
  turn h := .inl h
  count h plain go := stopCount h plain go
  expiry h go := stopTrigger h go

/-- Closure-local obligations needed to build an `ExpiryInvariant l stop`
    covering every interior state of any registered closure `C` through any
    number of timer expiries. Generalizes `Cleanup.FreeExpiryFrame`. -/
structure ScopedExpiryFrame (l : Launch) (S : CallsSpec false) (c : S.Ctx)
    (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (stop : KernelState → Prop) (reserve : Nat)
    (I : List Decision → State image → Prop) : Prop where
  safe : ∀ {now x}, AllocatorInterior l instrs entry start stack now x → I now x →
    Safe l.initial x.machine l.tid l.ports
  keep : ∀ {now x d y}, AllocatorInterior l instrs entry start stack now x → I now x →
    (linuxUserVM image instrs.knows).step x d = .next y [] →
    AllocatorInterior l instrs entry start stack (now ++ [d]) y → I (now ++ [d]) y
  observe : ∀ {now x d y}, AllocatorInterior l instrs entry start stack now x → I now x →
    (linuxUserVM image instrs.knows).step x d = .next y [] → Observed l x.machine d
  replyAdvance : ∀ {now x a y}, AllocatorInterior l instrs entry start stack now x → I now x →
    (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] → Advance x.machine :=
    fun _ _ go => advanceOfProductive (step_next go).1 rfl
  replyArmed : ∀ {now x a y}, AllocatorInterior l instrs entry start stack now x → I now x →
    (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] →
    armedCount y.machine.external ≤ armedCount x.machine.external
  returned : ∀ {now x acc u o}, AllocatorInterior l instrs entry start stack now x → I now x →
    NativeReplies l entry now acc → Agrees instrs.lifting x → Running x l.tid u →
    ReturnThread image stack o u → S.post c o acc →
    ∃ v, Thread.ret image stack o = .next v ∧
      ∀ i y, (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
        Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
        ExpiryContinuation l stop y.machine reserve
  /-- A pending `read` or `readv` names an open descriptor (`StateFacts.reads`). -/
  reads : ∀ {now x}, AllocatorInterior l instrs entry start stack now x → I now x →
    ¬ stop x.machine → PendingReadOpen x.machine l.tid
  /-- A pending call meets the completed-call rules (`StateFacts.calls`). -/
  calls : ∀ {now x}, AllocatorInterior l instrs entry start stack now x → I now x →
    ¬ stop x.machine → PendingCallAllowed x.machine l.tid

private def ScopedLive (l : Launch) (S : CallsSpec false) (c : S.Ctx)
    (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (stop : KernelState → Prop) (reserve : Nat)
    (I : List Decision → State image → Prop) (s : KernelState) (n : Nat) : Prop :=
  (∃ tail : ExpiryInvariant l stop, tail.live s n) ∨
    ∃ now x acc ordinary, n = reserve + ordinary ∧ x.machine = s ∧
      AllocatorInterior l instrs entry start stack now x ∧
      I now x ∧ NativeReplies l entry now acc ∧ ScopedRank l S c stack ordinary acc x

private theorem unitProductive (d : Decision) : Ladder.productive [d] ≤ 1 := by
  cases d <;> simp [Ladder.productive]

/-- Generic `ExpiryInvariant` for any registered closure `C` and any returning
    syscall family. -/
def ScopedExpiryFrame.invariant {C : Closure} {l S c entry start stack stop reserve I}
    (frame : ScopedExpiryFrame l S c entry start stack stop reserve I)
    (walk : Walked C l entry start stack)
    (ranked : GenericRankedReturn l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs) :
    ExpiryInvariant l stop where
  live := ScopedLive l S c entry start stack stop reserve I
  facts := by
    rintro s n (⟨tail, live⟩ | ⟨_, x, _, _, _, rfl, inside, hist, _, rank⟩) before
    · exact tail.facts live before
    · exact rank.facts (frame.reads inside hist before) (frame.calls inside hist before)
  turn := by
    rintro s n (⟨tail, done_⟩ | ⟨now, x, acc, n, rfl, rfl, inside, hist, log, rank⟩)
    · rcases tail.turn done_ with done_ | ⟨safe, advance, steps⟩
      · exact .inl done_
      refine .inr ⟨safe, advance, fun d plain passive => ?_⟩
      have step := steps d plain passive
      by_cases reject : RejectExternal d = true
      · simpa only [ite_eq_left reject] using step
      rw [ite_eq_right reject] at step ⊢
      exact step.extend (extra := 0) (fun _ _ h => .inl ⟨tail, h⟩)
    have motion := rank.ordinary (stop := fun _ y => ExpiryContinuation l stop y.machine reserve)
      inside log ranked.post noExit (fun a y go => frame.replyAdvance inside hist go)
      (frame.returned inside hist log)
    refine .inr ⟨frame.safe inside hist, motion.1, ?_⟩
    intro d nontrigger passive
    by_cases ext : RejectExternal d = true
    · rw [ite_eq_left ext]
      have cf := walk.callFacts inside
      cases d <;> first | contradiction | exact engine_reap_noExternalZombie _ cf.zombies |
        exact engine_network_absent _ _ (cf.socketAbsent _)
    rw [ite_eq_right ext]
    have other : ¬ External d := by
      cases d <;> try exact id
      case trigger f a => exact (nontrigger f a rfl).elim
      all_goals contradiction
    rcases motion.2 d passive other with rejected | ⟨tid, rfl, sched⟩ | ⟨y, go, _, done_ | ⟨k, lt, remains, rest⟩⟩
    · simp [Step, rejected]
    · have live : ¬ AllocatorRetDecision l stack x (.schedule tid) := by rintro ⟨_, _, _, bad, _⟩; cases bad
      have remains := inside.step live sched
      simp only [Step, (step_next sched).1, Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none,
        Bool.false_eq_true, ite_false]
      exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt], .inl trivial, reserve + n,
        .inr ⟨_, x, acc, n, rfl, rfl, remains, frame.keep inside hist sched remains, log.step _, rank⟩,
        by simp [Ladder.productive]⟩
    · have seen := frame.observe inside hist go
      simp only [Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none,
        Bool.false_eq_true, ite_false]
      obtain ⟨tail, j, live, room⟩ := done_
      exact ⟨seen.1, seen.2, .inl trivial, j, .inl ⟨tail, live⟩,
        by have := unitProductive d; have := rank.positive; omega⟩
    · have seen := frame.observe inside hist go
      have next := log.step d
      rw [inside.physical.2] at next
      simp only [Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil, Option.isSome_none,
        Bool.false_eq_true, ite_false]
      exact ⟨seen.1, seen.2, .inl trivial, reserve + k,
        .inr ⟨_, y, _, k, rfl, rfl, remains, frame.keep inside hist go remains, next, rest⟩,
        by have := unitProductive d; omega⟩
  count := by
    rintro s n d y es (⟨tail, done_⟩ | ⟨now, x, acc, n, rfl, rfl, inside, hist, log, rank⟩) plain go
    · exact tail.count done_ plain go
    · by_cases external_ : External d
      · have cf := walk.callFacts inside
        have rejected : Engine.step P x.machine d = .reject := by
          cases d <;> try contradiction
          case trigger f a => exact (plain f a rfl).elim
          case reapExternal pid => exact engine_reap_noExternalZombie pid cf.zombies
          case network id event => exact engine_network_absent id event (cf.socketAbsent id)
        rw [rejected] at go; contradiction
      have motion := rank.ordinary (stop := fun _ z => ExpiryContinuation l stop z.machine reserve)
        inside log ranked.post noExit (fun a z step => frame.replyAdvance inside hist step)
        (frame.returned inside hist log)
      rcases motion.2 d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next go) external_ with rejected | ⟨_, rfl, scheduled⟩ | ⟨z, moved, replyOrSame, _⟩
      · rw [rejected] at go; contradiction
      · rw [(step_next scheduled).1] at go
        cases go; exact Nat.le_refl _
      · rw [(step_next moved).1] at go
        cases go
        rcases replyOrSame with ⟨a, rfl⟩ | files
        · exact frame.replyArmed inside hist moved
        · simp only [armedCount, armedTimers, files, Nat.le_refl]
  expiry := by
    rintro s n f a y (⟨tail, done_⟩ | ⟨now, x, acc, n, rfl, rfl, inside, hist, log, rank⟩) go
    · exact .inl ⟨tail, tail.expiry done_ go⟩
    rcases rank.agrees.trigger_every f a with rejected | ⟨_, _, _, _, _, _, _, fired, _⟩
    · rw [step_reject.mp rejected] at go; contradiction
    have eqn := (step_next fired).1
    rw [go] at eqn
    cases eqn
    have prior : ¬ AllocatorRetDecision l stack x (.trigger f a) := by rintro ⟨_, _, _, bad, _⟩; cases bad
    exact .inr ⟨_, _, acc, n, rfl, rfl, inside.step prior fired,
      frame.keep inside hist fired (inside.step prior fired), log.step _, rank.expiry ranked inside fired⟩

theorem ScopedExpiryFrame.continuation {C : Closure} {l S c entry start stack stop reserve I}
    {now x n acc b} (frame : ScopedExpiryFrame l S c entry start stack stop reserve I)
    (walk : Walked C l entry start stack)
    (ranked : GenericRankedReturn l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (inside : AllocatorInterior l instrs entry start stack now x) (hist : I now x)
    (log : NativeReplies l entry now acc) (rank : ScopedRank l S c stack n acc x)
    (room : reserve + n + armedCount x.machine.external ≤ b) :
    ExpiryContinuation l stop x.machine b :=
  ⟨frame.invariant walk ranked noExit, reserve + n,
    .inr ⟨now, x, acc, n, rfl, rfl, inside, hist, log, rank⟩, room⟩

theorem ScopedExpiryFrame.externalStep {C : Closure} {l S c entry start stack stop reserve I}
    {now x n acc b d} (frame : ScopedExpiryFrame l S c entry start stack stop reserve I)
    (walk : Walked C l entry start stack)
    (ranked : GenericRankedReturn l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (inside : AllocatorInterior l instrs entry start stack now x) (hist : I now x)
    (log : NativeReplies l entry now acc) (rank : ScopedRank l S c stack n acc x)
    (room : reserve + n + armedCount x.machine.external ≤ b + 1) (external_ : External d) :
    Engine.step P x.machine d = .reject ∨
      ∃ f a y, d = .trigger f a ∧ (linuxUserVM image instrs.knows).step x d = .next y [] ∧
        ExpiryContinuation l stop y.machine b := by
  have cf := walk.callFacts inside
  cases d with
  | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid cf.zombies)
  | network id ev => exact .inl (engine_network_absent id ev (cf.socketAbsent id))
  | trigger f a =>
    rcases rank.agrees.trigger_every f a with rejected | ⟨_, _, _, _, _, _, _, fired, spent⟩
    · exact .inl (step_reject.mp rejected)
    have before : ¬ AllocatorRetDecision l stack x (.trigger f a) := by
      rintro ⟨_, _, _, bad, _⟩; cases bad
    exact .inr ⟨f, a, _, rfl, fired,
      frame.continuation walk ranked noExit (inside.step before fired)
        (frame.keep inside hist fired (inside.step before fired))
        (log.step _) (rank.expiry ranked inside fired) (by omega)⟩
  | _ => contradiction

/-- Sound, invocation-scoped native handoff for nested library calls
    (`fopen`, `fread`, `fclose`, `malloc`, `free`, etc.). Every obligation is
    scoped to `AllocatorInterior` plus the single RET transition into
    `IndexedResume`, so post-RET caller instructions never contradict callee
    closure invariants (such as `OrdinaryTravel.NoEntry`). -/
structure ScopedHandoff (l : Launch) (entry : List Decision) (start : State image)
    (dest : Cut) (stop : KernelState → Prop) (S : CallsSpec false) (c : S.Ctx)
    (outer : List (Frame KernelData)) (I : List Decision → State image → Prop) where
  safe : ∀ {p x}, AllocatorInterior l instrs entry start outer (entry ++ p) x → I p x →
    Safe l.initial x.machine l.tid l.ports
  pipes : ∀ {p x}, AllocatorInterior l instrs entry start outer (entry ++ p) x → I p x →
    ¬ stop x.machine → PipeRow l x.machine
  observeOther : ∀ {p x y d}, AllocatorInterior l instrs entry start outer (entry ++ p) x →
    I p x → ¬ stop x.machine → ¬ PipeReplyAt l x.machine d →
    (linuxUserVM image instrs.knows).step x d = .next y [] → Observed l x.machine d
  step : ∀ {p x y d}, AllocatorInterior l instrs entry start outer (entry ++ p) x →
    I p x → ¬ stop x.machine →
    (linuxUserVM image instrs.knows).step x d = .next y [] → I (p ++ [d]) y
  interior : ∀ {p x}, AllocatorInterior l instrs entry start outer (entry ++ p) x →
    I p x → ¬ stop x.machine → SiteFacts l (entry ++ p)
  boundary : ∀ {p x}, AllocatorInterior l instrs entry start outer (entry ++ p) x →
    I p x → stop x.machine → SitesFrom l dest (entry ++ p)
  expiryBudget : Nat
  quiet : ∀ {p x d}, AllocatorInterior l instrs entry start outer (entry ++ p) x → I p x →
    External d → Engine.step P x.machine d = .reject ∨
    ∃ file answers y, d = .trigger file answers ∧
      (linuxUserVM image instrs.knows).step x d = .next y [] ∧
      ExpiryContinuation l stop y.machine expiryBudget
  ranked : GenericRankedReturnLogged l entry start outer S c
  /-- A pending `read` or `readv` names an open descriptor (`StateFacts.reads`). -/
  reads : ∀ {p x}, AllocatorInterior l instrs entry start outer (entry ++ p) x → I p x →
    ¬ stop x.machine → PendingReadOpen x.machine l.tid
  /-- A pending call meets the completed-call rules (`StateFacts.calls`). -/
  calls : ∀ {p x}, AllocatorInterior l instrs entry start outer (entry ++ p) x → I p x →
    ¬ stop x.machine → PendingCallAllowed x.machine l.tid

private theorem ScopedHandoff.observe {l entry start dest stop S c outer I}
    (h : ScopedHandoff l entry start dest stop S c outer I)
    {p x y d} (inside : AllocatorInterior l instrs entry start outer (entry ++ p) x)
    (inv : I p x) (before : ¬ stop x.machine)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) : Observed l x.machine d := by
  by_cases atPipe : PipeReplyAt l x.machine d
  · cases d <;> try contradiction
    rename_i answers
    obtain ⟨e, pending⟩ := atPipe
    obtain ⟨r, returned⟩ := (h.pipes inside inv before).effects (step_next go).1 e pending
    obtain ⟨_, _, completed, _, _, _, allowed, _⟩ := returned.completed
    refine ⟨?_, by simp [Composition.decodeAt]⟩
    simpa [Composition.callAt, completed] using allowed
  · exact h.observeOther inside inv before atPipe go

private theorem ScopedHandoff.replyAdvance {l entry start dest stop S c outer I}
    (h : ScopedHandoff l entry start dest stop S c outer I)
    {p x y a} (inside : AllocatorInterior l instrs entry start outer (entry ++ p) x)
    (inv : I p x) (before : ¬ stop x.machine)
    (go : (linuxUserVM image instrs.knows).step x (.reply a) = .next y []) : Advance x.machine := by
  by_cases atPipe : ∃ e, PendingPipe l x.machine e
  · obtain ⟨e, pending⟩ := atPipe
    obtain ⟨_, turn⟩ := (h.pipes inside inv before).pending e pending
    exact turn.advance
  · exact advanceOfProductive (step_next go).1 rfl

private theorem ScopedHandoff.environment {l entry start dest stop S c outer I}
    (h : ScopedHandoff l entry start dest stop S c outer I)
    {p x d b} (inside : AllocatorInterior l instrs entry start outer (entry ++ p) x)
    (inv : I p x) (ext : External d) (room : h.expiryBudget ≤ b) :
    Idle x.machine d ∨ ∃ t, Engine.step P x.machine d = .next t [] ∧
      Observed l x.machine d ∧ ToCut l stop t b := by
  rcases h.quiet inside inv ext with reject | ⟨file, answers, y, rfl, go, rest⟩
  · exact .inl (.inl reject)
  · exact .inr ⟨_, (step_next go).1, ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩, rest.toCut.weaken room⟩

private theorem retStore_generic {stack out v y tid}
    (pop : Thread.ret image stack out = .next v)
    (ag : Agrees instrs.lifting y) (run : Running y tid v) : out.store = y.machine.external := by
  obtain ⟨task, found, user⟩ := run.user
  exact (LinuxUserProofs.VM.ret_store pop).symm.trans ((ag.tasks tid _ run.position).user found user).2.2.2.2.2

private theorem ScopedHandoff.game {l entry start dest stop S c outer I suffix}
    (h : ScopedHandoff l entry start dest stop S c outer I)
    (returns : ∀ u rs, ¬ S.exit c l.tid u rs)
    (room : h.expiryBudget ≤ suffix)
    (resume : IndexedResume l instrs dest stop entry entry I S c outer suffix)
    {p x n acc} (inside : AllocatorInterior l instrs entry start outer (entry ++ p) x)
    (inv : I p x) (log : NativeReplies l entry (entry ++ p) acc)
    (rank : ScopedRank l S c outer n acc x) :
    ToCut l stop x.machine (suffix + n) := by
  induction n using Nat.strongRecOn generalizing p x acc with
  | ind n ih =>
    by_cases before : stop x.machine
    · exact .finish before
    have phys := inside.physical
    have motion := rank.ordinary
      (stop := fun pos y => IndexedToCut l dest stop pos y.machine suffix)
      inside log h.ranked.post returns
      (fun a y go => h.replyAdvance inside inv before go)
      (fun ag run ret post => by
        obtain ⟨v, pop, cont⟩ := resume p x _ _ acc inv phys.1 phys.2 ag run
          (by cases rank with | running _ _ alone _ => exact alone | pending _ call _ _ => exact call.alone)
          ret post log
        refine ⟨v, pop, fun i y go ag' run' only' => ?_⟩
        have next := rowPrefixNext phys.1 (phys.2.symm ▸ (step_next go).1)
        have store := retStore_generic pop ag' run'
        exact cont i y before go (h.step inside inv before go) ag' run' only' next.1 next.2
          (store.trans (congrArg (fun s : KernelState => s.external) next.2).symm))
    have pos : 0 < n := rank.positive
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    apply ToCut.turn (b := suffix + k) (h.safe inside inv) motion.1
      (facts := rank.facts (h.reads inside inv before) (h.calls inside inv before))
    intro d passive
    by_cases ext : External d
    · exact h.environment inside inv ext (by omega)
    rcases motion.2 d passive ext with rejected | ⟨tid, rfl, sched⟩ | ⟨y, go, _, back | ⟨j, lt, inside', rank'⟩⟩
    · exact .inl (.inl rejected)
    · exact .inl (.inr ⟨tid, rfl, (step_next sched).1⟩)
    · exact .inr ⟨_, (step_next go).1, h.observe inside inv before go, back.game.weaken (by omega)⟩
    · have log' := log.step d
      rw [phys.2] at log'
      have inside'' : AllocatorInterior l instrs entry start outer (entry ++ (p ++ [d])) y := by
        simpa only [List.append_assoc] using inside'
      have log'' : NativeReplies l entry (entry ++ (p ++ [d])) (replyAfter acc x.machine d) := by
        simpa only [List.append_assoc] using log'
      exact .inr ⟨_, (step_next go).1, h.observe inside inv before go,
        (ih j lt inside'' (h.step inside inv before go) log'' rank').weaken (by omega)⟩

private theorem ScopedHandoff.cover {l entry start dest stop S c outer I}
    (h : ScopedHandoff l entry start dest stop S c outer I)
    (returns : ∀ u rs, ¬ S.exit c l.tid u rs)
    (finish : ∀ {p z acc u o}, AllocatorInterior l instrs entry start outer (entry ++ p) z →
      I p z → ¬ stop z.machine → NativeReplies l entry (entry ++ p) acc →
      Agrees instrs.lifting z → Running z l.tid u → OnlyTask z.machine l.tid →
      ReturnThread image outer o u → S.post c o acc →
      ∃ v, Thread.ret image outer o = .next v ∧
        ∀ i y, (linuxUserVM image instrs.knows).step z (.run i) = .next y [] →
          I (p ++ [.run i]) y → Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          SitesFrom l dest ((entry ++ p) ++ [.run i]))
    {p x n acc} (inside : AllocatorInterior l instrs entry start outer (entry ++ p) x)
    (inv : I p x) (log : NativeReplies l entry (entry ++ p) acc)
    (rank : ScopedRank l S c outer n acc x) :
    SitesFrom l dest (entry ++ p) := by
  intro tail
  induction tail generalizing p x n acc with
  | nil =>
    intro _
    by_cases done_ : stop x.machine
    · exact h.boundary inside inv done_ [] (by simpa only [List.append_nil] using inside.physical.1)
    · exact .inl (by simpa only [List.append_nil] using h.interior inside inv done_)
  | cons d tail ih =>
    intro exhausted
    by_cases before : stop x.machine
    · exact h.boundary inside inv before (d :: tail) exhausted
    have phys := inside.physical
    have move : Engine.step P x.machine d = .reject ∨
        ∃ y, (linuxUserVM image instrs.knows).step x d = .next y [] ∧
          (SitesFrom l dest ((entry ++ p) ++ [d]) ∨
            ∃ k, AllocatorInterior l instrs entry start outer ((entry ++ p) ++ [d]) y ∧
              ScopedRank l S c outer k (replyAfter acc x.machine d) y) := by
      by_cases ext : External d
      · rcases h.quiet inside inv ext with rejected | ⟨file, a, y, rfl, go, _⟩
        · exact .inl rejected
        have live : ¬ AllocatorRetDecision l outer x (.trigger file a) := by
          rintro ⟨_, _, _, bad, _⟩; cases bad
        exact .inr ⟨_, go, .inr ⟨n, inside.step live go, rank.expiryLogged h.ranked inside log go⟩⟩
      have motion := rank.ordinary
        (stop := fun pos _ => SitesFrom l dest pos)
        inside log h.ranked.post returns
        (fun a y go => h.replyAdvance inside inv before go)
        (fun ag run ret post => by
          obtain ⟨v, pop, cont⟩ := finish inside inv before log ag run
            (by cases rank with | running _ _ alone _ => exact alone | pending _ call _ _ => exact call.alone)
            ret post
          exact ⟨v, pop, fun i y go ag' run' only' =>
            cont i y go (h.step inside inv before go) ag' run' only'⟩)
      rcases motion.2 d (passive_of_exhausted P l.initial _ exhausted d (by simp)) ext with rejected | ⟨tid, rfl, sched⟩ | ⟨y, go, _, back | ⟨k, _, inside', rank'⟩⟩
      · exact .inl rejected
      · have live : ¬ AllocatorRetDecision l outer x (.schedule tid) := by
          rintro ⟨_, _, _, bad, _⟩; cases bad
        exact .inr ⟨_, sched, .inr ⟨n, inside.step live sched, rank⟩⟩
      · exact .inr ⟨_, go, .inl back⟩
      · exact .inr ⟨_, go, .inr ⟨k, inside', rank'⟩⟩
    rcases move with rejected | ⟨y, go, more⟩
    · obtain ⟨_, _, accepted, _⟩ := prefixSuccessor exhausted
      rw [phys.2, rejected] at accepted
      cases accepted
    have restEx : (Ladder.trace P l.initial (((entry ++ p) ++ [d]) ++ tail)).ending = .exhausted := by
      simpa only [List.append_assoc, List.singleton_append] using exhausted
    have rest : SiteFacts l (((entry ++ p) ++ [d]) ++ tail) ∨
        ∃ front rest, tail = front ++ rest ∧ SiteBoundary l dest (((entry ++ p) ++ [d]) ++ front) := by
      rcases more with hand | ⟨k, inside', rank'⟩
      · exact hand tail restEx
      · have log' := log.step d
        rw [phys.2] at log'
        have inside'' : AllocatorInterior l instrs entry start outer (entry ++ (p ++ [d])) y := by
          simpa only [List.append_assoc] using inside'
        have log'' : NativeReplies l entry (entry ++ (p ++ [d])) (replyAfter acc x.machine d) := by
          simpa only [List.append_assoc] using log'
        simpa only [List.append_assoc] using
          ih inside'' (h.step inside inv before go) log'' rank'
            (by simpa only [List.append_assoc] using restEx)
    rcases rest with facts | ⟨front, rest, rfl, boundary⟩
    · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
    · exact .inr ⟨d :: front, rest, rfl, by simpa only [List.append_assoc, List.singleton_append] using boundary⟩

/-- Drop-in scoped counterpart to `CallLegs.allocatorToCutAndSites`: replays a
    nested library call from `ds` using a `ScopedHandoff` and any
    `IndexedResume` continuation, producing the exact `IndexedToCut` at budget
    `suffix + 1 + n`. -/
theorem scopedToCutAndSites {l ds dest stop S c outer I x t n suffix}
    (h : ScopedHandoff l ds x dest stop S c outer I)
    (body : CallsSegment instrs.lifting l.tid ReplyHistory (NativeEnd l instrs S c outer) n [] t)
    (live : (Ladder.trace P l.initial ds).ending = .exhausted)
    (state : atPrefix l ds = x.machine)
    (inv : I [] x) (agree : Agrees instrs.lifting x)
    (running : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (room : h.expiryBudget ≤ suffix)
    (returns : ∀ u rs, ¬ S.exit c l.tid u rs)
    (resume : IndexedResume l instrs dest stop ds ds I S c outer suffix) :
    IndexedToCut l dest stop ds x.machine (suffix + 1 + n) := by
  obtain ⟨_, progress, _, start_⟩ := body
  have walk := progress.callSteps n [] t start_
  have inside0 : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa only [List.append_nil] using AllocatorInterior.entryState (G := instrs) (stack := outer) live state
  have log0 : NativeReplies l ds (ds ++ []) [] := by
    simpa only [List.append_nil] using NativeReplies.start (l := l) (entry := ds)
  have rank0 : ScopedRank l S c outer (n + 1) [] x := .running agree running alone walk
  refine ⟨?_, ?_⟩
  · have g := h.game returns room resume inside0 inv log0 rank0
    exact g.weaken (by omega)
  · have cov := h.cover returns (fun {p z acc u o} inside invZ before log ag run only ret post => by
      have phys := inside.physical
      obtain ⟨v, pop, cont⟩ := resume p z u o acc invZ phys.1 phys.2 ag run only ret post log
      refine ⟨v, pop, fun i y go invY ag' run' only' => ?_⟩
      have next := rowPrefixNext phys.1 (phys.2.symm ▸ (step_next go).1)
      have store := retStore_generic pop ag' run'
      exact (cont i y before go invY ag' run' only' next.1 next.2
        (store.trans (congrArg (fun s : KernelState => s.external) next.2).symm)).sites)
      inside0 inv log0 rank0
    simpa only [List.append_nil] using cov

/-- Sound scoped FILE-call handoff for nested calls (`fopen`, `fread`, `fclose`
    inside `read_checkpoint` or `build_tokenizer`). The expiry reserve is
    parameterized explicitly by `budget` (rather than capped at
    `armedCount l.initial.external`), and `I` is scoped strictly to the call's
    interior and its single post-RET successor. -/
def ScopedFileCallHandoff (physical : KernelState → Prop) (readCase : Prop)
    (l : Launch) (dest : Cut) (stop : KernelState → Prop) (budget : Nat)
    (S : CallsSpec false) (c : S.Ctx) (ds : List Decision) (x : State image)
    (outer : List (Frame KernelData)) : Prop :=
  ∃ (I : List Decision → State image → Prop)
    (h : ScopedHandoff l ds x dest stop S c outer I),
    I [] x ∧ h.expiryBudget ≤ budget ∧
    ∀ {p y}, I p y →
      physical y.machine ∧ KernelFacts l y.machine ∧
      Agrees instrs.lifting y ∧
      CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) ∧
      (readCase → OrdinaryTravel.NoEntry l ds (ds ++ p))

/-- Sound row-facing scoped stdio-interior hypothesis for nested calls. -/
def ScopedStdioInterior (C : Closure) (physical : KernelState → Prop) (readCase : Prop)
    (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (dest : Cut) (stop : KernelState → Prop) (budget : Nat)
    (frameAt : List Decision → HeapState → List Decision → State image → Prop) : Prop :=
  ∀ {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs}
    {ds : List Decision} {J : HeapState} {x : State image} {t : Thread KernelData}
    {outer : List (Frame KernelData)},
    f ∈ C.names.names → SatisfiesCalls image f S →
    S.pre c v x.machine.external →
    (∀ u rs, ¬ S.exit c l.tid u rs) →
    Thread.enterFn image f v x.machine.external outer = some t →
    (Ladder.trace P l.initial ds).ending = .exhausted →
    atPrefix l ds = x.machine → Agrees instrs.lifting x →
    Running x l.tid t → OnlyTask x.machine l.tid →
    frameAt entry H₀ ds x → HeapAt l ds J →
    physical x.machine →
    ScopedFileCallHandoff physical readCase l dest stop budget S c ds x outer

/-- Drop-in replacement for `BuildTokenizer.Machine.fileCallToCut`: plays any nested
    library call from `ScopedStdioInterior` with any `IndexedResume` callback
    depending only on the interior facts at RET. -/
theorem scopedFileCallToCut {C : Closure} {physical : KernelState → Prop} {readCase : Prop}
    {l entry H₀ dest stop budget frameAt}
    (stdio : ScopedStdioInterior C physical readCase l entry H₀ dest stop budget frameAt)
    {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs} {ds J x t outer suffix}
    (member : f ∈ C.names.names) (contract : SatisfiesCalls image f S)
    (pre : S.pre c v x.machine.external) (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (entered : Thread.enterFn image f v x.machine.external outer = some t)
    (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (state : atPrefix l ds = x.machine) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (frame : frameAt entry H₀ ds x) (heap : HeapAt l ds J) (phys : physical x.machine)
    (room : budget ≤ suffix)
    (resume : ∀ I : List Decision → State image → Prop,
      (∀ {p y}, I p y → physical y.machine ∧ KernelFacts l y.machine ∧ Agrees instrs.lifting y ∧
        CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) ∧
        (readCase → OrdinaryTravel.NoEntry l ds (ds ++ p))) →
      IndexedResume l instrs dest stop ds ds I S c outer suffix) :
    IndexedToCut l dest stop ds x.machine (suffix + 1 + callsBudget image f S (S.size c)) := by
  obtain ⟨I, handoff, startInv, hbudget, facts⟩ :=
    stdio member contract pre noExit entered ex state ag run only frame heap phys
  obtain ⟨t', en, game⟩ := contract.budget (S.size c) c v x.machine.external (Nat.le_refl _) pre outer
  cases Option.some.inj (en.symm.trans entered)
  have body := game _ instrs.lifting l.tid run.current only _ ReplyHistory []
  exact scopedToCutAndSites handoff body ex state startInv ag run only
    (Nat.le_trans hbudget room) noExit (resume I facts)

/-- Construct `ScopedFileCallHandoffAt` directly from `Walked C` +
    `GenericRankedReturn` + closure-local preservation, safety, pipe, observe,
    site-facts, and expiry obligations. When `readCase` holds and `C` excludes
    public heap entries (`ExcludesHeapEntries C`), both `NoEntry` and
    `WalkReceipts` are discharged automatically by the walk itself. -/
theorem scopedFileCallHandoff_of_walk {C : Closure} {physical : KernelState → Prop}
    {readCase : Prop} {l dest stop budget S c ds x outer}
    (walk : Walked C l ds x outer)
    (ranked : GenericRankedReturnLogged l ds x outer S c)
    (Inv : List Decision → State image → Prop)
    (initInv : Inv [] x)
    (ex0 : (Ladder.trace P l.initial ds).ending = .exhausted)
    (at0 : atPrefix l ds = x.machine)
    (stepInv : ∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Inv p y → ¬ stop y.machine →
      (linuxUserVM image instrs.knows).step y d = .next z [] → Inv (p ++ [d]) z)
    (invPhysical : ∀ {p y}, Inv p y → physical y.machine)
    (invKernel : ∀ {p y}, Inv p y → KernelFacts l y.machine)
    (readExcl : readCase → ExcludesHeapEntries C)
    (safe : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      Safe l.initial y.machine l.tid l.ports)
    (pipes : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PipeRow l y.machine)
    (observeOther : ∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
      Inv p y → ¬ stop y.machine → ¬ PipeReplyAt l y.machine d →
      (linuxUserVM image instrs.knows).step y d = .next z [] → Observed l y.machine d)
    (interior : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → SiteFacts l (ds ++ p))
    (boundary : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      stop y.machine → SitesFrom l dest (ds ++ p))
    (quiet : ∀ {p y d}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      External d → Engine.step P y.machine d = .reject ∨
      ∃ file answers z, d = .trigger file answers ∧
        (linuxUserVM image instrs.knows).step y d = .next z [] ∧
        ExpiryContinuation l stop z.machine budget)
    (receiptsWhenNotRead : ∀ {p y}, ¬ readCase → Inv p y →
      CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p))
    (reads : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PendingReadOpen y.machine l.tid)
    (calls : ∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
      ¬ stop y.machine → PendingCallAllowed y.machine l.tid) :
    ScopedFileCallHandoff physical readCase l dest stop budget S c ds x outer := by
  -- Track whether `(p, y)` is still in `AllocatorInterior` or is the single
  -- post-RET successor of an `AllocatorInterior` state.
  let I (p : List Decision) (y : State image) : Prop :=
    Inv p y ∧
      (AllocatorInterior l instrs ds x outer (ds ++ p) y ∨
        ∃ q z d, p = q ++ [d] ∧ AllocatorInterior l instrs ds x outer (ds ++ q) z ∧
          (linuxUserVM image instrs.knows).step z d = .next y [])
  have h0 : AllocatorInterior l instrs ds x outer (ds ++ []) x := by
    simpa only [List.append_nil] using AllocatorInterior.entryState (G := instrs) (stack := outer) ex0 at0
  let handoff : ScopedHandoff l ds x dest stop S c outer I := {
    safe := fun inside inv => safe inside inv.1
    pipes := fun inside inv before => pipes inside inv.1 before
    observeOther := fun inside inv before notPipe go => observeOther inside inv.1 before notPipe go
    step := fun {p y z d} inside inv before go =>
      ⟨stepInv inside inv.1 before go, .inr ⟨p, y, d, rfl, inside, go⟩⟩
    interior := fun inside inv before => interior inside inv.1 before
    boundary := fun inside inv done_ => boundary inside inv.1 done_
    expiryBudget := budget
    quiet := fun inside inv ext => quiet inside inv.1 ext
    ranked := ranked
    reads := fun inside inv before => reads inside inv.1 before
    calls := fun inside inv before => calls inside inv.1 before
  }
  refine ⟨I, handoff, ⟨initInv, .inl h0⟩, Nat.le_refl _, ?_⟩
  intro p y ⟨hInv, hPos⟩
  have hAg : Agrees instrs.lifting y := by
    rcases hPos with inside | ⟨q, z, d, _, inside, go⟩
    · exact walk.agrees inside
    · exact (walk.agrees inside).of_step instrs.runRule go
  have hNoEntry : readCase → OrdinaryTravel.NoEntry l ds (ds ++ p) := by
    intro hrc
    have excl := readExcl hrc
    rcases hPos with inside | ⟨q, z, d, rfl, inside, _⟩
    · exact walk.noEntry excl inside
    · simpa only [List.append_assoc] using walk.noEntry_next excl inside d
  have hRec : CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) := by
    by_cases hrc : readCase
    · have excl := readExcl hrc
      rcases hPos with inside | ⟨q, z, d, rfl, inside, _⟩
      · exact walk.walkReceipts_of_noEntry excl inside
      · simpa only [List.append_assoc] using walk.walkReceipts_next_of_noEntry excl inside d
    · exact receiptsWhenNotRead hrc hInv
  exact ⟨invPhysical hInv, invKernel hInv, hAg, hRec, hNoEntry⟩

/-- Discharge `ScopedStdioInterior` for any registered closure `C` from
    `stdio_admitted_walk_of_contract C` plus per-call closure obligations. -/
theorem scopedStdioInterior_of_walk {C : Closure} {physical : KernelState → Prop}
    {readCase : Prop} {l entry H₀ dest stop budget frameAt}
    (admitCall : ∀ {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs}
      {ds : List Decision} {J : HeapState} {x : State image} {t : Thread KernelData}
      {outer : List (Frame KernelData)},
      f ∈ C.names.names → SatisfiesCalls image f S →
      S.pre c v x.machine.external → (∀ u rs, ¬ S.exit c l.tid u rs) →
      Thread.enterFn image f v x.machine.external outer = some t →
      (Ladder.trace P l.initial ds).ending = .exhausted →
      atPrefix l ds = x.machine → Agrees instrs.lifting x →
      Running x l.tid t → OnlyTask x.machine l.tid →
      frameAt entry H₀ ds x → HeapAt l ds J → physical x.machine →
      Walked C l ds x outer ∧
      GenericRankedReturnLogged l ds x outer S c ∧
      ∃ (Inv : List Decision → State image → Prop),
        Inv [] x ∧
        (∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
          Inv p y → ¬ stop y.machine →
          (linuxUserVM image instrs.knows).step y d = .next z [] → Inv (p ++ [d]) z) ∧
        (∀ {p y}, Inv p y → physical y.machine) ∧
        (∀ {p y}, Inv p y → KernelFacts l y.machine) ∧
        (readCase → ExcludesHeapEntries C) ∧
        (∀ {p y}, ¬ readCase → Inv p y → CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p)) ∧
        (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
          Safe l.initial y.machine l.tid l.ports) ∧
        (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
          ¬ stop y.machine → PipeRow l y.machine) ∧
        (∀ {p y z d}, AllocatorInterior l instrs ds x outer (ds ++ p) y →
          Inv p y → ¬ stop y.machine → ¬ PipeReplyAt l y.machine d →
          (linuxUserVM image instrs.knows).step y d = .next z [] → Observed l y.machine d) ∧
        (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
          ¬ stop y.machine → SiteFacts l (ds ++ p)) ∧
        (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
          stop y.machine → SitesFrom l dest (ds ++ p)) ∧
        (∀ {p y d}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
          External d → Engine.step P y.machine d = .reject ∨
          ∃ file answers z, d = .trigger file answers ∧
            (linuxUserVM image instrs.knows).step y d = .next z [] ∧
            ExpiryContinuation l stop z.machine budget) ∧
        (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
          ¬ stop y.machine → PendingReadOpen y.machine l.tid) ∧
        (∀ {p y}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Inv p y →
          ¬ stop y.machine → PendingCallAllowed y.machine l.tid)) :
    ScopedStdioInterior C physical readCase l entry H₀ dest stop budget frameAt := by
  intro f S c v ds J x t outer mem contract pre noExit enter ex at_ ag run only frame heap phys
  obtain ⟨walk, ranked, Inv, initInv, stepInv, invPhys, invKern, readExcl, recNotRead,
    safe, pipes, obsOther, interior, boundary, quiet, reads, calls⟩ :=
    admitCall mem contract pre noExit enter ex at_ ag run only frame heap phys
  exact scopedFileCallHandoff_of_walk walk ranked Inv initInv ex at_ stepInv invPhys invKern
    readExcl safe pipes obsOther interior boundary quiet recNotRead reads calls

/-! ## Unscoped `FileCallHandoff`, `StdioInterior`, and whole-row `RowWalk` bridge -/

/-- A native FILE-call handoff, parameterized by the cut and stop predicate of
    the consuming row. `readCase` is instantiated by a caller with the
    equality selecting its timer-aware fread contract.

    Note: for nested calls whose post-RET caller executes heap operations before
    `stop`, use `ScopedFileCallHandoff` / `scopedFileCallToCut` above. This
    unscoped interface is discharged when an outer `RowWalk` holds up to `stop`
    (`fileCallHandoff_of_rowWalk`) or when `stop` holds immediately at RET. -/
def FileCallHandoff (physical : KernelState → Prop) (readCase : Prop)
    (l : Launch) (_entry : List Decision) (dest : Cut) (stop : KernelState → Prop)
    (S : CallsSpec false) (c : S.Ctx) (ds : List Decision) (x : State image)
    (outer : List (Frame KernelData)) : Prop :=
  ∃ (F : CallerFrame l instrs stop) (I : List Decision → State image → Prop),
    NativeHandoff l instrs dest stop ds F I (NativeEnd l instrs S c outer) ∧
    I [] x ∧ F.expiryBudget ≤ armedCount l.initial.external ∧
    ∀ {p y}, I p y →
      physical y.machine ∧ KernelFacts l y.machine ∧
      Agrees instrs.lifting y ∧
      CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) ∧
      (readCase → OrdinaryTravel.NoEntry l ds (ds ++ p))

/-- The row-facing interior hypothesis. `frameAt` supplies the row-specific
    saved-frame invariant, while the native handoff and its per-prefix facts
    are shared by checkpoint, tokenizer, and chat callers. -/
def StdioInterior (C : Closure) (physical : KernelState → Prop) (readCase : Prop)
    (l : Launch) (entry : List Decision) (H₀ : HeapState)
    (dest : Cut) (stop : KernelState → Prop)
    (frameAt : List Decision → HeapState → List Decision → State image → Prop) : Prop :=
  ∀ {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs}
    {ds : List Decision} {J : HeapState} {x : State image} {t : Thread KernelData}
    {outer : List (Frame KernelData)},
    f ∈ C.names.names → SatisfiesCalls image f S →
    S.pre c v x.machine.external →
    (∀ u rs, ¬ S.exit c l.tid u rs) →
    Thread.enterFn image f v x.machine.external outer = some t →
    (Ladder.trace P l.initial ds).ending = .exhausted →
    atPrefix l ds = x.machine → Agrees instrs.lifting x →
    Running x l.tid t → OnlyTask x.machine l.tid →
    frameAt entry H₀ ds x → HeapAt l ds J →
    physical x.machine →
    FileCallHandoff physical readCase l entry dest stop S c ds x outer

/-- Discharge `FileCallHandoff` from a `RowWalk` paired with a closure's
    `GenericRankedReturn` (which automatically supplies `NativeHandoff.expiry`
    via `RestartsCursor` on interior states). -/
theorem fileCallHandoff_of_rowWalk {physical : KernelState → Prop} {readCase : Prop}
    {l : Launch} {site : Site} {entry : List Decision} {dest : Cut}
    {S : CallsSpec false} {c : S.Ctx} {ds : List Decision} {x : State image}
    {outer : List (Frame KernelData)} {I : List Decision → State image → Prop}
    (device : PipeDevice l) (w : RowWalk l site (atPrefix l entry) instrs I)
    (ranked : GenericRankedReturn l ds x outer S c)
    (startInv : I [] x)
    (budget : w.budget ≤ armedCount l.initial.external)
    (insideOf : ∀ {p y}, I p y → ¬ RowStop l site (atPrefix l entry) y.machine →
      AllocatorInterior l instrs ds x outer (ds ++ p) y)
    (interior : ∀ {p y}, I p y → atPrefix l (ds ++ p) = y.machine →
      ¬ RowStop l site (atPrefix l entry) y.machine → SiteFacts l (ds ++ p))
    (boundary : ∀ {p y}, I p y → (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted →
      atPrefix l (ds ++ p) = y.machine → RowStop l site (atPrefix l entry) y.machine →
      SitesFrom l dest (ds ++ p))
    (facts : ∀ {p y}, I p y →
      physical y.machine ∧ KernelFacts l y.machine ∧ Agrees instrs.lifting y ∧
      CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) ∧
      (readCase → OrdinaryTravel.NoEntry l ds (ds ++ p))) :
    FileCallHandoff physical readCase l entry dest (RowStop l site (atPrefix l entry)) S c ds x outer := by
  refine ⟨rowFrame ds device w, I, ?_, startInv, budget, facts⟩
  exact w.handoff ds device interior boundary fun {p y z f a acc} inv before cursor go =>
    ranked.expiry (insideOf inv before) cursor go

/-- Discharge `StdioInterior` from `fileCallHandoff_of_rowWalk` whenever each
    call site supplies a `RowWalk` and `GenericRankedReturn`. -/
theorem stdioInterior_of_rowWalk {C : Closure} {physical : KernelState → Prop} {readCase : Prop}
    {l : Launch} {site : Site} {entry : List Decision} {H₀ : HeapState} {dest : Cut}
    {frameAt : List Decision → HeapState → List Decision → State image → Prop}
    (device : PipeDevice l)
    (admitCall : ∀ {f : Sym} {S : CallsSpec false} {c : S.Ctx} {v : Regs}
      {ds : List Decision} {J : HeapState} {x : State image} {t : Thread KernelData}
      {outer : List (Frame KernelData)},
      f ∈ C.names.names → SatisfiesCalls image f S →
      S.pre c v x.machine.external → (∀ u rs, ¬ S.exit c l.tid u rs) →
      Thread.enterFn image f v x.machine.external outer = some t →
      (Ladder.trace P l.initial ds).ending = .exhausted →
      atPrefix l ds = x.machine → Agrees instrs.lifting x →
      Running x l.tid t → OnlyTask x.machine l.tid →
      frameAt entry H₀ ds x → HeapAt l ds J → physical x.machine →
      ∃ (I : List Decision → State image → Prop)
        (w : RowWalk l site (atPrefix l entry) instrs I),
        GenericRankedReturn l ds x outer S c ∧
        I [] x ∧ w.budget ≤ armedCount l.initial.external ∧
        (∀ {p y}, I p y → ¬ RowStop l site (atPrefix l entry) y.machine →
          AllocatorInterior l instrs ds x outer (ds ++ p) y) ∧
        (∀ {p y}, I p y → atPrefix l (ds ++ p) = y.machine →
          ¬ RowStop l site (atPrefix l entry) y.machine → SiteFacts l (ds ++ p)) ∧
        (∀ {p y}, I p y → (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted →
          atPrefix l (ds ++ p) = y.machine → RowStop l site (atPrefix l entry) y.machine →
          SitesFrom l dest (ds ++ p)) ∧
        (∀ {p y}, I p y →
          physical y.machine ∧ KernelFacts l y.machine ∧ Agrees instrs.lifting y ∧
          CallLegs.WalkReceipts l (ds ++ p) ds (ds ++ p) ∧
          (readCase → OrdinaryTravel.NoEntry l ds (ds ++ p)))) :
    StdioInterior C physical readCase l entry H₀ dest (RowStop l site (atPrefix l entry)) frameAt := by
  intro f S c v ds J x t outer mem contract pre noExit enter ex at_ ag run only frame heap phys
  obtain ⟨I, w, ranked, startInv, budget, insideOf, interior, boundary, facts⟩ :=
    admitCall mem contract pre noExit enter ex at_ ag run only frame heap phys
  exact fileCallHandoff_of_rowWalk device w ranked startInv budget insideOf interior boundary facts

/-- Whole-row bridge for consumers such as `chat` (`ChatInteriorWalk`): given
    a whole-row closure walk whose `RowStop l site (atPrefix l ds)` holds
    immediately at the post-RET state, produces BOTH a `RowWalk` (with explicit
    budget `bound + armedCount l.initial.external`), the initial `I [] start`,
    AND `SitesFrom l site.back ds`. -/
theorem wholeRowWalk_of_walk {C : Closure} {l : Launch} {site : Site}
    {S : CallsSpec false} {c : S.Ctx} {ds : List Decision}
    {start : State image} {outer : List (Frame KernelData)} {t : Thread KernelData}
    {n : Nat} (device : PipeDevice l)
    (walk : Walked C l ds start outer)
    (ranked : GenericRankedReturn l ds start outer S c)
    (body : CallsSegment instrs.lifting l.tid ReplyHistory (NativeEnd l instrs S c outer) n [] t)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (ex0 : (Ladder.trace P l.initial ds).ending = .exhausted)
    (at0 : atPrefix l ds = start.machine)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t)
    (only0 : OnlyTask start.machine l.tid)
    (Inv : List Decision → State image → Prop)
    (initInv : Inv ds start)
    (safe : ∀ {now x}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      Safe l.initial x.machine l.tid l.ports)
    (pipe : ∀ {now x}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      PipeFrame l x.machine)
    (request : ∀ {now x e}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ RowStop l site (atPrefix l ds) x.machine → PendingPipe l x.machine e →
      PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e))
    (keepInterior : ∀ {now x d y}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ RowStop l site (atPrefix l ds) x.machine →
      (linuxUserVM image instrs.knows).step x d = .next y [] →
      PipeEffects l x.machine d y.machine →
      AllocatorInterior l instrs ds start outer (now ++ [d]) y → Inv (now ++ [d]) y)
    (observeOther : ∀ {now x d y}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ RowStop l site (atPrefix l ds) x.machine → ¬ PipeReplyAt l x.machine d →
      (linuxUserVM image instrs.knows).step x d = .next y [] → Observed l x.machine d)
    (replyArmed : ∀ {now x a y}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] →
      armedCount y.machine.external ≤ armedCount x.machine.external)
    (armedBound : ∀ {now x}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      armedCount x.machine.external ≤ armedCount l.initial.external)
    (sites : ∀ {now x}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ RowStop l site (atPrefix l ds) x.machine → SiteFacts l now)
    (boundary : ∀ {now x}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      RowStop l site (atPrefix l ds) x.machine → SitesFrom l site.back now)
    (stopTrigger : ∀ {s file answers t'}, RowStop l site (atPrefix l ds) s →
      Engine.step P s (.trigger file answers) = .next t' [] →
      RowStop l site (atPrefix l ds) t')
    (stopCount : ∀ {s d t' es}, RowStop l site (atPrefix l ds) s →
      (∀ file answers, d ≠ .trigger file answers) →
      Engine.step P s d = .next t' es → armedCount t'.external ≤ armedCount s.external)
    (stopExternal : ∀ {x d}, RowStop l site (atPrefix l ds) x.machine →
      Safe l.initial x.machine l.tid l.ports → PipeFrame l x.machine → External d →
      Engine.step P x.machine d = .reject ∨
      ∃ file answers y, d = .trigger file answers ∧
        (linuxUserVM image instrs.knows).step x d = .next y [] ∧
        ExpiryContinuation l (RowStop l site (atPrefix l ds)) y.machine
          (n + 1 + armedCount l.initial.external))
    (postRet : ∀ {now x acc u o}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      NativeReplies l ds now acc → Agrees instrs.lifting x → Running x l.tid u →
      ReturnThread image outer o u → S.post c o acc →
      ∃ v, Thread.ret image outer o = .next v ∧
        ∀ i y, ¬ RowStop l site (atPrefix l ds) x.machine →
          (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
          Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          RowStop l site (atPrefix l ds) y.machine ∧
          Safe l.initial y.machine l.tid l.ports ∧
          PipeFrame l y.machine ∧
          SiteBoundary l site.back (now ++ [.run i]))
    (reads : ∀ {now x}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ RowStop l site (atPrefix l ds) x.machine → PendingReadOpen x.machine l.tid)
    (calls : ∀ {now x}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ RowStop l site (atPrefix l ds) x.machine → PendingCallAllowed x.machine l.tid) :
    ∃ (I : List Decision → State image → Prop)
      (w : RowWalk l site (atPrefix l ds) instrs I),
      w.budget = n + 1 + armedCount l.initial.external ∧
      I [] start ∧
      SitesFrom l site.back ds := by
  let stop := RowStop l site (atPrefix l ds)
  let B := n + 1 + armedCount l.initial.external
  let stopExp : ExpiryInvariant l stop := trivialStopExpiry l stop stopTrigger stopCount
  have pipeRowOf : ∀ {now x}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ stop x.machine → PipeRow l x.machine := fun inside inv before =>
    ⟨pipe inside inv, fun e pend => by
      obtain ⟨q, ⟨r⟩⟩ := request inside inv before pend
      exact ⟨r, device.transfer pend (pipe inside inv) (safe inside inv) q r⟩⟩
  have obsOf : ∀ {now x d y}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ stop x.machine → (linuxUserVM image instrs.knows).step x d = .next y [] →
      Observed l x.machine d := fun {now x d y} inside inv before go => by
    by_cases atPipe : PipeReplyAt l x.machine d
    · cases d <;> try contradiction
      rename_i answers
      obtain ⟨e, pending⟩ := atPipe
      obtain ⟨r, returned⟩ := (pipeRowOf inside inv before).effects (step_next go).1 e pending
      obtain ⟨_, _, completed, _, _, _, allowed, _⟩ := returned.completed
      exact ⟨by simpa [Composition.callAt, completed] using allowed, by simp [Composition.decodeAt]⟩
    · exact observeOther inside inv before atPipe go
  have replyAdvOf : ∀ {now x a y}, AllocatorInterior l instrs ds start outer now x → Inv now x →
      ¬ stop x.machine → (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] →
      Advance x.machine := fun {now x a y} inside inv before go => by
    by_cases atPipe : ∃ e, PendingPipe l x.machine e
    · obtain ⟨e, pending⟩ := atPipe
      obtain ⟨_, turn⟩ := (pipeRowOf inside inv before).pending e pending
      exact turn.advance
    · exact advanceOfProductive (step_next go).1 rfl
  -- Build the `RowWalk` invariant directly: either active inside `AllocatorInterior`
  -- with bounded rank `k ≤ n + 1`, or already at `stop` with `SitesFrom`.
  let I (p : List Decision) (x : State image) : Prop :=
    (AllocatorInterior l instrs ds start outer (ds ++ p) x ∧ Inv (ds ++ p) x ∧
      ∃ k acc, k ≤ n + 1 ∧ NativeReplies l ds (ds ++ p) acc ∧ ScopedRank l S c outer k acc x) ∨
    (stop x.machine ∧ Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine ∧
      SitesFrom l site.back (ds ++ p))
  have expContOf : ∀ {now x k acc}, AllocatorInterior l instrs ds start outer now x →
      Inv now x → NativeReplies l ds now acc → ScopedRank l S c outer k acc x →
      k ≤ n + 1 → ExpiryContinuation l stop x.machine B := by
    intro now x k acc inside inv log rank hk
    let live (s : KernelState) (m : Nat) : Prop :=
      stop s ∨
      ∃ now' x' acc' ord, m = ord ∧ x'.machine = s ∧
        AllocatorInterior l instrs ds start outer now' x' ∧
        Inv now' x' ∧ NativeReplies l ds now' acc' ∧ ScopedRank l S c outer ord acc' x'
    let E : ExpiryInvariant l stop := {
      live := live
      facts := by
        rintro s m (stopped | ⟨_, x', _, _, _, rfl, ins', inv', _, rank'⟩) before
        · exact (before stopped).elim
        · exact rank'.facts (reads ins' inv' before) (calls ins' inv' before)
      turn := by
        rintro s m (done_ | ⟨now', x', acc', ord, rfl, rfl, ins', inv', log', rnk'⟩)
        · exact .inl done_
        by_cases hstop : stop x'.machine
        · exact .inl hstop
        have mot := rnk'.ordinary (stop := fun _ y => stop y.machine)
          ins' log' ranked.post noExit (fun a y go => replyAdvOf ins' inv' hstop go)
          (fun ag run ret post => by
            obtain ⟨v, pop, back⟩ := postRet ins' inv' log' ag run ret post
            exact ⟨v, pop, fun i y go ag' run' only' => (back i y hstop go ag' run' only').1⟩)
        refine .inr ⟨safe ins' inv', mot.1, ?_⟩
        intro d nontrig passive
        by_cases ext : RejectExternal d = true
        · rw [ite_eq_left ext]
          have cf := walk.callFacts ins'
          cases d <;> first | contradiction | exact engine_reap_noExternalZombie _ cf.zombies |
            exact engine_network_absent _ _ (cf.socketAbsent _)
        rw [ite_eq_right ext]
        have other : ¬ External d := by
          cases d <;> try exact id
          case trigger f a => exact (nontrig f a rfl).elim
          all_goals contradiction
        rcases mot.2 d passive other with rej | ⟨tid, rfl, sched⟩ | ⟨y, go, _, done_ | ⟨j, lt, rem, rnk''⟩⟩
        · simp [Step, rej]
        · have liveR : ¬ AllocatorRetDecision l outer x' (.schedule tid) := by
            rintro ⟨_, _, _, bad, _⟩; cases bad
          have rem := ins'.step liveR sched
          have eff := (pipeRowOf ins' inv' hstop).effects (step_next sched).1
          simp only [Step, (step_next sched).1, Ladder.exitStatus?, List.findSome?_nil,
            Option.isSome_none, Bool.false_eq_true, ite_false]
          exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt], .inl trivial, m,
            .inr ⟨_, x', acc', m, rfl, rfl, rem, keepInterior ins' inv' hstop sched eff rem,
              log'.step _, rnk'⟩, by simp [Ladder.productive]⟩
        · have seen := obsOf ins' inv' hstop go
          simp only [Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil,
            Option.isSome_none, Bool.false_eq_true, ite_false]
          exact ⟨seen.1, seen.2, .inl trivial, 0, .inl done_,
            by have := unitProductive d; have := rnk'.positive; omega⟩
        · have seen := obsOf ins' inv' hstop go
          have next := log'.step d
          rw [ins'.physical.2] at next
          have eff := (pipeRowOf ins' inv' hstop).effects (step_next go).1
          simp only [Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil,
            Option.isSome_none, Bool.false_eq_true, ite_false]
          exact ⟨seen.1, seen.2, .inl trivial, j,
            .inr ⟨_, y, _, j, rfl, rfl, rem, keepInterior ins' inv' hstop go eff rem, next, rnk''⟩,
            by have := unitProductive d; omega⟩
      count := by
        rintro s m d y es (done_ | ⟨now', x', acc', ord, rfl, rfl, ins', inv', log', rnk'⟩) plain go
        · exact stopCount done_ plain go
        by_cases hstop : stop x'.machine
        · exact stopCount hstop plain go
        by_cases ext : External d
        · have cf := walk.callFacts ins'
          have rej : Engine.step P x'.machine d = .reject := by
            cases d <;> try contradiction
            case trigger f a => exact (plain f a rfl).elim
            case reapExternal pid => exact engine_reap_noExternalZombie pid cf.zombies
            case network id ev => exact engine_network_absent id ev (cf.socketAbsent id)
          rw [rej] at go; contradiction
        have mot := rnk'.ordinary (stop := fun _ z => stop z.machine)
          ins' log' ranked.post noExit (fun a z step => replyAdvOf ins' inv' hstop step)
          (fun ag run ret post => by
            obtain ⟨v, pop, back⟩ := postRet ins' inv' log' ag run ret post
            exact ⟨v, pop, fun i z step ag' run' only' => (back i z hstop step ag' run' only').1⟩)
        rcases mot.2 d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next go) ext with rej | ⟨_, rfl, sched⟩ | ⟨z, moved, replyOrSame, _⟩
        · rw [rej] at go; contradiction
        · rw [(step_next sched).1] at go; cases go; exact Nat.le_refl _
        · rw [(step_next moved).1] at go; cases go
          rcases replyOrSame with ⟨a, rfl⟩ | files
          · exact replyArmed ins' inv' moved
          · simp only [armedCount, armedTimers, files, Nat.le_refl]
      expiry := by
        rintro s m f a y (done_ | ⟨now', x', acc', ord, rfl, rfl, ins', inv', log', rnk'⟩) go
        · exact .inl (stopTrigger done_ go)
        by_cases hstop : stop x'.machine
        · exact .inl (stopTrigger hstop go)
        rcases rnk'.agrees.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, fired, _⟩
        · rw [step_reject.mp rej] at go; contradiction
        have eqn := (step_next fired).1
        rw [go] at eqn; cases eqn
        have prior : ¬ AllocatorRetDecision l outer x' (.trigger f a) := by
          rintro ⟨_, _, _, bad, _⟩; cases bad
        have rem := ins'.step prior fired
        have eff := (pipeRowOf ins' inv' hstop).effects (step_next fired).1
        exact .inr ⟨_, _, acc', m, rfl, rfl, rem, keepInterior ins' inv' hstop fired eff rem,
          log'.step _, rnk'.expiry ranked ins' fired⟩
    }
    have hab := armedBound inside inv
    exact ⟨E, k, .inr ⟨now, x, acc, k, rfl, rfl, inside, inv, log, rank⟩, by omega⟩
  have h0 : AllocatorInterior l instrs ds start outer (ds ++ []) start := by
    simpa only [List.append_nil] using AllocatorInterior.entryState (G := instrs) (stack := outer) ex0 at0
  obtain ⟨_, progress, _, start_⟩ := body
  have steps0 := progress.callSteps n [] t start_
  have log0 : NativeReplies l ds (ds ++ []) [] := by
    simpa only [List.append_nil] using NativeReplies.start (l := l) (entry := ds)
  have rank0 : ScopedRank l S c outer (n + 1) [] start := .running ag0 run0 only0 steps0
  let w : RowWalk l site (atPrefix l ds) instrs I := {
    safe := fun h => by
      rcases h with ⟨inside, inv, _⟩ | ⟨_, hs, _, _⟩
      · exact safe inside inv
      · exact hs
    pipe := fun h => by
      rcases h with ⟨inside, inv, _⟩ | ⟨_, _, hp, _⟩
      · exact pipe inside inv
      · exact hp
    request := fun h before pend => by
      rcases h with ⟨inside, inv, _⟩ | ⟨hs, _, _, _⟩
      · exact request inside inv before pend
      · exact (before hs).elim
    step := by
      rintro p x y d (⟨inside, inv, k, acc, hk, log, rank⟩ | ⟨hs, _, _, _⟩) before go effects
      · by_cases ext : External d
        · cases d with
          | trigger f a =>
            have prior : ¬ AllocatorRetDecision l outer x (.trigger f a) := by
              rintro ⟨_, _, _, bad, _⟩; cases bad
            have rem : AllocatorInterior l instrs ds start outer (ds ++ (p ++ [.trigger f a])) y := by
              simpa only [List.append_assoc] using inside.step prior go
            have log' : NativeReplies l ds (ds ++ (p ++ [.trigger f a])) acc := by
              simpa only [List.append_assoc, replyAfter] using log.step (.trigger f a)
            exact .inl ⟨rem, by simpa only [List.append_assoc] using keepInterior inside inv before go effects (inside.step prior go),
              k, acc, hk, log', rank.expiry ranked inside go⟩
          | reapExternal pid =>
            have cf := walk.callFacts inside
            rw [vm_reject (engine_reap_noExternalZombie pid cf.zombies)] at go; contradiction
          | network id ev =>
            have cf := walk.callFacts inside
            rw [vm_reject (engine_network_absent id ev (cf.socketAbsent id))] at go; contradiction
          | _ => contradiction
        have mot := rank.ordinary
          (stop := fun pos z => stop z.machine ∧ Safe l.initial z.machine l.tid l.ports ∧
            PipeFrame l z.machine ∧ SitesFrom l site.back pos)
          inside log ranked.post noExit (fun a z step => replyAdvOf inside inv before step)
          (fun ag run ret post => by
            obtain ⟨v, pop, back⟩ := postRet inside inv log ag run ret post
            exact ⟨v, pop, fun i z step ag' run' only' =>
              let r := back i z before step ag' run' only'
              ⟨r.1, r.2.1, r.2.2.1, .boundary r.2.2.2⟩⟩)
        rcases mot.2 d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next (step_next go).1) ext with rej | ⟨tid, rfl, sched⟩ | ⟨z, moved, _, done_ | ⟨j, lt, rem, rnk'⟩⟩
        · rw [vm_reject rej] at go; contradiction
        · rw [go] at sched; cases sched
          have liveR : ¬ AllocatorRetDecision l outer x (.schedule tid) := by
            rintro ⟨_, _, _, bad, _⟩; cases bad
          have rem : AllocatorInterior l instrs ds start outer (ds ++ (p ++ [.schedule tid])) x := by
            simpa only [List.append_assoc] using inside.step liveR go
          have log' : NativeReplies l ds (ds ++ (p ++ [.schedule tid])) acc := by
            simpa only [List.append_assoc, replyAfter] using log.step (.schedule tid)
          exact .inl ⟨rem, by simpa only [List.append_assoc] using keepInterior inside inv before go effects (inside.step liveR go),
            k, acc, hk, log', rank⟩
        · rw [go] at moved; cases moved
          exact .inr ⟨done_.1, done_.2.1, done_.2.2.1, by simpa only [List.append_assoc] using done_.2.2.2⟩
        · rw [go] at moved; cases moved
          have rem' : AllocatorInterior l instrs ds start outer (ds ++ (p ++ [d])) y := by
            simpa only [List.append_assoc] using rem
          have log' := log.step d
          rw [inside.physical.2] at log'
          have log'' : NativeReplies l ds (ds ++ (p ++ [d])) (replyAfter acc x.machine d) := by
            simpa only [List.append_assoc] using log'
          exact .inl ⟨rem', by simpa only [List.append_assoc] using keepInterior inside inv before go effects rem,
            j, _, by omega, log'', rnk'⟩
      · exact (before hs).elim
    observe := fun h before notPipe go => by
      rcases h with ⟨inside, inv, _⟩ | ⟨hs, _, _, _⟩
      · exact observeOther inside inv before notPipe go
      · exact (before hs).elim
    reads := fun h before => by
      rcases h with ⟨inside, inv, _⟩ | ⟨hs, _, _, _⟩
      · exact reads inside inv before
      · exact (before hs).elim
    calls := fun h before => by
      rcases h with ⟨inside, inv, _⟩ | ⟨hs, _, _, _⟩
      · exact calls inside inv before
      · exact (before hs).elim
    budget := B
    externalStep := by
      rintro p x d (⟨inside, inv, k, acc, hk, log, rank⟩ | ⟨hs, hsafe, hpipe, _⟩) ext
      · by_cases hstop : stop x.machine
        · exact stopExternal hstop (safe inside inv) (pipe inside inv) ext
        have cf := walk.callFacts inside
        cases d with
        | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid cf.zombies)
        | network id ev => exact .inl (engine_network_absent id ev (cf.socketAbsent id))
        | trigger f a =>
          rcases rank.agrees.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, fired, _⟩
          · exact .inl (step_reject.mp rej)
          have prior : ¬ AllocatorRetDecision l outer x (.trigger f a) := by
            rintro ⟨_, _, _, bad, _⟩; cases bad
          have rem := inside.step prior fired
          have eff := (pipeRowOf inside inv hstop).effects (step_next fired).1
          exact .inr ⟨f, a, _, rfl, fired,
            expContOf rem (keepInterior inside inv hstop fired eff rem) (log.step _) (rank.expiry ranked inside fired) hk⟩
        | _ => contradiction
      · exact stopExternal hs hsafe hpipe ext
  }
  have pipeRowW : ∀ {p x}, I p x → ¬ stop x.machine → PipeRow l x.machine := fun h before =>
    ⟨w.pipe h, fun e pend => by
      obtain ⟨q, ⟨r⟩⟩ := w.request h before pend
      exact ⟨r, device.transfer pend (w.pipe h) (w.safe h) q r⟩⟩
  let sh : ScopedHandoff l ds start site.back stop S c outer I := {
    safe := fun _ h => w.safe h
    pipes := fun _ h before => pipeRowW h before
    observeOther := fun _ h before notPipe go => w.observe h before notPipe go
    step := fun _ h before go => w.step h before go ((pipeRowW h before).effects (step_next go).1)
    interior := fun _ h before => by
      rcases h with ⟨inside, inv, _⟩ | ⟨hs, _, _, _⟩
      · exact sites inside inv before
      · exact (before hs).elim
    boundary := fun _ h done_ => by
      rcases h with ⟨inside, inv, _⟩ | ⟨_, _, _, hbd⟩
      · exact boundary inside inv done_
      · exact hbd
    expiryBudget := B
    quiet := fun _ h ext => w.externalStep h ext
    ranked := ranked.toLogged
    reads := fun _ h before => w.reads h before
    calls := fun _ h before => w.calls h before
  }
  have startI : I [] start :=
    .inl ⟨h0, by simpa only [List.append_nil] using initInv, n + 1, [], Nat.le_refl _, log0, rank0⟩
  have sites0 : SitesFrom l site.back ds := by
    have cov := sh.cover noExit (fun {p z acc u o} _ invZ before log ag run _ ret post => by
      rcases invZ with ⟨inside, inv, _⟩ | ⟨hs, _, _, _⟩
      · obtain ⟨v, pop, back⟩ := postRet inside inv log ag run ret post
        refine ⟨v, pop, fun i y go _ ag' run' only' => ?_⟩
        exact .boundary (back i y before go ag' run' only').2.2.2
      · exact (before hs).elim) h0 startI log0 rank0
    simpa only [List.append_nil] using cov
  exact ⟨I, w, rfl, startI, sites0⟩

/-! ## `CallsSpec mayFault` whole-row bridge (for `chat` / `ChatInteriorWalk`) -/

/-- Remaining ordinary decisions of a `CallsSpec mayFault` invocation (supporting
    both `mayFault = false` and `mayFault = true`, including `exit` and `fault`
    endpoints as in `chat`'s `Public.spec`). -/
inductive ScopedRankMayFault (l : Launch) {mayFault : Bool} (S : CallsSpec mayFault)
    (c : S.Ctx) (stack : List (Frame KernelData)) :
    Nat → List (KernelState × Decision) → State image → Prop where
  | running {n acc x u} (ag : Agrees instrs.lifting x) (run : Running x l.tid u)
      (alone : OnlyTask x.machine l.tid)
      (suffix : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c stack l.tid ReplyHistory []) n acc u) :
      ScopedRankMayFault l S c stack (n + 1) acc x
  | pending {n acc x args fn f site cont frames ready regs mem} (keeps : ExpiryKeeps ready)
      (call : CallAt instrs.lifting l.tid args fn f site cont frames ready x regs mem)
      (answers : ∀ y regs m, CallAt instrs.lifting l.tid args fn f site cont frames ready y regs m →
        ReplyEvery instrs.knows l.tid y)
      (resume : ∀ y regs m a z u, CallAt instrs.lifting l.tid args fn f site cont frames ready y regs m →
        (linuxUserVM image instrs.knows).step y (.reply a) = .next z [] → Running z l.tid u →
        CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps
          (CallsEnd (K := instrs.knows) image S c stack l.tid ReplyHistory []) n
          (acc ++ ReplyHistory y.machine (.reply a)) u) :
      ScopedRankMayFault l S c stack (n + 2) acc x

theorem ScopedRankMayFault.positive {l mayFault S c stack n acc x}
    (h : ScopedRankMayFault (mayFault := mayFault) l S c stack n acc x) : 0 < n := by
  cases h <;> omega

private theorem ScopedRankMayFault.facts {l mayFault S c stack n acc x}
    (h : ScopedRankMayFault (mayFault := mayFault) l S c stack n acc x)
    (reads : PendingReadOpen x.machine l.tid) (calls : PendingCallAllowed x.machine l.tid) :
    StateFacts x.machine l.tid := by
  cases h with
  | running ag run _ _ => exact StateFacts.of_running ag run
  | pending _ call _ _ => exact StateFacts.of_pendingCall_reads call.pending reads calls

theorem ScopedRankMayFault.agrees {l mayFault S c stack n acc x}
    (h : ScopedRankMayFault (mayFault := mayFault) l S c stack n acc x) :
    Agrees instrs.lifting x := by
  cases h with
  | running ag _ _ _ => exact ag
  | pending _ call _ _ => exact call.agrees

private theorem callsObserved_replyHistory (rs : List (KernelState × Decision)) :
    callsObserved ReplyHistory rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simpa only [callsObserved, List.flatMap_cons, ReplyHistory, List.singleton_append] using
      congrArg (List.cons r) ih

/-- Whole-row `RowWalk` + `SitesFrom` assembly for any `CallsSpec mayFault`
    (including `mayFault = true` with non-empty `exit` and `fault` endpoints,
    matching `Certificates.ChatCode.ChatInteriorWalk`). Non-normal endpoints (`exit` and
    `fault`) hand off cleanly into a terminal `RowWalk` slice `Term` (which can
    be `fun _ _ => False` with `termReserve = 0` when `noExit` and `noFault`
    hold). -/
theorem wholeRowWalk_mayFault {l : Launch} {site : Site} {mayFault : Bool}
    {S : CallsSpec mayFault} {c : S.Ctx} {ds : List Decision}
    {start : State image} {outer : List (Frame KernelData)} {t : Thread KernelData}
    {n termReserve : Nat} (device : PipeDevice l)
    (body : CallsSegment instrs.lifting l.tid ReplyHistory
      (CallsEnd (K := instrs.knows) image S c outer l.tid ReplyHistory []) n [] t)
    (ex0 : (Ladder.trace P l.initial ds).ending = .exhausted)
    (at0 : atPrefix l ds = start.machine)
    (ag0 : Agrees instrs.lifting start) (run0 : Running start l.tid t)
    (only0 : OnlyTask start.machine l.tid)
    (Inv : List Decision → State image → Prop)
    (Term : List Decision → State image → Prop)
    (initInv : Inv [] start)
    (termWalk : RowWalk l site (atPrefix l ds) instrs Term)
    (termBudget : termWalk.budget ≤ termReserve + n + 1 + armedCount l.initial.external)
    (termSites : ∀ {p x}, Term p x → (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted →
      atPrefix l (ds ++ p) = x.machine → SitesFrom l site.back (ds ++ p))
    (invSafe : ∀ {p x}, Inv p x → Safe l.initial x.machine l.tid l.ports)
    (invPipe : ∀ {p x}, Inv p x → PipeFrame l x.machine)
    (invRequest : ∀ {p x e}, Inv p x → ¬ RowStop l site (atPrefix l ds) x.machine →
      PendingPipe l x.machine e → PipeQuiet x.machine ∧ Nonempty (PipeRequest l x.machine e))
    (invStep : ∀ {p x y d}, Inv p x → ¬ RowStop l site (atPrefix l ds) x.machine →
      (linuxUserVM image instrs.knows).step x d = .next y [] →
      PipeEffects l x.machine d y.machine → Inv (p ++ [d]) y)
    (invObserveOther : ∀ {p x y d}, Inv p x → ¬ RowStop l site (atPrefix l ds) x.machine →
      ¬ PipeReplyAt l x.machine d →
      (linuxUserVM image instrs.knows).step x d = .next y [] → Observed l x.machine d)
    (invZombies : ∀ {p x}, Inv p x → NoExternalZombie x.machine.external)
    (invSockets : ∀ {p x id}, Inv p x → x.machine.external.socket? id = none)
    (invReplyArmed : ∀ {p x a y}, Inv p x →
      (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] →
      armedCount y.machine.external ≤ armedCount x.machine.external)
    (invArmedBound : ∀ {p x}, Inv p x → armedCount x.machine.external ≤ armedCount l.initial.external)
    (invSites : ∀ {p x}, Inv p x → ¬ RowStop l site (atPrefix l ds) x.machine → SiteFacts l (ds ++ p))
    (invBoundary : ∀ {p x}, Inv p x → RowStop l site (atPrefix l ds) x.machine →
      SitesFrom l site.back (ds ++ p))
    (restartsRunning : ∀ {p x y file answers m acc u}, Inv p x →
      Agrees instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c outer l.tid ReplyHistory []) m acc u →
      (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y [] →
      Agrees instrs.lifting y ∧ Running y l.tid (u.withStore y.machine.external) ∧
        OnlyTask y.machine l.tid ∧
        CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps
          (CallsEnd (K := instrs.knows) image S c outer l.tid ReplyHistory []) m acc
          (u.withStore y.machine.external))
    (stopTrigger : ∀ {s file answers t'}, RowStop l site (atPrefix l ds) s →
      Engine.step P s (.trigger file answers) = .next t' [] →
      RowStop l site (atPrefix l ds) t')
    (stopCount : ∀ {s d t' es}, RowStop l site (atPrefix l ds) s →
      (∀ file answers, d ≠ .trigger file answers) →
      Engine.step P s d = .next t' es → armedCount t'.external ≤ armedCount s.external)
    (stopExternal : ∀ {x d}, RowStop l site (atPrefix l ds) x.machine →
      Safe l.initial x.machine l.tid l.ports → PipeFrame l x.machine → External d →
      Engine.step P x.machine d = .reject ∨
      ∃ file answers y, d = .trigger file answers ∧
        (linuxUserVM image instrs.knows).step x d = .next y [] ∧
        ExpiryContinuation l (RowStop l site (atPrefix l ds)) y.machine
          (termReserve + n + 1 + armedCount l.initial.external))
    (postRet : ∀ {p x acc u o}, Inv p x → NativeReplies l ds (ds ++ p) acc →
      Agrees instrs.lifting x → Running x l.tid u →
      ReturnThread image outer o u → S.post c o acc →
      ∃ v, Thread.ret image outer o = .next v ∧
        ∀ i y, ¬ RowStop l site (atPrefix l ds) x.machine →
          (linuxUserVM image instrs.knows).step x (.run i) = .next y [] →
          Agrees instrs.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
          RowStop l site (atPrefix l ds) y.machine ∧
          Safe l.initial y.machine l.tid l.ports ∧
          PipeFrame l y.machine ∧
          SiteBoundary l site.back ((ds ++ p) ++ [.run i]))
    (exitToTerm : ∀ {p x u rs}, Inv p x →
      Agrees instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      (ExitThread image l.tid (fun _ _ => True) u ∨ HltThread image l.tid (fun _ => True) u) →
      S.exit c l.tid u rs →
      Term p x ∧ ExpiryContinuation l (RowStop l site (atPrefix l ds)) x.machine termReserve)
    (faultToTerm : mayFault = true → ∀ {p x u rs}, Inv p x →
      Agrees instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      S.StoreFaultEvidence instrs.knows image l.tid u →
      S.fault instrs.knows c l.tid u rs →
      Term p x ∧ ExpiryContinuation l (RowStop l site (atPrefix l ds)) x.machine termReserve)
    (invReads : ∀ {p x}, Inv p x → ¬ RowStop l site (atPrefix l ds) x.machine →
      PendingReadOpen x.machine l.tid)
    (invCalls : ∀ {p x}, Inv p x → ¬ RowStop l site (atPrefix l ds) x.machine →
      PendingCallAllowed x.machine l.tid) :
    ∃ (I : List Decision → State image → Prop)
      (w : RowWalk l site (atPrefix l ds) instrs I),
      w.budget = termReserve + n + 1 + armedCount l.initial.external ∧
      I [] start ∧
      SitesFrom l site.back ds := by
  let stop := RowStop l site (atPrefix l ds)
  let B := termReserve + n + 1 + armedCount l.initial.external
  have pipeRowOf : ∀ {p x}, Inv p x → ¬ stop x.machine → PipeRow l x.machine := fun inv before =>
    ⟨invPipe inv, fun e pend => by
      obtain ⟨q, ⟨r⟩⟩ := invRequest inv before pend
      exact ⟨r, device.transfer pend (invPipe inv) (invSafe inv) q r⟩⟩
  have obsOf : ∀ {p x y d}, Inv p x → ¬ stop x.machine →
      (linuxUserVM image instrs.knows).step x d = .next y [] → Observed l x.machine d :=
    fun {p x y d} inv before go => by
      by_cases atPipe : PipeReplyAt l x.machine d
      · cases d <;> try contradiction
        rename_i answers
        obtain ⟨e, pending⟩ := atPipe
        obtain ⟨r, returned⟩ := (pipeRowOf inv before).effects (step_next go).1 e pending
        obtain ⟨_, _, completed, _, _, _, allowed, _⟩ := returned.completed
        exact ⟨by simpa [Composition.callAt, completed] using allowed, by simp [Composition.decodeAt]⟩
      · exact invObserveOther inv before atPipe go
  have replyAdvOf : ∀ {p x a y}, Inv p x → ¬ stop x.machine →
      (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] → Advance x.machine :=
    fun {p x a y} inv before go => by
      by_cases atPipe : ∃ e, PendingPipe l x.machine e
      · obtain ⟨e, pending⟩ := atPipe
        obtain ⟨_, turn⟩ := (pipeRowOf inv before).pending e pending
        exact turn.advance
      · exact advanceOfProductive (step_next go).1 rfl
  have rankExpiry : ∀ {p x y k acc file answers}, Inv p x →
      ScopedRankMayFault l S c outer k acc x →
      (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y [] →
      ScopedRankMayFault l S c outer k acc y := by
    intro p x y k acc file answers inv rank go
    cases rank with
    | running ag run alone suffix =>
      obtain ⟨ag', run', alone', suffix'⟩ := restartsRunning inv ag run alone suffix go
      exact .running ag' run' alone' suffix'
    | pending keeps call every resume =>
      rcases call.agrees.trigger_every file answers with rej | ⟨_, _, _, time, found, target, armed, fired, _⟩
      · rw [rej] at go; contradiction
      rw [fired] at go; cases go
      exact .pending keeps (call.expired instrs keeps time found target armed) every resume
  have splitEnd : ∀ {p x acc u}, Inv p x → NativeReplies l ds (ds ++ p) acc →
      Agrees instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      CallsEnd (K := instrs.knows) image S c outer l.tid ReplyHistory [] acc u →
      (∃ o, ReturnThread image outer o u ∧ S.post c o acc) ∨
        (Term p x ∧ ExpiryContinuation l stop x.machine termReserve) := by
    intro p x acc u inv _ ag run alone endAt
    cases mayFault with
    | false =>
      rcases endAt with ⟨F, o, rs, hf, last, st, fin, post, obs⟩ | ⟨halt, rs, hexit, _⟩
      · have hacc : acc = rs := by simpa only [List.nil_append, callsObserved_replyHistory] using obs
        exact .inl ⟨o, ⟨F, hf, last, st, fin⟩, hacc ▸ post⟩
      · exact .inr (exitToTerm inv ag run alone halt hexit)
    | true =>
      rcases endAt with (⟨F, o, rs, hf, last, st, fin, post, obs⟩ | ⟨halt, rs, hexit, _⟩) | ⟨fault, rs, hfault, _⟩
      · have hacc : acc = rs := by simpa only [List.nil_append, callsObserved_replyHistory] using obs
        exact .inl ⟨o, ⟨F, hf, last, st, fin⟩, hacc ▸ post⟩
      · exact .inr (exitToTerm inv ag run alone halt hexit)
      · exact .inr (faultToTerm rfl inv ag run alone fault hfault)
  -- Active states carry `Inv p x`, `NativeReplies`, and `ScopedRankMayFault`;
  -- completed states land in `stop` (normal RET) or `Term` (exit/fault).
  let I (p : List Decision) (x : State image) : Prop :=
    Term p x ∨
    (stop x.machine ∧ Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine ∧
      SitesFrom l site.back (ds ++ p)) ∨
    (Inv p x ∧ (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted ∧
      atPrefix l (ds ++ p) = x.machine ∧
      ∃ k acc, k ≤ n + 1 ∧ NativeReplies l ds (ds ++ p) acc ∧ ScopedRankMayFault l S c outer k acc x)
  -- Helper classifying one non-external step from an active `(Inv, ScopedRankMayFault)`.
  have activeMove : ∀ {p x k acc}, Inv p x → ¬ stop x.machine →
      (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted →
      atPrefix l (ds ++ p) = x.machine →
      NativeReplies l ds (ds ++ p) acc → ScopedRankMayFault l S c outer k acc x →
      (Term p x ∧ ExpiryContinuation l stop x.machine termReserve) ∨
      (Advance x.machine ∧ ∀ d, NoOutsidePipeActions d → ¬ External d →
        Engine.step P x.machine d = .reject ∨
        (∃ tid, d = .schedule tid ∧ (linuxUserVM image instrs.knows).step x d = .next x []) ∨
        ∃ y, (linuxUserVM image instrs.knows).step x d = .next y [] ∧
          ((∃ a, d = .reply a) ∨ y.machine.external.openFiles = x.machine.external.openFiles) ∧
          ((stop y.machine ∧ Safe l.initial y.machine l.tid l.ports ∧ PipeFrame l y.machine ∧
              SitesFrom l site.back ((ds ++ p) ++ [d])) ∨
            ∃ j < k, ScopedRankMayFault l S c outer j (replyAfter acc x.machine d) y)) := by
    intro p x k acc inv before ex at_ log rank
    cases rank with
    | @running steps _ _ u ag run alone suffix =>
      cases suffix with
      | stop endAt =>
        rcases splitEnd inv log ag run alone endAt with ⟨o, ret, post⟩ | hterm
        · right
          obtain ⟨v, pop, back⟩ := postRet inv log ag run ret post
          have inst := ret.step.trans pop
          obtain ⟨_, enabled, _⟩ := instrs.run_step inst ag run {}
          refine ⟨advanceOfProductive (step_next enabled).1 rfl, fun d passive other => ?_⟩
          rcases ag.lone_running instrs run alone inst d with rej | ⟨rfl, sched⟩ |
            ⟨i, y, rfl, go, hr, ha, ho, same⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact .inl (step_reject.mp rej)
          · exact .inr (.inl ⟨_, rfl, sched⟩)
          · have r := back i y before go ha hr ho
            exact .inr (.inr ⟨y, go, .inr same.openFiles, .inl ⟨r.1, r.2.1, r.2.2.1, .boundary r.2.2.2⟩⟩)
          all_goals first | exact (other trivial).elim | exact passive.elim
        · exact .inl hterm
      | step inst tail =>
        right
        obtain ⟨_, enabled, _⟩ := instrs.run_step inst ag run {}
        refine ⟨advanceOfProductive (step_next enabled).1 rfl, fun d passive other => ?_⟩
        rcases ag.lone_running instrs run alone inst d with rej | ⟨rfl, sched⟩ |
          ⟨i, y, rfl, go, hr, ha, ho, same⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr (.inl ⟨_, rfl, sched⟩)
        · exact .inr (.inr ⟨y, go, .inr same.openFiles, .inr ⟨_, Nat.lt_succ_self _, .running ha hr ho tail⟩⟩)
        all_goals first | exact (other trivial).elim | exact passive.elim
      | @call m _ _ args store f fn site' cont frames pred keep inst sys ready every tail =>
        right
        obtain ⟨_, enabled, _⟩ := ag.run_call instrs run inst sys {}
        refine ⟨advanceOfProductive (step_next enabled).1 rfl, fun d passive other => ?_⟩
        rcases ag.lone_call instrs run alone inst sys d with rej | ⟨rfl, sched⟩ |
          ⟨i, y, rfl, go, ha, ho, phase, regs, pending, number, values⟩ |
          ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inl (step_reject.mp rej)
        · exact .inr (.inl ⟨_, rfl, sched⟩)
        · obtain ⟨task, found, user⟩ := run.user
          have stored := ((ag.tasks l.tid _ run.position).user found user).2.2.2.2.2
          have atCall : CallAt instrs.lifting l.tid args fn f site' cont frames pred y regs x.machine.external :=
            ⟨ha, pending, number, values, ho, stored ▸ ready, phase⟩
          have hfiles : y.machine.external.openFiles = x.machine.external.openFiles := by
            obtain ⟨_, _, _, _, _, heq⟩ := phase
            rw [heq]; rfl
          exact .inr (.inr ⟨y, go, .inr hfiles, .inr ⟨m + 2, Nat.lt_succ_self _, .pending keep atCall every tail⟩⟩)
        all_goals first | exact (other trivial).elim | exact passive.elim
    | @pending m _ _ args fn f site' cont frames pred regs mem keep call every tail =>
      right
      obtain ⟨a₀, z₀, enabled⟩ := (every _ _ _ call).some
      refine ⟨replyAdvOf inv before enabled, fun d passive other => ?_⟩
      rcases call.pending.any call.agrees d with rej | ⟨rfl, sched⟩ | ⟨a, rfl⟩ |
        ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩
      · exact .inl (step_reject.mp rej)
      · exact .inr (.inl ⟨_, rfl, sched⟩)
      · rcases (every _ _ _ call).every a with rej | ⟨z, u, go, run, solo, _⟩
        · exact .inl (step_reject.mp rej)
        exact .inr (.inr ⟨z, go, .inl ⟨a, rfl⟩,
          .inr ⟨m + 1, Nat.lt_succ_self _,
            .running (call.agrees.of_step instrs.runRule go) run solo (tail _ _ _ a z u call go run)⟩⟩)
      all_goals first | exact (other trivial).elim | exact passive.elim
  have expContOf : ∀ {p x k acc}, Inv p x →
      (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted →
      atPrefix l (ds ++ p) = x.machine →
      NativeReplies l ds (ds ++ p) acc → ScopedRankMayFault l S c outer k acc x →
      k ≤ n + 1 → ExpiryContinuation l stop x.machine B := by
    intro p x k acc inv ex at_ log rank hk
    let live (s : KernelState) (m : Nat) : Prop :=
      stop s ∨
      (∃ (tail : ExpiryInvariant l stop) (j : Nat), j ≤ m ∧ tail.live s j) ∨
      ∃ p' x' acc' ord, m = termReserve + ord ∧ x'.machine = s ∧ Inv p' x' ∧
        (Ladder.trace P l.initial (ds ++ p')).ending = .exhausted ∧
        atPrefix l (ds ++ p') = x'.machine ∧
        NativeReplies l ds (ds ++ p') acc' ∧ ScopedRankMayFault l S c outer ord acc' x'
    let E : ExpiryInvariant l stop := {
      live := live
      facts := by
        rintro s m (stopped | ⟨tail, _, _, live'⟩ | ⟨_, x', _, _, _, rfl, inv', _, _, _, rank'⟩) before
        · exact (before stopped).elim
        · exact tail.facts live' before
        · exact rank'.facts (invReads inv' before) (invCalls inv' before)
      turn := by
        rintro s m (done_ | ⟨tail, j, hjm, hlive⟩ | ⟨p', x', acc', ord, rfl, rfl, inv', ex', at', log', rnk'⟩)
        · exact .inl done_
        · rcases tail.turn hlive with done_ | ⟨hs, adv, steps⟩
          · exact .inl done_
          refine .inr ⟨hs, adv, fun d plain passive => ?_⟩
          have st := steps d plain passive
          by_cases rej : RejectExternal d = true
          · simpa only [ite_eq_left rej] using st
          rw [ite_eq_right rej] at st ⊢
          obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hjm
          exact st.extend (extra := extra) (fun _ i h => .inr (.inl ⟨tail, i, by omega, h⟩))
        by_cases hstop : stop x'.machine
        · exact .inl hstop
        rcases activeMove inv' hstop ex' at' log' rnk' with ⟨_, ⟨tail, j, hlive, hj⟩⟩ | ⟨adv, mot⟩
        · rcases tail.turn hlive with done_ | ⟨hs, adv, steps⟩
          · exact .inl done_
          refine .inr ⟨hs, adv, fun d plain passive => ?_⟩
          have st := steps d plain passive
          by_cases rej : RejectExternal d = true
          · simpa only [ite_eq_left rej] using st
          rw [ite_eq_right rej] at st ⊢
          have hjle : j ≤ termReserve + ord := by omega
          obtain ⟨extra, heq⟩ := Nat.exists_eq_add_of_le hjle
          rw [heq]
          exact st.extend (extra := extra) (fun _ i h => .inr (.inl ⟨tail, i, by omega, h⟩))
        · refine .inr ⟨invSafe inv', adv, fun d nontrig passive => ?_⟩
          by_cases ext : RejectExternal d = true
          · rw [ite_eq_left ext]
            cases d <;> first | contradiction |
              exact engine_reap_noExternalZombie _ (invZombies inv') |
              exact engine_network_absent _ _ (invSockets inv')
          rw [ite_eq_right ext]
          have other : ¬ External d := by
            cases d <;> try exact id
            case trigger f a => exact (nontrig f a rfl).elim
            all_goals contradiction
          rcases mot d passive other with rej | ⟨tid, rfl, sched⟩ | ⟨y, go, _, done_ | ⟨j, lt, rnk''⟩⟩
          · simp [Step, rej]
          · have eff := (pipeRowOf inv' hstop).effects (step_next sched).1
            have path := rowPrefixNext ex' (at'.symm ▸ (step_next sched).1)
            simp only [Step, (step_next sched).1, Ladder.exitStatus?, List.findSome?_nil,
              Option.isSome_none, Bool.false_eq_true, ite_false]
            exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt], .inl trivial,
              termReserve + ord,
              .inr (.inr ⟨p' ++ [.schedule tid], x', acc', ord, rfl, rfl,
                invStep inv' hstop sched eff,
                by simpa only [List.append_assoc] using path.1,
                by simpa only [List.append_assoc] using path.2.trans at',
                by simpa only [List.append_assoc, replyAfter] using log'.step (.schedule tid),
                rnk'⟩), by simp [Ladder.productive]⟩
          · have seen := obsOf inv' hstop go
            simp only [Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil,
              Option.isSome_none, Bool.false_eq_true, ite_false]
            exact ⟨seen.1, seen.2, .inl trivial, 0, .inl done_.1,
              by have := unitProductive d; have := rnk'.positive; omega⟩
          · have seen := obsOf inv' hstop go
            have eff := (pipeRowOf inv' hstop).effects (step_next go).1
            have path := rowPrefixNext ex' (at'.symm ▸ (step_next go).1)
            have log'' := log'.step d
            rw [at'] at log''
            simp only [Step, (step_next go).1, Ladder.exitStatus?, List.findSome?_nil,
              Option.isSome_none, Bool.false_eq_true, ite_false]
            exact ⟨seen.1, seen.2, .inl trivial, termReserve + j,
              .inr (.inr ⟨p' ++ [d], y, replyAfter acc' x'.machine d, j, rfl, rfl,
                invStep inv' hstop go eff,
                by simpa only [List.append_assoc] using path.1,
                by simpa only [List.append_assoc] using path.2,
                by simpa only [List.append_assoc] using log'', rnk''⟩),
              by have := unitProductive d; omega⟩
      count := by
        rintro s m d y es (done_ | ⟨tail, j, _, hlive⟩ | ⟨p', x', acc', ord, rfl, rfl, inv', ex', at', log', rnk'⟩) plain go
        · exact stopCount done_ plain go
        · exact tail.count hlive plain go
        by_cases hstop : stop x'.machine
        · exact stopCount hstop plain go
        rcases activeMove inv' hstop ex' at' log' rnk' with ⟨_, ⟨tail, _, hlive, _⟩⟩ | ⟨_, mot⟩
        · exact tail.count hlive plain go
        by_cases ext : External d
        · have rej : Engine.step P x'.machine d = .reject := by
            cases d <;> try contradiction
            case trigger f a => exact (plain f a rfl).elim
            case reapExternal pid => exact engine_reap_noExternalZombie pid (invZombies inv')
            case network id ev => exact engine_network_absent id ev (invSockets inv')
          rw [rej] at go; contradiction
        rcases mot d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next go) ext with rej | ⟨_, rfl, sched⟩ | ⟨z, moved, replyOrSame, _⟩
        · rw [rej] at go; contradiction
        · rw [(step_next sched).1] at go; cases go; exact Nat.le_refl _
        · rw [(step_next moved).1] at go; cases go
          rcases replyOrSame with ⟨a, rfl⟩ | files
          · exact invReplyArmed inv' moved
          · simp only [armedCount, armedTimers, files, Nat.le_refl]
      expiry := by
        rintro s m f a y (done_ | ⟨tail, j, hjm, hlive⟩ | ⟨p', x', acc', ord, rfl, rfl, inv', ex', at', log', rnk'⟩) go
        · exact .inl (stopTrigger done_ go)
        · exact .inr (.inl ⟨tail, j, hjm, tail.expiry hlive go⟩)
        by_cases hstop : stop x'.machine
        · exact .inl (stopTrigger hstop go)
        rcases rnk'.agrees.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, fired, _⟩
        · rw [step_reject.mp rej] at go; contradiction
        have eqn := (step_next fired).1
        rw [go] at eqn; cases eqn
        have eff := (pipeRowOf inv' hstop).effects (step_next fired).1
        have path := rowPrefixNext ex' (at'.symm ▸ (step_next fired).1)
        exact .inr (.inr ⟨p' ++ [.trigger f a], _, acc', ord, rfl, rfl,
          invStep inv' hstop fired eff,
          by simpa only [List.append_assoc] using path.1,
          by simpa only [List.append_assoc] using path.2,
          by simpa only [List.append_assoc, replyAfter] using log'.step (.trigger f a),
          rankExpiry inv' rnk' fired⟩)
    }
    have hab := invArmedBound inv
    exact ⟨E, termReserve + k, .inr (.inr ⟨p, x, acc, k, rfl, rfl, inv, ex, at_, log, rank⟩), by omega⟩
  obtain ⟨_, progress, _, start_⟩ := body
  have steps0 := progress.callSteps n [] t start_
  have ex0' : (Ladder.trace P l.initial (ds ++ [])).ending = .exhausted := by simpa only [List.append_nil] using ex0
  have at0' : atPrefix l (ds ++ []) = start.machine := by simpa only [List.append_nil] using at0
  have log0 : NativeReplies l ds (ds ++ []) [] := by
    simpa only [List.append_nil] using NativeReplies.start (l := l) (entry := ds)
  have rank0 : ScopedRankMayFault l S c outer (n + 1) [] start := .running ag0 run0 only0 steps0
  let w : RowWalk l site (atPrefix l ds) instrs I := {
    safe := fun h => by
      rcases h with ht | ⟨_, hs, _, _⟩ | ⟨inv, _⟩
      · exact termWalk.safe ht
      · exact hs
      · exact invSafe inv
    pipe := fun h => by
      rcases h with ht | ⟨_, _, hp, _⟩ | ⟨inv, _⟩
      · exact termWalk.pipe ht
      · exact hp
      · exact invPipe inv
    request := fun h before pend => by
      rcases h with ht | ⟨hs, _, _, _⟩ | ⟨inv, _⟩
      · exact termWalk.request ht before pend
      · exact (before hs).elim
      · exact invRequest inv before pend
    step := by
      rintro p x y d (ht | ⟨hs, _, _, _⟩ | ⟨inv, ex, at_, k, acc, hk, log, rank⟩) before go effects
      · exact .inl (termWalk.step ht before go effects)
      · exact (before hs).elim
      · by_cases ext : External d
        · cases d with
          | trigger f a =>
            have path := rowPrefixNext ex (at_.symm ▸ (step_next go).1)
            exact .inr (.inr ⟨invStep inv before go effects,
              by simpa only [List.append_assoc] using path.1,
              by simpa only [List.append_assoc] using path.2,
              k, acc, hk,
              by simpa only [List.append_assoc, replyAfter] using log.step (.trigger f a),
              rankExpiry inv rank go⟩)
          | reapExternal pid =>
            rw [vm_reject (engine_reap_noExternalZombie pid (invZombies inv))] at go; contradiction
          | network id ev =>
            rw [vm_reject (engine_network_absent id ev (invSockets inv))] at go; contradiction
          | _ => contradiction
        rcases activeMove inv before ex at_ log rank with ⟨ht, _⟩ | ⟨_, mot⟩
        · exact .inl (termWalk.step ht before go effects)
        rcases mot d (noOutsidePipeActions_of_ne fun _ hid => by subst hid; exact engine_externalPipeEnd_ne_next (step_next go).1) ext with rej | ⟨tid, rfl, sched⟩ | ⟨z, moved, _, done_ | ⟨j, lt, rnk'⟩⟩
        · rw [vm_reject rej] at go; contradiction
        · rw [go] at sched; cases sched
          have path := rowPrefixNext ex (at_.symm ▸ (step_next go).1)
          exact .inr (.inr ⟨invStep inv before go effects,
            by simpa only [List.append_assoc] using path.1,
            by simpa only [List.append_assoc] using path.2.trans at_,
            k, acc, hk,
            by simpa only [List.append_assoc, replyAfter] using log.step (.schedule tid), rank⟩)
        · rw [go] at moved; cases moved
          exact .inr (.inl ⟨done_.1, done_.2.1, done_.2.2.1,
            by simpa only [List.append_assoc] using done_.2.2.2⟩)
        · rw [go] at moved; cases moved
          have path := rowPrefixNext ex (at_.symm ▸ (step_next go).1)
          have log' := log.step d
          rw [at_] at log'
          exact .inr (.inr ⟨invStep inv before go effects,
            by simpa only [List.append_assoc] using path.1,
            by simpa only [List.append_assoc] using path.2,
            j, replyAfter acc x.machine d, by omega,
            by simpa only [List.append_assoc] using log', rnk'⟩)
    observe := fun h before notPipe go => by
      rcases h with ht | ⟨hs, _, _, _⟩ | ⟨inv, _⟩
      · exact termWalk.observe ht before notPipe go
      · exact (before hs).elim
      · exact invObserveOther inv before notPipe go
    reads := fun h before => by
      rcases h with ht | ⟨hs, _, _, _⟩ | ⟨inv, _⟩
      · exact termWalk.reads ht before
      · exact (before hs).elim
      · exact invReads inv before
    calls := fun h before => by
      rcases h with ht | ⟨hs, _, _, _⟩ | ⟨inv, _⟩
      · exact termWalk.calls ht before
      · exact (before hs).elim
      · exact invCalls inv before
    budget := B
    externalStep := by
      rintro p x d (ht | ⟨hs, hsafe, hpipe, _⟩ | ⟨inv, ex, at_, k, acc, hk, log, rank⟩) ext
      · rcases termWalk.externalStep ht ext with rej | ⟨f, a, y, rfl, go, ⟨tail, j, hlive, hj⟩⟩
        · exact .inl rej
        · exact .inr ⟨f, a, y, rfl, go, ⟨tail, j, hlive, Nat.le_trans hj termBudget⟩⟩
      · exact stopExternal hs hsafe hpipe ext
      · by_cases hstop : stop x.machine
        · exact stopExternal hstop (invSafe inv) (invPipe inv) ext
        cases d with
        | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid (invZombies inv))
        | network id ev => exact .inl (engine_network_absent id ev (invSockets inv))
        | trigger f a =>
          rcases rank.agrees.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, fired, _⟩
          · exact .inl (step_reject.mp rej)
          have eff := (pipeRowOf inv hstop).effects (step_next fired).1
          have path := rowPrefixNext ex (at_.symm ▸ (step_next fired).1)
          exact .inr ⟨f, a, _, rfl, fired,
            expContOf (invStep inv hstop fired eff)
              (by simpa only [List.append_assoc] using path.1)
              (by simpa only [List.append_assoc] using path.2)
              (by simpa only [List.append_assoc, replyAfter] using log.step (.trigger f a))
              (rankExpiry inv rank fired) hk⟩
        | _ => contradiction
  }
  have coverSites : ∀ {p x k acc}, Inv p x →
      (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted →
      atPrefix l (ds ++ p) = x.machine →
      NativeReplies l ds (ds ++ p) acc → ScopedRankMayFault l S c outer k acc x →
      SitesFrom l site.back (ds ++ p) := by
    intro p x k acc inv ex at_ log rank tail
    induction tail generalizing p x k acc with
    | nil =>
      intro _
      by_cases done_ : stop x.machine
      · exact invBoundary inv done_ [] (by simpa only [List.append_nil] using ex)
      · exact .inl (by simpa only [List.append_nil] using invSites inv done_)
    | cons d tail ih =>
      intro exhausted
      by_cases before : stop x.machine
      · exact invBoundary inv before (d :: tail) exhausted
      rcases activeMove inv before ex at_ log rank with ⟨ht, _⟩ | ⟨_, mot⟩
      · exact termSites ht ex at_ (d :: tail) exhausted
      have move : Engine.step P x.machine d = .reject ∨
          ∃ y, (linuxUserVM image instrs.knows).step x d = .next y [] ∧
            (SitesFrom l site.back ((ds ++ p) ++ [d]) ∨
              ∃ j, ScopedRankMayFault l S c outer j (replyAfter acc x.machine d) y) := by
        by_cases ext : External d
        · cases d with
          | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid (invZombies inv))
          | network id ev => exact .inl (engine_network_absent id ev (invSockets inv))
          | trigger f a =>
            rcases rank.agrees.trigger_every f a with rej | ⟨_, _, _, _, _, _, _, fired, _⟩
            · exact .inl (step_reject.mp rej)
            exact .inr ⟨_, fired, .inr ⟨k, rankExpiry inv rank fired⟩⟩
          | _ => contradiction
        rcases mot d (passive_of_exhausted P l.initial _ exhausted d (by simp)) ext with rej | ⟨tid, rfl, sched⟩ | ⟨y, go, _, done_ | ⟨j, _, rnk'⟩⟩
        · exact .inl rej
        · exact .inr ⟨x, sched, .inr ⟨k, rank⟩⟩
        · exact .inr ⟨y, go, .inl done_.2.2.2⟩
        · exact .inr ⟨y, go, .inr ⟨j, rnk'⟩⟩
      rcases move with rej | ⟨y, go, more⟩
      · obtain ⟨_, _, accepted, _⟩ := prefixSuccessor exhausted
        rw [at_, rej] at accepted; cases accepted
      have restEx : (Ladder.trace P l.initial (((ds ++ p) ++ [d]) ++ tail)).ending = .exhausted := by
        simpa only [List.append_assoc, List.singleton_append] using exhausted
      have rest : SiteFacts l (((ds ++ p) ++ [d]) ++ tail) ∨
          ∃ front rest, tail = front ++ rest ∧ SiteBoundary l site.back (((ds ++ p) ++ [d]) ++ front) := by
        rcases more with hand | ⟨j, rnk'⟩
        · exact hand tail restEx
        · have eff := (pipeRowOf inv before).effects (step_next go).1
          have path := rowPrefixNext ex (at_.symm ▸ (step_next go).1)
          have log' := log.step d
          rw [at_] at log'
          simpa only [List.append_assoc] using
            ih (invStep inv before go eff)
              (by simpa only [List.append_assoc] using path.1)
              (by simpa only [List.append_assoc] using path.2)
              (by simpa only [List.append_assoc] using log') rnk'
              (by simpa only [List.append_assoc] using restEx)
      rcases rest with facts | ⟨front, rest, rfl, hbd⟩
      · exact .inl (by simpa only [List.append_assoc, List.singleton_append] using facts)
      · exact .inr ⟨d :: front, rest, rfl, by simpa only [List.append_assoc, List.singleton_append] using hbd⟩
  have startI : I [] start :=
    .inr (.inr ⟨initInv, ex0', at0', n + 1, [], Nat.le_refl _, log0, rank0⟩)
  refine ⟨I, w, rfl, startI, ?_⟩
  simpa only [List.append_nil] using coverSites initInv ex0' at0' log0 rank0

end ProvableZdr.Llama2c.Musl.Stdio.Interior
