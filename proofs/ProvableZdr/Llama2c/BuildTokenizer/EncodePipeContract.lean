import ProvableZdr.Llama2c.BuildTokenizer.EncodeReturn
import ProvableZdr.Llama2c.BuildTokenizer.EncodeStart
import ProvableZdr.Llama2c.BuildTokenizer.EncodeIndexReturn
import ProvableZdr.Llama2c.BuildTokenizer.EncodePrologue
import ProvableZdr.Llama2c.BuildTokenizer.EncodePipeBody
import ProvableZdr.Llama2c.BuildTokenizer.EncodeFaultCertificates
import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.ChatLoop.Output.GuideReturn

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Mallocng Musl.Stdio Img.Fn.encode

abbrev Replies := List (KernelState × Decision)

/-- One pipe-mode call to `encode` from either prompt site of `chat`. -/
structure ChatCall where
  launch : Composition.Launch
  loop : Loop.Context
  outer : Call
  site : Prompt.Site
  caller : Regs
  memory : KernelData
  bytes : List UInt8
  pos : Nat
  history : Output.HistoryRule
  persistent : KernelData → Prop
  remNeed : Nat := 0

structure ChatEntry (p : ChatCall) : Prop where
  passed : Prompt.Encode.Handoff p.site p.caller p.memory p.outer.args p.outer.mem p.bytes
  position : (if Prompt.Encode.repeated p.site then ((word p.caller 5).setWidth 32).toNat else 0) = p.pos
  stack : word p.caller 4 = Alloc.sp p.loop.caller
  sampler : word p.caller 13 = word p.loop.caller.args 2
  controls : savedControls p.caller = savedControls p.loop.caller.args
  array : memLoad p.memory (word p.caller 4 + 8) 64 = p.loop.tokens

/-- Normal postcondition of `encode`: returns to chat with `PipeMemoryAt`,
    unchanged pipe sink charge, valid token array/count, remaining `DataRoom`
    reserve (`p.remNeed`), and non-null installed sorted-vocab pointer. -/
structure Returned (p : ChatCall) (o : CFG.Output Value KernelData Reg.count) (rs : Replies) : Prop where
  abi : p.outer.Returns o
  df : o.values[22].get 1 = 0
  logged : p.history.holds rs
  output : Loop.pipeSpent p.launch o.store ≤ Loop.pipeSpent p.launch p.outer.mem
  tokens : ∃ ids, Sequence ids ∧ ids.length ≤ 1152 ∧ Stored o.store p.loop.tokens (Alloc.sp p.loop.caller + 92) ids
  stack : Musl.Fmt.Region o.store (word o.values 4 - 232) 232
  apart : StackApart o.store p.loop.files [(word o.values 4 - 8, 8)]
  memory : ∃ H phase epoch user, Loop.PipeMemoryAt p.launch p.loop o.store H phase epoch user ∧
    p.persistent o.store ∧ p.loop.heapFacts o.store H ∧ Mallocng.DataRoom o.store H p.remNeed ∧
    memLoad o.store (word p.loop.caller.args 6 + 16) 64 ≠ 0

/-- Project `Returned` to the continuation shape carrying remaining `DataRoom`
    reserve (`p.remNeed`), dependent loop heap facts (`p.loop.heapFacts`), and
    non-null installed sorted-vocab index. -/
theorem Returned.normalWithRoom {p o rs} (entry : ChatEntry p) (out : Returned p o rs) :
    p.outer.Returns o ∧ p.history.holds rs ∧
    Loop.pipeSpent p.launch o.store ≤ Loop.pipeSpent p.launch p.outer.mem ∧
    Loop.CountEntry p.loop (Prompt.Encode.repeated p.site) p.pos o.values o.store ∧
    Musl.Fmt.Region o.store (word o.values 4 - 232) 232 ∧
    StackApart o.store p.loop.files [(word o.values 4 - 8, 8)] ∧
    CallsTaskEntry o.store p.loop.tid ∧
    ∃ H phase epoch user, Loop.PipeMemoryAt p.launch p.loop o.store H phase epoch user ∧
      p.persistent o.store ∧ p.loop.heapFacts o.store H ∧ Mallocng.DataRoom o.store H p.remNeed ∧
      memLoad o.store (word p.loop.caller.args 6 + 16) 64 ≠ 0 := by
  obtain ⟨ids, valid, cap, stored⟩ := out.tokens
  obtain ⟨H, phase, epoch, user, mem, alive, facts, room, sortedNz⟩ := out.memory
  exact ⟨out.abi, out.logged, out.output,
    Loop.countFromHandoff entry.passed entry.position entry.stack entry.sampler
      entry.controls entry.array out.abi out.df (stored.chat valid cap).1,
    out.stack, out.apart, mem.task, ⟨H, phase, epoch, user, mem, alive, facts, room, sortedNz⟩⟩

/-- Project `Returned` to the exact continuation shape consumed by chat's
    `Assistant.guide` / `ChatEncodePremises`. -/
theorem Returned.normal {p o rs} (entry : ChatEntry p) (out : Returned p o rs) :
    p.outer.Returns o ∧ p.history.holds rs ∧
    Loop.pipeSpent p.launch o.store ≤ Loop.pipeSpent p.launch p.outer.mem ∧
    Loop.CountEntry p.loop (Prompt.Encode.repeated p.site) p.pos o.values o.store ∧
    Musl.Fmt.Region o.store (word o.values 4 - 232) 232 ∧
    StackApart o.store p.loop.files [(word o.values 4 - 8, 8)] ∧
    CallsTaskEntry o.store p.loop.tid ∧
    ∃ H phase epoch user, Loop.PipeMemoryAt p.launch p.loop o.store H phase epoch user ∧ p.persistent o.store := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, H, phase, epoch, user, mem, alive, _, _, _⟩ := out.normalWithRoom entry
  exact ⟨h1, h2, h3, h4, h5, h6, h7, H, phase, epoch, user, mem, alive⟩

/-- Live caller data outside the tokenizer's output, indexed by the final
    free reply's store and heap. -/
structure CallerFrame (p : ChatCall) (k : KernelData) (H : HeapState)
    (phase : ChatInputPhase) (epoch : KernelData) (user : List UInt8) : Prop where
  room : Musl.Fmt.Region k (Alloc.sp p.loop.caller - 8) 2392
  steps : memLoad k (Alloc.sp p.loop.caller + 44) 32 = 512
  saves : Output.Epilogue.Saved p.loop.caller k
  pointers : ∀ off val, (off, val) ∈ ([(8, p.loop.tokens), (24, word p.loop.caller.args 7),
    (32, word p.loop.caller.args 6), (16, Alloc.sp p.loop.caller + 656),
    (48, Alloc.sp p.loop.caller + 1168), (56, Alloc.sp p.loop.caller + 96)] : List (BitVec 64 × BitVec 64)) →
      memLoad k (Alloc.sp p.loop.caller + off) 64 = val
  timers : Output.VisitTimers epoch k
  userText : CString k (Alloc.sp p.loop.caller + 656) user
  userFit : user.length < 512
  stdio : PipeStdioInv p.launch (FileHeap.owns H) p.loop.files { p.launch.initial with external := k }
  input : ChatInputAt p.launch { p.launch.initial with external := k } phase
  task : CallsTaskEntry k p.loop.tid
  printfRoom : Musl.Fmt.Region k (Alloc.sp p.loop.caller - 232) 232
  printfApart : StackApart k p.loop.files [(Alloc.sp p.loop.caller - 8, 8)]
  output : Loop.pipeSpent p.launch k ≤ Loop.pipeSpent p.launch p.outer.mem
  live : p.persistent k
  heapFacts : p.loop.heapFacts k H
  dataRoom : Mallocng.DataRoom k H p.remNeed
  sortedNonNull : memLoad k (word p.loop.caller.args 6 + 16) 64 ≠ 0

theorem returnAfterFree {p : ChatCall} (entry : ChatEntry p) {v m w} (args : ReleaseArgs p.outer v w m)
    {hc : HeapCall} (call : hc.call = ⟨w, m⟩) (env : hc.E = p.loop.env) {o H phase epoch user ids rs}
    (post : HeapPost hc o H freeScratch none) (allocs : H.allocs = hc.H.allocs.filter (·.1 != word hc.call.args 7))
    (keep : BytesKept hc.call.mem o.store H.allocs) (owned : (p.loop.tokens, 4608) ∈ hc.H.allocs)
    (apart : p.loop.tokens ≠ word v 12) (count : FileHeap.Covered hc.keep (Alloc.sp p.loop.caller + 92) 4)
    (st : Stored m p.loop.tokens (Alloc.sp p.loop.caller + 92) ids) (seq : Sequence ids) (cap : ids.length ≤ 1152)
    (room : CallerFrame p o.store H phase epoch user) (log : p.history.holds rs) : Returned p o rs := by
  have hx : (p.loop.tokens, 4608) ∈ H.allocs := by
    rw [allocs, List.mem_filter]; refine ⟨owned, ?_⟩
    change (p.loop.tokens != word hc.call.args 7) = true
    rw [call]; exact bne_iff_ne.mpr (args.pointer ▸ apart)
  have mem : hc.call.mem = m := congrArg Call.mem call
  have stored := Stored.afterFree (mem ▸ st) cap post keep hx count
  have chat := stored.chat seq cap
  have abi := args.returns (call ▸ post.returns)
  have stack : word o.values 4 = Alloc.sp p.loop.caller := by
    rw [abi.2.1, show p.outer.rsp = word p.caller 4 - 8 from entry.passed.rsp, BitVec.sub_add_cancel, entry.stack]
  have state : Loop.Storage p.loop o.store H (Output.VisitTimers epoch) user := {
    room := room.room, steps := room.steps, saves := room.saves,
    array := room.pointers 8 _ (by simp),
    transformer := room.pointers 24 _ (by simp),
    tokenizer := room.pointers 32 _ (by simp),
    previousUser := room.pointers 16 _ (by simp),
    rendered := room.pointers 48 _ (by simp),
    format := room.pointers 56 _ (by simp),
    allocated := hx, heap := env ▸ post.inv, sys := post.sys, injective := post.inj,
    quiet := room.timers, userText := room.userText,
    arrayRead := stored.read, capacity := chat.2.1, tokensValid := chat.2.2 }
  exact ⟨abi, post.df, log, room.output, ⟨ids, seq, cap, stored⟩,
    stack ▸ room.printfRoom, stack ▸ room.printfApart,
    H, phase, epoch, user, ⟨state, room.stdio, room.input, room.userFit, room.task⟩, room.live,
    room.heapFacts, room.dataRoom, room.sortedNonNull⟩

structure ReleaseAt (p : ChatCall) (g : InputLayout) (v : Regs) (m : KernelData) : Prop where
  stack : ReleaseRoom p.outer v m
  array : g.array = p.loop.tokens
  count : g.num = Alloc.sp p.loop.caller + 92
  other : p.loop.tokens ≠ word v 12
  heap : ∀ w, ReleaseArgs p.outer v w m → ∃ hc : HeapCall, hc.call = ⟨w, m⟩ ∧ hc.E = p.loop.env ∧
    (freeSpec replyRule).pre hc w m ∧ (p.loop.tokens, 4608) ∈ hc.H.allocs ∧ FileHeap.Covered hc.keep g.num 4 ∧
    ∀ o H, HeapPost hc o H freeScratch none → H.allocs = hc.H.allocs.filter (·.1 != word hc.call.args 7) →
      BytesKept hc.call.mem o.store H.allocs → ∃ phase epoch user, CallerFrame p o.store H phase epoch user

def activationLayout (v : Regs) (k : KernelData) (src : Nat → Nat) : InputLayout :=
  ⟨k, word v 4, word v 12, word v 5, word v 14, word v 13, src, savedControls v⟩

structure BodyAt (p : ChatCall) (v : Regs) (k : KernelData) (bs : List UInt8) (src : Nat → Nat) : Prop where
  direction : v[22].get 1 = 0
  input : InputRoom (activationLayout v k src)
  merge : MergeArea (activationLayout v k src)
  text : TextApart (activationLayout v k src) k (word v 3) (91 :: bs)
  length : (91 :: bs).length + 2 ≤ 1152
  eos : ∀ m, let g := activationLayout v k src; KeptBytes k m g.mergeWrites → Readable m (g.sp + 12) 1 ∧ memLoad m (g.sp + 12) 8 = 0
  release : ∀ w m ids, MergeState (activationLayout v k src) ids w m → ReleaseAt p (activationLayout v k src) w m

/-- Timer-aware fault readiness for the three null-store fault sites in `encode`. -/
structure FaultRoom (p : ChatCall) (m : KernelData) : Prop where
  hole : (Memory.space m).mappingAt? 0 = none
  low : VectorNull.LowPages (Memory.space m)
  process : FaultProcess m p.loop.tid
  output : Loop.pipeSpent p.launch m ≤ Loop.pipeSpent p.launch p.outer.mem

structure SeedAt (p : ChatCall) (v : Regs) (m : KernelData) : Prop where
  bosNull : word v 5 = 0 → Writable Img.image.code m (word v 14) 4 ∧ FaultRoom p m ∧
    Loop.pipeSpent p.launch (memStore m (word v 14) (1#32)) ≤ Loop.pipeSpent p.launch p.outer.mem
  start : word v 5 ≠ 0 → ∃ bs src, StartRoom v m bs src ∧ p.bytes = 91 :: bs ∧
    ∀ w k, CalleeSavedKept v w → word w 4 = word v 4 → w[22] = v[22] →
      KeptBytes m k (seedWrites (word v 4) (word v 5) (word v 14)) →
      (word w 12 = 0 → FaultRoom p k) ∧ (word w 12 ≠ 0 → BodyAt p w k bs src)

structure MallocAt (a : Allocation) (c : Call) (after : Call → Prop) : Prop where
  room : AllocRoom a c
  heap : ∀ w, AllocArgs a c w → ∃ hc : HeapCall, hc.call = a.child c w ∧ Build.allocSpec.pre hc w (a.child c w).mem ∧
    ∀ o rs, Build.allocSpec.post hc o rs → after ⟨o.values, o.store⟩

structure ScratchReturned (p : ChatCall) (c : Call) : Prop where
  bos : (word c.args 15).setWidth 8 = 1
  seed : ∀ w, w[12] = ⟨64, word c.args 0⟩ → RegistersKeptBut [12, 19] c.args w → SeedAt p w c.mem

abbrev ScratchAt (p : ChatCall) (c : Call) := MallocAt .scratch c (ScratchReturned p)

structure IndexReturned (p : ChatCall) (c : Call) (t : Tables) : Prop where
  room : IndexReturnRoom c t
  failure : word c.args 0 = 0 → Readable (installed c) t.vocab 8 ∧ FaultRoom p (installed c)
  sort : ∀ x, IndexRegs x t (word c.args 0) 0 → RegistersKeptBut [0, 2, 6, 7, 19, 20, 21] c.args x →
    word c.args 0 ≠ 0 → ∃ E H, SortGeometry x (installed c) t (word c.args 0) E H ∧
      ∀ y k src, Sorted k (word c.args 0) src →
        (∀ i < 32000, memLoad k (SortTree.cell (word c.args 0) i) 64 = t.ptr (installed c) (src i)) →
        CalleeSavedKept x y → word y 4 = word x 4 → y[22].get 1 = 0 →
        KeptBytes (installed c) k (indexWritesAll (word x 4) (word c.args 0)) → ScratchAt p ⟨y, k⟩

abbrev IndexAt (p : ChatCall) (c : Call) := MallocAt .index c (fun out => ∃ t, IndexReturned p out t)

structure Ready (p : ChatCall) : Prop where
  entry : ChatEntry p
  task : p.outer.mem.current = some p.loop.tid
  history : ∀ entry rs, HeapTrace entry replyRule rs → p.history.holds rs
  stack : StackWords.Room 10 p.outer
  eos : Writable Img.image.code p.outer.mem (p.outer.rsp - 76) 4
  text : word p.outer.args 6 ≠ 0
  select : ∀ v, v[4] = ⟨64, p.outer.rsp - 88⟩ → RegistersKeptBut [4, 19] p.outer.args v →
    let m := setupMem p.outer
    Readable m (word v 7 + 16) 8 ∧ ∀ w, Inputs v w →
      (memLoad m (word v 7 + 16) 64 = 0 → IndexAt p ⟨w, m⟩) ∧
      (memLoad m (word v 7 + 16) 64 ≠ 0 → ScratchAt p ⟨w, m⟩)

/-- A certified null-store fault in `encode` retains its exact PC, represented
    register map certificate (`Img.instrs.knows`), reply log, and unchanged pipe
    sink charge (including after any timer expiries at the fault site). -/
def Failed (_ : Knows) (p : ChatCall) (tid : Tid) (u : Thread KernelData) (rs : Replies) : Prop :=
  tid = p.loop.tid ∧ Nonempty (StoreFaultThread Img.instrs.knows Img.image tid u) ∧
  (FaultAt 0x404a04 2 u ∨ FaultAt 0x404817 5 u ∨ FaultAt 0x4048fe 2 u) ∧
  p.history.holds rs ∧
  Loop.pipeSpent p.launch u.cursor.store ≤ Loop.pipeSpent p.launch p.outer.mem

noncomputable def spec : CallsSpec true where
  faultMap := some Img.instrs.knows
  Ctx := ChatCall
  pre p v m := p.outer.Holds v m ∧ Ready p
  post := Returned
  fault := Failed

noncomputable def pipeReleaseCost := 9 + callsBudget Img.image "free" releaseSpec 0
def pipeBodyCost := 1109 * 1152 + (6 + 44500000 * 1152)
noncomputable def pipeSeedCost := 700 + pipeBodyCost + pipeReleaseCost + 11
noncomputable def pipeMallocCost (n : Nat) := 10 + (callsBudget Img.image "malloc" Build.allocSpec 0 + (n + 1))
noncomputable def pipeScratchCost := pipeMallocCost (6 + pipeSeedCost)
def pipeInstallCost := 224000 + (5 + (3 + sortCost + 1)) + 1
noncomputable def pipeIndexCost := pipeMallocCost (16 + (pipeInstallCost + pipeScratchCost + 1))
noncomputable def pipeCost := 40 + (pipeIndexCost + pipeScratchCost)

noncomputable abbrev Walk {K : Knows} (L : Lifting Img.image K) {α : Type} (p : ChatCall) (s : Frames)
    (obs : KernelState → Decision → List α) (base : List α) (cost : Nat) (prior : Replies)
    (label : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData) :=
  CallsSegment L p.loop.tid obs (CallsEnd (K := K) Img.image spec p s p.loop.tid obs base) cost
    (base ++ callsObserved obs prior) (block label body v m s)

section
variable {K : Knows} {L : Lifting Img.image K} {α : Type} {p : ChatCall} {s : Frames}
    {obs : KernelState → Decision → List α} {base : List α}

private theorem prefixWalkV5 {i b j d v m w k n q rs}
    (loc : (ir Img.place_encode).blocks i = some (b Img.place_encode))
    (pure : StepsLe Img.image n (block i b v m s) (block j d w k s)) (next : Walk L p s obs base q rs j d w k) :
    Walk L p s obs base (n + q) rs i b v m := by
  obtain ⟨l, lt, path⟩ := pure
  exact (CallsInvariant.steps (fun map => map "encode" _ i _ encodeFn loc) path next).mono (Nat.add_le_add_right lt q)

private theorem keptTaskV5 {m k W tid} (fr : KeptBytes m k W) (cur : CallsTaskEntry m tid) : CallsTaskEntry k tid := by
  obtain ⟨_, eq⟩ := fr.eq
  rw [eq]; exact cur.of_tasks rfl rfl

private theorem timedSegmentV5 {K R : Knows} {L : Lifting Img.image K} {α : Type} {tid b body v m s pc reg n u mem}
    (obs : KernelState → Decision → List α) (base : List α)
    (located : (ir Img.place_encode).blocks b = some (body Img.place_encode))
    (path : StepsN Img.image n (block b body v m s) u) (endMem : u.cursor.store = mem) (stack : u.stack = s)
    (hole : (Memory.space mem).mappingAt? 0 = none) (task : CallsTaskEntry mem tid)
    (site : ∀ k : KernelData, (Memory.space k).mappingAt? 0 = none → FaultAt pc reg (u.withStore k))
    (cert : CertifyAfterTimers R tid pc reg mem) :
    CallsSegment L tid obs (fun a t => a = base ∧ TimedFaultEnd R tid pc reg s mem t) n base (block b body v m s) := by
  apply CallsInvariant.steps (b := 0) (fun loc => loc "encode" _ b _ encodeFn located) path
  apply Musl.Stdio.CallReturn.afterExpiries
  intro k elapsed
  rw [endMem] at elapsed
  have space : Memory.space k = Memory.space mem := congrArg (·.getD {}) elapsed.memory.1
  have last := site k (space ▸ hole)
  exact ⟨rfl, elapsed, last, rfl, stack, cert _ elapsed last (task.of_tasks elapsed.memory.2.2.1 elapsed.memory.2.2.2)⟩

private theorem sortedFaultGameV5 {K R : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 2 = 0) (src : Readable m (word v 6 + (word v 0 <<< 3)) 8)
    (hole : (Memory.space m).mappingAt? 0 = none) (task : CallsTaskEntry m tid)
    (cert : CertifyAfterTimers R tid 0x404a04 2 m) :
    CallsSegment L tid obs (fun a u => a = base ∧ TimedFaultEnd R tid 0x404a04 2 s m u) 1 base (block 48 b48 v m s) := by
  obtain ⟨u, path, mem, stack, site⟩ := sortedFaultWithStore v m s zero src
  exact timedSegmentV5 obs base rfl path mem stack hole task site cert

private theorem bosFaultGameV5 {K R : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 5 = 0) (count : Writable Img.image.code m (word v 14) 4)
    (hole : (Memory.space m).mappingAt? 0 = none) (task : CallsTaskEntry m tid)
    (cert : CertifyAfterTimers R tid 0x404817 5 (memStore m (word v 14) (1 : BitVec 32))) :
    CallsSegment L tid obs (fun a u => a = base ∧ TimedFaultEnd R tid 0x404817 5 s
      (memStore m (word v 14) (1 : BitVec 32)) u) 1 base (block 22 b22 v m s) := by
  obtain ⟨u, path, mem, stack, site⟩ := bosFaultWithStore v m s zero count
  have kept := KeptBytes.store m (word v 14) (1 : BitVec 32)
  obtain ⟨_, eq⟩ := kept.eq
  exact timedSegmentV5 obs base rfl path mem stack (kept.space ▸ hole) (eq ▸ task.of_tasks rfl rfl) site cert

private theorem scratchFaultGameV5 {K R : Knows} {L : Lifting Img.image K} {tid : Tid} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (v : Regs) (m : KernelData) (s : Frames)
    (zero : word v 2 = 0) (hole : (Memory.space m).mappingAt? 0 = none) (task : CallsTaskEntry m tid)
    (cert : CertifyAfterTimers R tid 0x4048fe 2 m) :
    CallsSegment L tid obs (fun a u => a = base ∧ TimedFaultEnd R tid 0x4048fe 2 s m u) 0 base (block 35 b35 v m s) :=
  timedSegmentV5 obs base rfl (.zero _) rfl rfl hole task (fun k h => scratchFault v k s zero h) cert

theorem walkRelease {v m g ids rs} (pReady : Ready p) (area : ReleaseAt p g v m) (here : MergeState g ids v m)
    (cur : CallsTaskEntry m p.loop.tid) (log : p.history.holds rs) :
    Walk L p s obs base pipeReleaseCost rs 21 b21 v m := by
  apply releaseGame obs _ _ p.outer v m s area.stack cur
  intro w args
  obtain ⟨hc, call, env, pre, own, count, covered⟩ := area.heap w args
  refine ⟨hc, call, pre, ?_⟩
  intro o tail u ret post _
  obtain ⟨trace, H, hp, allocs, keep⟩ := post
  obtain ⟨phase, epoch, user, frame⟩ := covered o H hp allocs keep
  have st := here.stored
  rw [area.array, area.count] at st
  have out := returnAfterFree pReady.entry args call env hp allocs keep own area.other (area.count ▸ count)
    st here.valid here.cap frame (p.history.append log (pReady.history _ _ trace))
  exact CallsEnd.of_returnThread ret out (by simp only [callsObserved, List.flatMap_append, List.append_assoc])

theorem walkBody {v k i bs src rs} (ready : Ready p) (r : BodyAt p v k bs src) (cur : CallsTaskEntry k p.loop.tid)
    (log : p.history.holds rs) (str : CString k (word v 3) (91 :: bs)) (al : word v 0 = 91)
    (array : Stored k (word v 5) (word v 14) [1, i]) (seq : Sequence [1, i]) :
    Walk L p s obs base (pipeBodyCost + pipeReleaseCost) rs 33 b33 v k := by
  let g := activationLayout v k src
  have start : InputState g v k (91 :: bs) [1, i] := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, r.direction⟩, .refl _ _, str, r.text,
    by rw [al]; rfl, array, seq, by have bound := r.length; change 2 + (91 :: bs).length ≤ 1152; omega⟩
  obtain ⟨w, m, ids, path, fin, _⟩ := body s r.input r.merge start r.eos
  exact prefixWalkV5 rfl path (walkRelease ready (r.release w m ids fin) fin (keptTaskV5 fin.frame cur) log)

theorem walkSeed {v m rs} (ready : Ready p) (r : SeedAt p v m) (cur : CallsTaskEntry m p.loop.tid)
    (log : p.history.holds rs) : Walk L p s obs base pipeSeedCost rs 22 b22 v m := by
  by_cases zero : word v 5 = 0
  · obtain ⟨wr, room, fee⟩ := r.bosNull zero
    apply (Calls.mapEnd (bosFaultGameV5 (R := Img.instrs.knows) (L := L) obs (base ++ callsObserved obs rs)
      v m s zero wr room.hole cur (bosCertificateWithTimers (word v 14) room.process room.low)) ?_).mono
      (by unfold pipeSeedCost; omega)
    rintro a u ⟨eq, elapsed, site, _, _, cert⟩
    have spent : Loop.pipeSpent p.launch u.cursor.store ≤ Loop.pipeSpent p.launch p.outer.mem := by
      rw [Guide.spentAfterTimers p.launch elapsed]; exact fee
    exact CallsEnd.of_representedStoreFault rfl (Classical.choice cert) (rs := rs)
      ⟨rfl, cert, .inr (.inl site), log, spent⟩ eq
  · obtain ⟨bs, src, room, _, after⟩ := r.start zero
    obtain ⟨w, k, i, run, array, seq, _, str, al, saved, sp, df, keeps⟩ := seedRun s room
    obtain ⟨null, live⟩ := after w k saved sp df keeps
    have current := keptTaskV5 keeps cur
    by_cases miss : word w 12 = 0
    · have fault := null miss
      obtain ⟨y, path, dx⟩ := firstScratchStore w k s
      have seg : Walk L p s obs base 0 rs 35 b35 y k := by
        apply Calls.mapEnd (scratchFaultGameV5 (R := Img.instrs.knows) (L := L) obs
          (base ++ callsObserved obs rs) y k s (dx.trans miss) fault.hole current
          (scratchCertificateWithTimers fault.process fault.low))
        rintro a u ⟨eq, elapsed, site, _, _, cert⟩
        have spent : Loop.pipeSpent p.launch u.cursor.store ≤ Loop.pipeSpent p.launch p.outer.mem := by
          rw [Guide.spentAfterTimers p.launch elapsed]; exact fault.output
        exact CallsEnd.of_representedStoreFault rfl (Classical.choice cert) (rs := rs)
          ⟨rfl, cert, .inr (.inr site), log, spent⟩ eq
      exact (prefixWalkV5 rfl run (prefixWalkV5 rfl path seg)).mono (by unfold pipeSeedCost; omega)
    · rw [← saved.2.1, ← saved.2.2.2.2.1] at array
      exact (prefixWalkV5 rfl run (walkBody ready (live miss) current log str al array seq)).mono
        (by unfold pipeSeedCost; omega)

theorem walkMallocAt (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {a c after rs n} (ready : Ready p) (r : MallocAt a c after) (cur : CallsTaskEntry c.mem p.loop.tid)
    (log : p.history.holds rs)
    (next : ∀ (o : CFG.Output Value KernelData Reg.count) (tail : Replies),
      after ⟨o.values, o.store⟩ → CallsTaskEntry o.store p.loop.tid → p.history.holds (rs ++ tail) →
      Walk L p s obs base n (rs ++ tail) (a.label + 1) a.after o.values o.store) :
    Walk L p s obs base (pipeMallocCost n) rs a.label a.body c.args c.mem := by
  apply mallocGame mallocA obs _ _ a c s n r.room cur
  intro w arg
  obtain ⟨hc, call, pre, continue_⟩ := r.heap w arg
  refine ⟨hc, call, pre, ?_⟩
  intro o tail post current
  have h := next o tail (continue_ o tail post) current (p.history.append log (ready.history _ _ post.1))
  simpa only [Walk, callsObserved, List.flatMap_append, List.append_assoc] using h

theorem walkScratch (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {c rs} (ready : Ready p) (r : ScratchAt p c) (cur : CallsTaskEntry c.mem p.loop.tid)
    (log : p.history.holds rs) :
    Walk L p s obs base pipeScratchCost rs 2 b2 c.args c.mem := by
  apply walkMallocAt mallocA ready r cur log
  intro o tail after current logged
  let returned : Call := ⟨o.values, o.store⟩
  obtain ⟨w, step, ptr, held⟩ := scratchResult returned s after.bos
  have path := StepsLe.blockAt (F := ir Img.place_encode) encodeFn step (by decide : max 1 (counts 3).length ≤ 6)
  exact prefixWalkV5 rfl path (walkSeed ready (after.seed w ptr held) current logged)

private theorem installIndexV5 {v m t dst E H} (s : Frames) (r : SortGeometry v m t dst E H) (reg : IndexRegs v t dst 0) :
    ∃ y k src, StepsLe Img.image (224000 + (5 + (3 + sortCost + 1)) + 1) (block 48 b48 v m s) (block 2 b2 y k s) ∧
      Sorted k dst src ∧ (∀ i < 32000, memLoad k (SortTree.cell dst i) 64 = t.ptr m (src i)) ∧
      CalleeSavedKept v y ∧ word y 4 = word v 4 ∧ y[22].get 1 = 0 ∧
      KeptBytes m k (indexWritesAll (word v 4) dst) := by
  have room := indexRoom r.heap r.code r.records r.owned r.inj
  obtain ⟨x, k, init, filled, regs, kept⟩ := fillLoop room s 32000 (i := 0) (by decide) (Filled.empty m t dst) reg
  have sp : word x 4 = word v 4 := congrArg (Value.get 64) (kept.get 4 (by decide) (by decide))
  have wr : Writable Img.image.code k (word x 4 - 8) 8 := sp ▸ filled.frame.writable r.push
  obtain ⟨w, site, args⟩ := sortCall x k s wr
  let c := indexCall x w k
  have base : (Qsort.header c.toCall).base = dst := args.base.trans regs.di
  obtain ⟨stack, array, strings⟩ := r.stack x k filled kept w args
  have push : KeptBytes k c.mem [(c.rsp, 8)] := by
    change KeptBytes k (sortPush x k) [(word w 4, 8)]
    rw [args.sp]; exact .store ..
  obtain ⟨voc, ids⟩ := sortInput filled r.heap r.code r.inj r.records r.owned push base stack array strings
  have guard : c.ret = 0x404a2a := by
    change memLoad (sortPush x k) (word w 4) 64 = _
    rw [args.sp]; exact memLoad_memStore_kernel Img.image.code k _ (by decide) (by decide) _ wr
  have direction : c.args[22].get 1 = 0 := by
    change w[22].get 1 = 0; rw [args.df, kept.get 22 (by decide) (by decide)]; exact r.df
  have pre : Qsort.publicSpec.pre c w c.mem :=
    ⟨⟨rfl, rfl⟩, args.count.trans regs.count, args.width, args.comparator, stack, voc,
      guard ▸ (by decide : (0x404a2a#64).toNat < Memory.userLimit), direction⟩
  obtain ⟨entry, o, enter, path, abi, df, src, result⟩ := Qsort.publicWithin c w c.mem pre
  have permutation : Sorted o.store (Qsort.header c.toCall).base src := afterSort result rfl ids
  have ptrs : ∀ i < 32000, memLoad o.store (SortTree.cell dst i) 64 = t.ptr m (src i) := by
    intro i hi
    have hi' := result.inside i hi
    have bot : (Qsort.bottom c.toCall).toNat = c.rsp.toNat - 2288 := stack.bot
    have low : 2288 ≤ c.rsp.toNat := stack.low
    have bound := stack.read.1
    have sub : Within (c.rsp, 8) (Qsort.bottom c.toCall, 2296) := by
      change (Qsort.bottom c.toCall).toNat ≤ c.rsp.toNat ∧ c.rsp.toNat + 8 ≤ (Qsort.bottom c.toCall).toNat + 2296; omega
    have loc := (room.loc hi').1
    have inside : Within (SortTree.cell dst (src i), 8) (dst, 512000) := by
      change dst.toNat ≤ (SortTree.cell dst (src i)).toNat ∧ (SortTree.cell dst (src i)).toNat + 8 ≤ dst.toNat + 512000; omega
    have inC : memLoad c.mem (SortTree.cell dst (src i)) 64 = memLoad k (SortTree.cell dst (src i)) 64 := by
      apply push.load_disj (r.inj.of_space filled.frame.space) (Nat.le_trans inside.2 room.index.1)
      intro z hz; obtain rfl := List.mem_singleton.mp hz
      exact ⟨Nat.le_trans sub.2 bound, NumDisjoint.within inside sub array⟩
    have cp : memLoad o.store (SortTree.cell dst i) 64 = memLoad c.mem (SortTree.cell dst (src i)) 64 := by
      have hcp := result.copies.pointer hi
      rwa [base] at hcp
    exact cp.trans (inC.trans (filled.pointer (src i) hi'))
  change Thread.enterFn Img.image "qsort" w c.mem [] = some entry at enter
  let st : Frames := .call "encode" 50 (some ⟨64, 0x404a2a⟩) :: s
  have entered : Thread.enterFn Img.image "qsort" w c.mem st = some (entry.withStack st) := by
    rw [Thread.enterFn_stack (stack := []) st, enter]; rfl
  change _ = Thread.Outcome.ofOption (Thread.enterFn Img.image "qsort" w c.mem st) at site
  rw [entered] at site
  have callStep := StepsLe.blockAt (F := ir Img.place_encode) encodeFn site (by decide : max 1 (counts 49).length ≤ 5)
  have pc := abi.1.trans (congrArg (fun p : BitVec 64 => some (⟨64, p⟩ : Value)) guard)
  have ret : Thread.ret Img.image st o = .next (block 50 b50 o.values o.store s) := by
    unfold st; rw [Thread.ret_call, pc, ite_eq_left (by simp [Frame.accepts]), Thread.enter_of_func encodeFn]; rfl
  obtain ⟨n, u, lt, run, last⟩ := path.under (Thread.enterFn_stack_eq enter) st
  have sortPath : StepsLe Img.image (3 + sortCost + 1) (entry.withStack st) (block 50 b50 o.values o.store s) :=
    ⟨n + 1, Nat.add_le_add_right lt 1, run.trans (.succ (last.trans ret) (.zero _))⟩
  have jump : ∃ y, (block 50 b50 o.values o.store s).blockStep Img.image = .next (block 2 b2 y o.store s) ∧
      RegistersKeptBut [] o.values y := by
    rw [Thread.blockStep_enter encodeFn, b50_eval, Thread.transfer_jump_local, Thread.enter_of_func encodeFn]
    exact ⟨_, rfl, by program_kept_but⟩
  obtain ⟨y, back, same⟩ := jump
  have initial : CalleeSavedKept v x := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (kept.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32)) (kept.get 39 (by decide) (by decide))
  have passed : CalleeSavedKept x w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (args.kept.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32)) (args.kept.get 39 (by decide) (by decide))
  have backSaved : CalleeSavedKept o.values y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, savedControls_of_eq ?_ ?_⟩
    all_goals first | exact congrArg (Value.get 64) (same.get _ (by decide) (by decide))
                    | exact congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32)) (same.get 39 (by decide) (by decide))
  have restored : word o.values 4 = word v 4 := by
    rw [abi.2.1, show c.rsp = word x 4 - 8 from args.sp, BitVec.sub_add_cancel, sp]
  have frame := (filled.frame.trans push).trans result.frame
  have shape : ([(dst, 512000)] ++ [(c.rsp, 8)]) ++ Qsort.sortWrites c.toCall = indexWritesAll (word v 4) dst := by
    unfold Qsort.sortWrites Qsort.bottom
    rw [base, show c.rsp = word x 4 - 8 from args.sp, sp]; rfl
  exact ⟨y, o.store, src,
    (init.trans (callStep.trans sortPath)).trans (StepsLe.blockAt (F := ir Img.place_encode) encodeFn back (by decide : max 1 (counts 50).length ≤ 1)),
    base ▸ permutation, ptrs, ((initial.trans passed).trans abi.2.2).trans backSaved,
    (congrArg (Value.get 64) (same.get 4 (by decide) (by decide))).trans restored,
    by rw [same.get 22 (by decide) (by decide), df]; exact direction, shape ▸ frame⟩

theorem walkIndex (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule))
    {c rs} (ready : Ready p) (r : IndexAt p c) (cur : CallsTaskEntry c.mem p.loop.tid)
    (log : p.history.holds rs) :
    Walk L p s obs base pipeIndexCost rs 45 b45 c.args c.mem := by
  apply walkMallocAt mallocA ready r cur log
  intro o tail after current logged
  let returned : Call := ⟨o.values, o.store⟩
  obtain ⟨t, area⟩ := after
  obtain ⟨x, entry, reg, dx, kept⟩ := indexReturn s area.room
  have fr : KeptBytes o.store (installed returned) [(word o.values 13 + 16, 8)] := KeptBytes.store ..
  have task := keptTaskV5 fr current
  apply prefixWalkV5 rfl entry
  by_cases null : word o.values 0 = 0
  · obtain ⟨rd, fault⟩ := area.failure null
    have zero : word x 2 = 0 := by
      change Value.get 64 x[2] = _; rw [dx]; exact null
    have src : Readable (installed returned) (word x 6 + (word x 0 <<< 3)) 8 := by
      rw [reg.si, reg.ax]; simpa using rd
    apply (Calls.mapEnd (sortedFaultGameV5 (R := Img.instrs.knows) (L := L) obs
      (base ++ callsObserved obs (rs ++ tail)) x _ s zero src fault.hole task
      (sortedCertificateWithTimers fault.process fault.low)) ?_).mono (by omega)
    rintro a u ⟨eq, elapsed, site, _, _, cert⟩
    have spent : Loop.pipeSpent p.launch u.cursor.store ≤ Loop.pipeSpent p.launch p.outer.mem := by
      rw [Guide.spentAfterTimers p.launch elapsed]; exact fault.output
    exact CallsEnd.of_representedStoreFault rfl (Classical.choice cert) (rs := rs ++ tail)
      ⟨rfl, cert, .inl site, logged, spent⟩ eq
  · obtain ⟨E, H, geom, next⟩ := area.sort x reg kept null
    obtain ⟨y, k, src, run, sorted, ptrs, saved, sp, df, writes⟩ := installIndexV5 s geom reg
    have tail_ := walkScratch (L := L) (s := s) (obs := obs) (base := base) mallocA ready
      (next y k src sorted ptrs saved sp df writes) (keptTaskV5 writes task) logged
    exact (prefixWalkV5 rfl run tail_).mono (by unfold pipeInstallCost; omega)

end

/-- pipe- and timer-aware budget for `encode`: from the original `encode`
    CALL through optional sorted-index allocation/sort, scratch allocation,
    all input/merge passes, and scratch `free` — or to any of the three
    certified null-store faults with armed-timer expiry handling. -/
theorem budget (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule)) :
    ∀ limit, CallsBudgetAt Img.image "encode" spec limit pipeCost := by
  intro limit p v m _ pre s
  obtain ⟨⟨rfl, rfl⟩, ready⟩ := pre
  let c := p.outer
  refine ⟨block 0 b0 c.args c.mem s, by rw [Thread.enterFn_of_func encodeFn]; rfl, ?_⟩
  intro K L tid current alone α obs base
  obtain rfl := Option.some.inj (current.symm.trans ready.task)
  have cur : CallsTaskEntry c.mem p.loop.tid := ⟨current, alone⟩
  obtain ⟨v, begin_, sp, held⟩ := prologue c s ready.stack ready.eos ready.text
  have path := StepsLe.blockAt (F := ir Img.place_encode) encodeFn begin_ (by decide : max 1 (counts 0).length ≤ 20)
  obtain ⟨rd, select⟩ := ready.select v sp held
  obtain ⟨w, branch, inputs⟩ := selectIndex v (setupMem c) s rd
  have choose := StepsLe.blockAt (F := ir Img.place_encode) encodeFn branch (by decide : max 1 (counts 1).length ≤ 20)
  have task := keptTaskV5 (setupFrame c) cur
  have run : Walk L p s obs base pipeCost [] 0 b0 c.args c.mem := by
    by_cases z : memLoad (setupMem c) (word v 7 + 16) 64 = 0
    · rw [ite_eq_left z] at choose
      have rest := walkIndex (L := L) (s := s) (obs := obs) (base := base) mallocA ready
        ((select w inputs).1 z) task p.history.empty
      exact (prefixWalkV5 rfl (path.trans choose) rest).mono (by unfold pipeCost; omega)
    · rw [ite_eq_right z] at choose
      have rest := walkScratch (L := L) (s := s) (obs := obs) (base := base) mallocA ready
        ((select w inputs).2 z) task p.history.empty
      exact (prefixWalkV5 rfl (path.trans choose) rest).mono (by unfold pipeCost; omega)
  simpa only [Walk, callsObserved, List.flatMap_nil, List.append_nil] using run

theorem contract (mallocA : SatisfiesCalls Img.image "__libc_malloc_impl" (mallocSpec replyRule)) :
    SatisfiesCalls Img.image "encode" spec :=
  fun limit => ⟨pipeCost, budget mallocA limit⟩

theorem chatAdmission {p : ChatCall} (h : Ready p) :
    spec.size p ≤ 0 ∧ spec.pre p p.outer.args p.outer.mem ∧
    p.outer.ret = Llama2c.ChatLoop.Prompt.Encode.retPC (Llama2c.ChatLoop.Prompt.Encode.repeated p.site) :=
  ⟨Nat.le_refl _, ⟨⟨rfl, rfl⟩, h⟩, h.entry.passed.returnWord⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
