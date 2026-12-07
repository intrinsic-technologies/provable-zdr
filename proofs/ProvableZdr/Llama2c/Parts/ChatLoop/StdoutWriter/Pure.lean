import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FwritexRegion

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutWriter

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio
open Parts.Chat Parts.Chat.NativePrompt
open Img Certificates.ChatCode.ReachExt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior
open Llama2c.BuildTokenizer.Machine Llama2c.Main.Exit Llama2c.Main.Exit.Trace

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-- Functions covered by the existing fwritex region certificate. -/
def functions : List Sym :=
  ["__fwritex", "__towrite", "memcpy", "sn_write", "__stdio_write", "__stdout_write", "__syscall_ret", "__errno_location"]

theorem registered {f} (h : f ∈ functions) :
    Certificates.ChatCode.RegisteredExt.chatAllocMember f ∧ f ≠ "main" := by
  have table : functions.all (fun g =>
      decide (g ∈ Certificates.ChatCode.Closure.chatNames ∨ g ∈ Mallocng.ScratchDepth.Interior.allocatorNames) &&
        (g != "main")) = true := by decide +kernel
  obtain ⟨reg, away⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp table f h)
  exact ⟨of_decide_eq_true (p := f ∈ Certificates.ChatCode.Closure.chatNames ∨ f ∈ Mallocng.ScratchDepth.Interior.allocatorNames) reg,
    bne_iff_ne.mp away⟩

theorem reachable {f} (h : f ∈ functions) (b : Nat) : chatReach f b := by
  have ne : f ≠ "printf_core" := by
    have table : functions.all (fun g => g != "printf_core") = true := by decide +kernel
    exact bne_iff_ne.mp (List.all_eq_true.mp table f h)
  rw [Certificates.ChatCode.RegisterExt.chatReach_of_ne_printfCore ne]
  trivial

private def addresses (e : Entry KernelData) : Bool :=
  (0 :: Linux.Decode.tableVals e.fn.code.offsets).all fun off =>
    MallocReach.ordinaryPC (e.place.base + BitVec.ofNat 64 off)

private theorem checkedPC :
    entries.all (fun e => !decide (e.fn.name ∈ functions) || addresses e) = true := by
  decide +kernel

theorem ordinaryPC {t base s} (h : t.fn ∈ functions) (position : ThreadAt instrs base t s) :
    MallocReach.ordinaryPC s.RIP = true := by
  obtain ⟨e, found, pc⟩ := position.rip
  obtain ⟨present, name⟩ := Image.ofList_entry_eq_some found
  have cell := List.all_eq_true.mp checkedPC e present
  rw [name] at cell
  simp only [decide_eq_true h, Bool.not_true, Bool.false_or] at cell
  rw [pc]
  exact List.all_eq_true.mp cell _ (List.mem_cons.mpr (Linux.Decode.get_mem_vals _ _))

private theorem filesOfNative {m k} (h : NativeStore m k) {start} (files : Files start m) :
    Files start k := by
  induction h with
  | same => exact files
  | write _ _ wr => exact files.store wr
  | trans _ _ ih ij => exact ij (ih files)

private theorem keepsOfGuarded {n} (body : Body KernelData n) (guard : Guarded body) :
    BodyKeeps body := by
  induction body with
  | terminate => trivial
  | letOp op args next ih =>
    exact ⟨fun a m v k ev _ files => filesOfNative (guard.1 a m v k ev) files, ih guard.2⟩

abbrev WriterCursor := NativeRegion.Cursor FwritexRegion.region

private theorem memberOfCount {f : Sym} (h : 0 < FwritexRegion.region.count f) : f ∈ functions := by
  change 0 < FwritexRegion.count f at h
  unfold FwritexRegion.count at h
  split at h <;> first | decide | contradiction

/-- Internal stack frames above the unchanged outer caller stack. -/
def Frames (frames : List (Frame KernelData)) : Prop :=
  ∀ fr ∈ frames, ∃ f k pc, fr = .call f k pc ∧ f ∈ functions

private theorem framesOfCallers {st} (h : FwritexRegion.region.callers st) : Frames st := by
  induction st with
  | nil => simp [Frames]
  | cons fr st ih =>
    cases fr with
    | signal | restorer => contradiction
    | call f b g =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | tail
      · exact ⟨f, b, g, rfl, memberOfCount h.1⟩
      · exact ih h.2 x tail

theorem Frames.chatStack {inside outer} (frames : Frames inside) (h : ChatStack outer) :
    ChatStack (inside ++ outer) := by
  obtain ⟨suffix, rfl, suffixOK⟩ := h
  refine ⟨inside ++ suffix, (List.append_assoc ..).symm, ?_⟩
  intro fr mem
  rcases List.mem_append.mp mem with inner | caller
  · obtain ⟨f, k, pc, rfl, member⟩ := frames fr inner
    exact ⟨f, k, pc, rfl, (registered member).1, reachable member k⟩
  · exact suffixOK fr caller

private abbrev above (t : Thread KernelData) (outer : List (Frame KernelData)) :=
  t.withStack (t.stack ++ outer)

private theorem firstSource {l t outer} (start : WriterCursor t)
    (frames : ChatStack outer) (apart : Basic.Space.FilesApart t.cursor.store) :
    PurePath l (above t outer) 1 := by
  intro i u v hi path go
  obtain rfl : i = 0 := by omega
  cases path
  have files : Files t.cursor.store t.cursor.store := ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  have final := BodyKeeps.next (t := above t outer) (keepsOfGuarded _ start.stores) files go
  exact ⟨(registered (memberOfCount start.member)).1, reachable (memberOfCount start.member) t.label, (framesOfCallers start.stack).chatStack frames,
    (registered (memberOfCount start.member)).2, fun {_ _} pos => ordinaryPC (t := above t outer) (memberOfCount start.member) pos, final.2⟩

private theorem prepend {l t u n} (one : PurePath l t 1) (next : t.step image = .next u)
    (rest : PurePath l u n) : PurePath l t (n + 1) := by
  intro i before after hi steps go
  cases steps with
  | zero => exact one (by decide : 0 < 1) (.zero _) go
  | succ first tail =>
    cases Thread.Outcome.next.inj (first.symm.trans next)
    exact rest (by omega) tail go

private theorem pathWithTail {l t u n outer m} (walk : StepsN image n t u)
    (start : WriterCursor t) (frames : ChatStack outer) (apart : Basic.Space.FilesApart t.cursor.store)
    (tail : WriterCursor u → Basic.Space.FilesApart u.cursor.store → PurePath l (above u outer) m) :
    PurePath l (above t outer) (n + m) := by
  induction walk with
  | zero => rw [Nat.zero_add]; exact tail start apart
  | @succ n a b c go _ ih =>
    obtain ⟨cursor, store⟩ := start.next go
    have files := filesOfNative store (start := a.cursor.store) ⟨apart, rfl, fun _ _ _ _ => rfl⟩
    have more : PurePath l (above b outer) (n + m) := ih cursor files.1 tail
    rw [Nat.succ_add]
    intro i u v bound path moved
    exact prepend (l := l) (firstSource start frames apart) (Thread.step_append_next go outer) more bound path moved

/-- Reflect an untimed callback path over the caller stack. The second conjunct
    also covers the final RET instruction leaving the callback. -/
theorem writerPurePath {l t u n outer} (walk : StepsN image n t u)
    (start : WriterCursor t) (caller : ChatStack outer)
    (apart : Basic.Space.FilesApart t.cursor.store) :
    PurePath l (above t outer) n ∧ PurePath l (above t outer) (n + 1) := by
  constructor
  · apply pathWithTail (m := 0) walk start caller apart
    intro _ _ i _ _ h
    omega
  · exact pathWithTail walk start caller apart (fun stop sep => firstSource stop caller sep)

/-- Join the reply log of a child segment onto the outer invocation log. -/
theorem joinReplies {l a b c left right}
    (h : NativeReplies l a b left) (k : NativeReplies l b c right) :
    NativeReplies l a c (left ++ right) := by
  induction k with
  | start => simpa using h
  | step prev d ih =>
    have moved := ih.step d
    cases d <;> simpa only [replyAfter, List.append_assoc] using moved

/-- A pure slice can only be at a running user thread. -/
theorem runningOfPure {l x} (i : Inspection .pure l x) :
    ∃ t, Running x l.tid t := by
  rcases i.phase with run | pend
  · exact run
  · obtain ⟨f, site, cont, stack, regs, call⟩ := pend
    obtain ⟨task, e, found, phase, _⟩ := call.entry
    by_cases hp : PendingPipe l x.machine e
    · exact False.elim (i.pipe e hp)
    · exact False.elim (i.other e ⟨f, site, cont, stack, regs, call⟩ hp ⟨task, found, phase⟩)

/-- Upgrade a pure chunk to a scoped output chunk while retaining the reply log. -/
theorem pureToScoped {l ds J visits p x entry acc site dest}
    (hist : NativeReplies l entry (ds ++ p) acc)
    (pureSite : ∀ {y t}, Running y l.tid t → site y)
    (seg : Chunk .pure l ds J visits dest p x) :
    ScopedChunk .output l ds J visits site (fun q y => dest q y ∧ NativeReplies l entry (ds ++ q) acc) p x := by
  obtain ⟨live, start, go⟩ := seg
  refine ⟨fun q y => live q y ∧ NativeReplies l entry (ds ++ q) acc, ⟨start, hist⟩, ?_⟩
  rintro q y ⟨here, log⟩
  obtain ⟨⟨cur, i⟩, step⟩ := go here
  obtain ⟨t, run⟩ := runningOfPure i
  refine ⟨⟨⟨cur, i.ofPure⟩, pureSite run⟩, ?_⟩
  intro d z before moved eff
  have log' : NativeReplies l entry (ds ++ (q ++ [d])) acc := by
    cases d <;> try exact (List.append_assoc ..) ▸ log.step _
    case reply answers =>
      obtain ⟨task, found, user⟩ := run.user
      rw [vm_reject (engine_reply_user answers run.current found user)] at moved
      contradiction
  exact (step before moved eff).imp (fun h => ⟨h, log'⟩) (fun h => ⟨h, log'⟩)

theorem mapEnd {l ds point src dest p x} (h : ChatSlice l ds point src p x)
    (next : ∀ {q y}, src q y → dest q y) : ChatSlice l ds point dest p x := by
  obtain ⟨live, here, go⟩ := h
  exact ⟨live, here, fun z => ⟨(go z).1, fun before moved eff =>
    ((go z).2 before moved eff).imp_right next⟩⟩

theorem mapSite {k l ds J visits site₁ site₂ dest p x}
    (h : ScopedChunk k l ds J visits site₁ dest p x)
    (imp : ∀ {y}, site₁ y → site₂ y) :
    ScopedChunk k l ds J visits site₂ dest p x := by
  obtain ⟨live, here, go⟩ := h
  exact ⟨live, here, fun z => ⟨⟨(go z).1.1, imp (go z).1.2⟩, (go z).2⟩⟩

/-- Retiming a return output preserves `Thread.ret` on any `ChatStack`. -/
theorem retOn {st o v} (stack : ChatStack st) (ret : Thread.ret image st o = .next v)
    (m : KernelData) :
    Thread.ret image st {o with store := m} = .next (v.withStore m) := by
  have top : ∃ f b g tail, st = Frame.call f b g :: tail := by
    obtain ⟨frames, rfl, ok⟩ := stack
    cases frames with
    | nil => exact ⟨_, _, _, _, rfl⟩
    | cons fr rest =>
      obtain ⟨f, b, pc, rfl, _, _⟩ := ok fr List.mem_cons_self
      exact ⟨_, _, _, _, rfl⟩
  obtain ⟨f, b, g, tail, rfl⟩ := top
  simp only [Thread.ret_call] at ret ⊢
  split at ret
  · rename_i ok
    rw [ite_eq_left ok]
    obtain ⟨F, body, found, block, rfl⟩ := Thread.enter_eq_some (Thread.Outcome.ofOption_eq_next.mp ret)
    exact Thread.Outcome.ofOption_eq_next.mpr (Thread.enter_of_blocks found block ..)
  · contradiction

private theorem withCurrent (t : Thread KernelData) : t.withStore t.cursor.store = t := by
  cases t with
  | mk _ _ _ c _ => cases c; rfl

/-- Run a pure prefix inside `functions` under a scoped output chunk. -/
theorem followStepsScoped {l ds J visits p x t u n st entry rs site dest}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs)
    (pureSite : ∀ {y tr}, Running y l.tid tr → site y)
    (walk : StepsN image n t u) (start : WriterCursor t) (stack : ChatStack st)
    (run : Running x l.tid (t.withStack (t.stack ++ st)))
    (next : ∀ {q y}, Cursor l ds J visits q y → NativeReplies l entry (ds ++ q) rs →
      TimersExpired u.cursor.store y.machine.external →
      Running y l.tid ((u.withStack (u.stack ++ st)).withStore y.machine.external) →
      ScopedChunk .output l ds J visits site dest q y) :
    ScopedChunk .output l ds J visits site dest p x := by
  have rel := running_relation cur.agrees run
  have mem : t.cursor.store = x.machine.external := rel.store
  cases n with
  | zero =>
    cases walk
    apply next cur log (mem ▸ TimersExpired.refl _)
    rw [← mem]
    exact (withCurrent (t.withStack (t.stack ++ st))).symm ▸ run
  | succ n =>
    have checked : PurePath l (t.withStack (t.stack ++ st)) (n + 1) :=
      (writerPurePath (l := l) walk start stack
        (mem ▸ cur.phys.kernel.filesApart)).1
    apply NativePrompt.bind (pureToScoped log pureSite (pure cur run (walk.append st) checked))
    rintro q y ⟨⟨here, atEnd, time⟩, records⟩
    exact next here records time atEnd

/-- Run a pure epilogue through its physical RET under a scoped output chunk. -/
theorem finishPureEndScoped {l ds J visits p x t st entry rs site dest B o v}
    (pure : PureTransport l ds) (cur : Cursor l ds J visits p x)
    (log : NativeReplies l entry (ds ++ p) rs)
    (pureSite : ∀ {y tr}, Running y l.tid tr → site y)
    (exec : ExecWithin image B t o) (start : WriterCursor t)
    (empty : t.stack = []) (stack : ChatStack st) (run : Running x l.tid (t.withStack st))
    (ret : Thread.ret image st o = .next v)
    (next : ∀ {q y u}, Cursor l ds J visits q y → NativeReplies l entry (ds ++ q) rs →
      TimersExpired o.store y.machine.external →
      Thread.ret image st {o with store := y.machine.external} = .next u →
      Running y l.tid u → dest q y) :
    ScopedChunk .output l ds J visits site dest p x := by
  obtain ⟨n, u, _, walked, returned⟩ := exec
  obtain ⟨lastEmpty, last⟩ := step_done_withStack returned st
  have steps : StepsN image (n + 1) (t.withStack st) v := by
    have path := walked.append st
    rw [empty, lastEmpty, List.nil_append] at path
    exact path.trans (.succ (last.trans ret) (.zero _))
  have full : Running x l.tid (t.withStack (t.stack ++ st)) := by simpa only [empty, List.nil_append] using run
  have rel := running_relation cur.agrees full
  have mem : t.cursor.store = x.machine.external := rel.store
  have path : PurePath l (t.withStack st) (n + 1) := by
    have h := writerPurePath (l := l) (outer := st) walked start
      stack (mem ▸ cur.phys.kernel.filesApart)
    change PurePath l (t.withStack (t.stack ++ st)) n ∧ PurePath l (t.withStack (t.stack ++ st)) (n + 1) at h
    rw [empty, List.nil_append] at h
    exact @h.2
  apply mapEnd (pureToScoped log pureSite (pure cur run steps path))
  rintro q y ⟨⟨here, actual, time⟩, records⟩
  exact next here records (ret_store ret ▸ time) (retOn stack ret _) actual

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutWriter
