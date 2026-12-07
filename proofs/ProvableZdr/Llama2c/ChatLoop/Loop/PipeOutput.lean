import ProvableZdr.Llama2c.ChatLoop.Output.ModelReturn
import ProvableZdr.Llama2c.ChatLoop.Loop.Registers
import ProvableZdr.Llama2c.ChatLoop.Row

namespace ProvableZdr.Llama2c.ChatLoop.Loop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Compute.Greedy (Site)
open Output Decode Musl.Fmt Musl.Stdio
open Composition (Launch)

/-! pipe- and timer-native output games for one sampled chat position.

    Replaces the legacy TTY/`NoArmedTimer`/`InputWindow` path
    (`Output/Game.lean`, `Output/PieceGame.lean`, `Output/NewlineGame.lean`,
    `Loop/Output.lean`, `Public/PipePosition.lean`) with direct composition
    over `PipeMemoryAt`, `PipeStdioInv`, `ChatInputAt`, `VisitTimers`, and
    `Loop.pipeSpent`. -/

private theorem pipeSpent_prefixLimit_eos {pos : Nat} {fresh : Bool} {spent_m spent_n : Nat}
    (hM : spent_m ≤ prefixLimit pos + guideBytes pos fresh) (hN : spent_n ≤ spent_m + 1) :
    spent_n ≤ prefixLimit (pos + 1) := by
  cases pos with
  | zero =>
    cases fresh <;> simp only [prefixLimit, guideBytes, ↓reduceIte, Bool.false_eq_true, Spec.Llama2c.maxPiece] at hM ⊢
    · omega
    · have h : systemGuide.length + userGuide.length + assistantGuide.length = 49 := by decide +kernel
      omega
  | succ p =>
    cases fresh <;> simp only [prefixLimit, guideBytes, Nat.succ_ne_zero, ↓reduceIte, Bool.false_eq_true, Spec.Llama2c.maxPiece] at hM ⊢
    · omega
    · have h : userGuide.length + assistantGuide.length = 17 := by decide +kernel
      omega

private theorem pipeSpent_prefixLimit_skip {pos : Nat} {fresh : Bool} {spent_m : Nat}
    (hM : spent_m ≤ prefixLimit pos + guideBytes pos fresh) :
    spent_m ≤ prefixLimit (pos + 1) :=
  pipeSpent_prefixLimit_eos hM (Nat.le_succ _)

private theorem pipeSpent_prefixLimit_piece {pos piece : Nat} {spent_m spent_n : Nat}
    (hM : spent_m ≤ prefixLimit pos) (hPiece : piece ≤ Spec.Llama2c.maxPiece)
    (hN : spent_n ≤ spent_m + piece) :
    spent_n ≤ prefixLimit (pos + 1) := by
  cases pos with
  | zero =>
    simp only [prefixLimit, Spec.Llama2c.maxPiece] at hM hPiece ⊢; omega
  | succ p =>
    simp only [prefixLimit, Spec.Llama2c.maxPiece] at hM hPiece ⊢; omega

/-- Returned pipe/stdio/stack evidence from one inlined `printf` or `fflush`
    call inside `safe_printf`. -/
structure PipeFileReturn (l : Launch) (c : Context) (s : Site) (call : Call)
    (o : CFG.Output Value KernelData Reg.count) (H : Mallocng.HeapState)
    (allowance : Nat) (keep : KernelData → Prop) : Prop where
  abi : call.Returns o
  space : Memory.space o.store = Memory.space call.mem
  df : o.values[22] = call.args[22]
  memory : ∃ phase epoch user, PipeMemoryAt l c o.store H phase epoch user
  cost : pipeSpent l o.store ≤ pipeSpent l call.mem + allowance
  live : keep o.store
  spill : s = .subsequent → Readable o.store (call.rsp + 72) 4 ∧
    memLoad o.store (call.rsp + 72) 32 = memLoad call.mem (call.rsp + 72) 32

/-- Bounded native `printf` or `fflush` contract at an inlined `safe_printf` call site. -/
def PipeFileReady {K : Knows} {α : Type} (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α)
    (l : Launch) (c : Context) (s : Site) (op : Operation)
    (v : Regs) (m : KernelData) (H : Mallocng.HeapState)
    (allowance limit : Nat) (keep : KernelData → Prop) (history : HistoryRule) : Prop :=
  ∀ call, CallArgs s op v m call →
    ∃ (S : CallsSpec true) (key : S.Ctx) (inputLimit n : Nat),
      S.size key ≤ inputLimit ∧ n ≤ limit ∧
      CallsBudgetAt Img.image op.fn S inputLimit n ∧
      S.pre key call.args call.mem ∧
      (∀ o rs, S.post key o rs → PipeFileReturn l c s call o H allowance keep ∧ history.holds rs) ∧
      (∀ u rs, Calls.Stopped Img.image c.tid u → S.exit key c.tid u rs → Q (acc ++ callsObserved obs rs) u) ∧
      (∀ u rs, S.StoreFaultEvidence K Img.image c.tid u → S.fault K key c.tid u rs → Q (acc ++ callsObserved obs rs) u)

/-- pipe-native `callGame` for either `printf` or `fflush` inside `safe_printf`. -/
theorem pipeCallGame {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l : Launch} {c : Context} {s : Site} {v : Regs} {m : KernelData} {H : Mallocng.HeapState}
    (op : Operation) (st : List (Frame KernelData))
    (room : Decode.Scan.Room v m)
    (ref : Readable m 0x416fd0 8 ∧ memLoad m 0x416fd0 64 = Musl.Stdio.stdout)
    (away : Musl.Stdio.StackApart m [] (callWrites s (word v 4))) (task : CallsTaskEntry m c.tid)
    (keep : KernelData → Prop) (history : HistoryRule) (allowance limit b : Nat)
    (callee : PipeFileReady (K := K) obs Q acc l c s op v m H allowance limit keep history)
    (next : ∀ call o rs w, history.holds rs → CallArgs s op v m call →
      PipeFileReturn l c s call o H allowance keep →
      Reloaded s op o.values w ((word v 1).setWidth 32) → word w 4 = word v 4 → w[22] = v[22] →
      pipeSpent l o.store ≤ pipeSpent l m + allowance → CallsTaskEntry o.store c.tid →
      CallsSegment L c.tid obs Q b (acc ++ callsObserved obs rs) (continuation s op w o.store st)) :
    CallsSegment L c.tid obs Q (limit + 8 + b) acc ((Decode.Filter.block s op.phase v m).withStack st) := by
  obtain ⟨call, ⟨j, hj, front⟩, args⟩ := toCallAtReference s op st room ref
  have prefixCost : pipeSpent l call.mem = pipeSpent l m := by
    apply pipeSpentAfterWrites l args.frame
    intro p hp w hw
    apply away.streams p _ w hw
    rcases List.mem_cons.mp hp with rfl | h
    · decide
    · obtain rfl := List.mem_singleton.mp h; decide
  obtain ⟨spec, key, inputLimit, n, size, cost, budget, pre, post, exit_, fault⟩ := callee call args
  obtain ⟨u, start, run⟩ := budget key call.args call.mem size pre (frames s op st)
  obtain rfl := Option.some.inj (start.symm.trans (entered s op call st))
  obtain ⟨_, eq⟩ := args.frame.eq
  have current : CallsTaskEntry call.mem c.tid := task.of_tasks (by rw [eq]) (by rw [eq])
  have game := run K L c.tid current.current current.alone α obs acc
  have tail_ := Calls.resumeOrStop (Q := Q) (b := 2 + b) game current (fun o rs result after_ => by
    obtain ⟨out, logged⟩ := post o rs result
    have sp : word o.values 4 = word v 4 := by rw [out.abi.2.1, args.rsp]; bv_omega
    have slot : call.rsp + 72 = word v 4 + 64 := by rw [args.rsp]; bv_omega
    have saved (later : s = .subsequent) : Readable o.store (word o.values 4 + 64) 4 ∧
        memLoad o.store (word o.values 4 + 64) 32 = (word v 1).setWidth 32 := by
      obtain ⟨read, value⟩ := out.spill later
      rw [slot] at read value
      rw [sp]; exact ⟨read, value.trans (args.token later)⟩
    obtain ⟨w, ⟨k, hk, path⟩, back⟩ := afterReturn s op o.values o.store st _ saved
    have continuation_ := next call o rs w logged args out back
      ((congrArg (Value.get 64) back.loop.stack).trans sp)
      (back.loop.df.trans (out.df.trans args.df))
      (prefixCost ▸ out.cost) after_
    exact ⟨_, resume args out.abi st, (CallsInvariant.steps (fun loc => loc "chat" _ (returnLabel s op) _
      ForwardSite.lookup (by cases s <;> cases op <;> rfl)) path continuation_).mono (by omega)⟩) exit_ fault
  apply (CallsInvariant.steps (fun loc => ?_) front tail_).mono (by omega)
  exact loc "chat" _ (Decode.Filter.label s op.phase) _ ForwardSite.lookup (by cases s <;> cases op <;> rfl)

/-- pipe-native `pieceGame`: optional `printf("%s", piece)` followed by `fflush(stdout)`. -/
theorem pipePieceGame {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l : Launch} {c : Context} {s : Site} {v : Regs} {m : KernelData} {H : Mallocng.HeapState}
    (p : Musl.Stdio.Formats.ScanPiece) (st : List (Frame KernelData))
    (room : Decode.Scan.Room v m)
    (memM : ∃ phase epoch user, PipeMemoryAt l c m H phase epoch user)
    (away : Musl.Stdio.StackApart m [] (callWrites s (word v 4))) (task : CallsTaskEntry m c.tid)
    (keep : KernelData → Prop) (history : HistoryRule) (live : keep m)
    (printBudget flushBudget b : Nat)
    (print : Decode.Filter.emits (Decode.Scan.outputBytes p) = true →
      PipeFileReady (K := K) obs Q acc l c s .print v m H (Decode.Scan.outputBytes p).length printBudget keep history)
    (flush : ∀ w n rs, history.holds rs → keep n → BeforeFlush s v w → Memory.space n = Memory.space m →
      (∃ phase epoch user, PipeMemoryAt l c n H phase epoch user) →
      pipeSpent l n ≤ pipeSpent l m + Decode.Scan.charge p →
      PipeFileReady (K := K) obs Q (acc ++ callsObserved obs rs) l c s .flush w n H 0 flushBudget keep history)
    (next : ∀ w n rs, history.holds rs → keep n → AfterFlush s v w → Memory.space n = Memory.space m →
      (∃ phase epoch user, PipeMemoryAt l c n H phase epoch user) →
      pipeSpent l n ≤ pipeSpent l m + Decode.Scan.charge p → CallsTaskEntry n c.tid →
      CallsSegment L c.tid obs Q b (acc ++ callsObserved obs rs) (atAction s .next w n st)) :
    CallsSegment L c.tid obs Q (printBudget + flushBudget + 16 + b) acc
      ((Decode.Filter.block s (if Decode.Filter.emits (Decode.Scan.outputBytes p) then .print else .flush) v m).withStack st) := by
  have finish (u n rs) (logged : history.holds rs) (live_ : keep n) (before : BeforeFlush s v u)
      (space : Memory.space n = Memory.space m)
      (memN : ∃ phase epoch user, PipeMemoryAt l c n H phase epoch user)
      (cost : pipeSpent l n ≤ pipeSpent l m + Decode.Scan.charge p)
      (current : CallsTaskEntry n c.tid) :
      CallsSegment L c.tid obs Q (flushBudget + 8 + b) (acc ++ callsObserved obs rs)
        ((Decode.Filter.block s .flush u n).withStack st) := by
    have floor : Decode.Scan.bottom u = Decode.Scan.bottom v := by unfold Decode.Scan.bottom; rw [before.stack]
    have r : Decode.Scan.Room u n := by unfold Decode.Scan.Room; rw [floor]; exact room.ofSpace space
    have sep : Musl.Stdio.StackApart n [] (callWrites s (word u 4)) := before.stack ▸ away.restrict space (fun _ hw => hw)
    obtain ⟨ph', ep', u', pm⟩ := memN
    have refN : Readable n 0x416fd0 8 ∧ memLoad n 0x416fd0 64 = Musl.Stdio.stdout :=
      pm.stdio.references (0x416fd0, Musl.Stdio.stdout) (by decide)
    apply pipeCallGame .flush st r refN sep current keep history 0 flushBudget b
      (flush u n rs logged live_ before space ⟨ph', ep', u', pm⟩ cost)
    intro call o tail w flushed args out reload sp df paid current'
    have total := Nat.le_trans (by simpa using paid) cost
    have back := next w o.store (rs ++ tail) (history.append logged flushed) out.live
      (Output.afterFlush before args out.abi reload sp df)
      ((out.space.trans args.frame.space).trans space) out.memory total current'
    simpa [continuation, callsObserved, List.append_assoc] using back
  cases emitted : Decode.Filter.emits (Decode.Scan.outputBytes p) with
  | false =>
    have unchanged : BeforeFlush s v v := ⟨rfl, CalleeSavedKept.refl v, rfl, fun _ => rfl⟩
    have end_ := finish v m [] history.empty live unchanged rfl memM (by omega) task
    simpa [callsObserved] using end_.mono (m := printBudget + flushBudget + 16 + b) (by omega)
  | true =>
    simp only [↓reduceIte]
    obtain ⟨_, _, _, pmM⟩ := memM
    have refM : Readable m 0x416fd0 8 ∧ memLoad m 0x416fd0 64 = Musl.Stdio.stdout :=
      pmM.stdio.references (0x416fd0, Musl.Stdio.stdout) (by decide)
    apply (pipeCallGame .print st room refM away task keep history (Decode.Scan.outputBytes p).length
      printBudget (flushBudget + 8 + b) (print emitted) ?_).mono (by omega)
    intro call o rs w printed args out reload sp df cost current
    exact finish w o.store rs printed out.live (beforeFlush args out.abi reload sp df)
      (out.space.trans args.frame.space) out.memory (by simpa [Decode.Scan.charge, emitted] using cost) current

/-- Returned pipe/stdio evidence from `putchar('\n')` at an EOS position. -/
structure PipeNewlineReturn (l : Launch) (c : Context) (call : Call) (m : KernelData)
    (H : Mallocng.HeapState) (o : CFG.Output Value KernelData Reg.count)
    (rs : List (KernelState × Decision))
    (keep : KernelData → Prop) (history : HistoryRule) : Prop where
  abi : call.Returns o
  df : o.values[22] = call.args[22]
  history : history.holds rs
  cost : pipeSpent l o.store ≤ pipeSpent l m + 1
  memory : ∃ phase epoch user, PipeMemoryAt l c o.store H phase epoch user
  live : keep o.store

/-- Bounded native `putchar('\n')` contract at an EOS position (budget ≤ 157). -/
def PipeNewlineReady {K : Knows} {α : Type} (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α)
    (l : Launch) (c : Context) (s : Site) (w : Regs) (m : KernelData) (H : Mallocng.HeapState)
    (keep : KernelData → Prop) (history : HistoryRule) : Prop :=
  ∀ call, Newline.Args (.eos s) w m call →
    ∃ (S : CallsSpec true) (key : S.Ctx) (inputLimit n : Nat),
      S.size key ≤ inputLimit ∧ n ≤ 157 ∧
      CallsBudgetAt Img.image "putchar" S inputLimit n ∧
      S.pre key call.args call.mem ∧
      (∀ o rs, S.post key o rs → PipeNewlineReturn l c call m H o rs keep history) ∧
      (∀ u rs, Calls.Stopped Img.image c.tid u → S.exit key c.tid u rs → Q (acc ++ callsObserved obs rs) u) ∧
      (∀ u rs, S.StoreFaultEvidence K Img.image c.tid u → S.fault K key c.tid u rs → Q (acc ++ callsObserved obs rs) u)

/-- pipe-native decoded-branch layout for one sampled position. -/
structure PipeDecodeLayout {K : Knows} {α : Type} (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α)
    (l : Launch) (c : Context) (s : Site) (v : Regs) (m : KernelData) (tok base : BitVec 64)
    (H : Mallocng.HeapState) (B : ScanCall → Nat) (scanBudget printBudget flushBudget : Nat)
    (keep : KernelData → Prop) (history : HistoryRule) : Prop where
  input : Decode.Input s v m tok base
  away : Musl.Stdio.StackApart m [] (callWrites s (word v 4))
  afterScan : ∀ k, (let bos := Lookup.previous s v == 1
    KeptBytes m k (lookupWrites s bos v ++ Scan.writes s bos v)) →
    keep k ∧ (∃ phase epoch user, PipeMemoryAt l c k H phase epoch user) ∧ pipeSpent l k = pipeSpent l m
  price : ∀ sc, Scan.Checked sc → reachedScanner s v m base sc → B sc ≤ scanBudget
  print : ∀ sc w store, Scan.Checked sc → reachedScanner s v m base sc → sc.piece.bytes = selectedBytes s v →
    BeforeFlush s v w →
    (let bos := Lookup.previous s v == 1
     Filter.pointer s w = Scan.outputPtr sc.piece tok
       (if bos && ((Calls.Tokenizer.piece (s.index v).toNat).headD 0).toBitVec == 32
        then source s v m base + 1 else source s v m base)) →
    (let bos := Lookup.previous s v == 1
     KeptBytes m store (lookupWrites s bos v ++ Scan.writes s bos v)) →
    CString store (Filter.pointer s w) (Scan.outputBytes sc.piece) →
    Filter.emits (Scan.outputBytes sc.piece) = true →
    PipeFileReady (K := K) obs Q acc l c s .print w store H (Scan.outputBytes sc.piece).length printBudget keep history
  flush : ∀ sc w store rs, history.holds rs → Scan.Checked sc → reachedScanner s v m base sc → keep store →
    BeforeFlush s v w → Memory.space store = Memory.space m →
    (∃ phase epoch user, PipeMemoryAt l c store H phase epoch user) →
    pipeSpent l store ≤ pipeSpent l m + Scan.charge sc.piece →
    PipeFileReady (K := K) obs Q (acc ++ callsObserved obs rs) l c s .flush w store H 0 flushBudget keep history

/-- pipe-native output layout at a reached greedy finish (no `NoArmedTimer`
    and no legacy `InputWindow` / TTY `StdioInv`). -/
structure PipeOutputLayout {K : Knows} {α : Type} (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (acc : List α)
    (l : Launch) (c : Context) (s : Site) (v : Regs) (m : KernelData) (tok base : BitVec 64)
    (H : Mallocng.HeapState) (B : ScanCall → Nat) (scanBudget printBudget flushBudget : Nat)
    (keep : KernelData → Prop) (history : HistoryRule) : Prop where
  decoded : eos s v = false → pending v = false →
    PipeDecodeLayout (K := K) obs Q acc l c s v m tok base H B scanBudget printBudget flushBudget keep history
  newline : eos s v = true →
    Musl.Fmt.Region m (word v 4 - 8) 8 ∧
    ∀ w, Passed s (pending v) v w → PipeNewlineReady (K := K) obs Q acc l c s w m H keep history

/-- pipe-native `outputPosition`: handles EOS newline, suppressed prompt token,
    and decoded `sscanf` + optional `printf` + `fflush` branches under `PipeMemoryAt`,
    preserving the exact reached heap `H`. -/
theorem pipeOutputPosition {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l : Launch} {c : Context} {s : Site} {v : Regs} {m : KernelData}
    {H : Mallocng.HeapState} {phase : ChatInputPhase} {epoch : KernelData} {user : List UInt8}
    {pos : Nat} {fresh : Bool} {tok base : BitVec 64} (st : List (Frame KernelData))
    (idBound : (s.index v).toNat < 32000) (i : (Assistant.index v).toNat < 2^31) (n : (Assistant.length v).toNat < 2^31)
    (spent : pipeSpent l m ≤ prefixLimit pos + guideBytes pos fresh)
    (forced : fresh = true → (Assistant.index v).toNat < (Assistant.length v).toNat)
    (mem : PipeMemoryAt l c m H phase epoch user)
    (keep : KernelData → Prop) (history : HistoryRule) (live : keep m)
    {B : ScanCall → Nat} (scanner : ∀ sc, Scan.Checked sc → Scan.Runs sc (B sc))
    (scanBudget printBudget flushBudget b : Nat)
    (layout : PipeOutputLayout (K := K) obs Q acc l c s v m tok base H B
      scanBudget printBudget flushBudget keep history)
    (next : ∀ w store rs, AtLimit s v w → keep store → history.holds rs →
      (∃ phase' epoch' user', PipeMemoryAt l c store H phase' epoch' user') →
      pipeSpent l store ≤ prefixLimit (pos + 1) →
      CallsSegment L c.tid obs Q b (acc ++ callsObserved obs rs) (atAction s .next w store st)) :
    CallsSegment L c.tid obs Q (max 167 (scanBudget + printBudget + flushBudget + 67) + b) acc
      ((s.atPhase .finish Img.place_chat v m).withStack st) := by
  cases stop : eos s v with
  | true =>
    obtain ⟨slot, nlReady⟩ := layout.newline stop
    obtain ⟨w, ⟨j, cap, path⟩, passed⟩ := route s v m st i n
    have branch : action (pending v) (eos s v) = .newline := by simp [stop, action]
    rw [branch] at path
    have stack : word w 4 = word v 4 := congrArg (Value.get 64) passed.kept.stack
    obtain ⟨call, ⟨k, kCap, toCallPath⟩, args⟩ := Newline.toCall (.eos s) w m st (stack ▸ slot)
    obtain ⟨S, key, inputLimit, costN, hSize, hCost, budget, pre, post, exit_, fault⟩ := nlReady w passed call args
    obtain ⟨t, entered, run⟩ := budget key call.args call.mem hSize pre (Newline.frames (.eos s) st)
    obtain rfl := Option.some.inj (entered.symm.trans (Newline.entry (.eos s) call st))
    obtain ⟨_, stored⟩ := (KeptBytes.store m (word w 4 - 8) (Newline.pc (.eos s))).eq
    have atCall : CallsTaskEntry call.mem c.tid :=
      mem.task.of_tasks (m' := call.mem) (by rw [args.mem, stored]) (by rw [args.mem, stored])
    have resumed : CallsSegment L c.tid obs Q (costN + (b + 1)) acc (Newline.called (.eos s) call st) := by
      apply Calls.resumeOrStop (Q := Q) (b := b) (run K L c.tid atCall.current atCall.alone α obs acc) atCall
        (fun o rs result _ => by
          have ret := post o rs result
          have sp : word o.values 4 = word v 4 := by
            rw [ret.abi.2.1, args.rsp, BitVec.sub_add_cancel]; exact stack
          have df : o.values[22] = v[22] := ret.df.trans (args.df.trans passed.kept.df)
          have lim := afterNewline passed args ret.abi sp df stop idBound
          exact ⟨_, Newline.resume args ret.abi st,
            next o.values o.store rs lim ret.live ret.history ret.memory
              (pipeSpent_prefixLimit_eos spent ret.cost)⟩)
        exit_ fault
    have nlGame : CallsSegment L c.tid obs Q (161 + b) acc (Newline.start (.eos s) w m st) := by
      apply (CallsInvariant.steps (fun loc => ?_) toCallPath resumed).mono (by omega)
      cases s with
      | initial => exact loc "chat" _ 21 _ ForwardSite.lookup rfl
      | subsequent => exact loc "chat" _ 44 _ ForwardSite.lookup rfl
    apply (CallsInvariant.steps (fun loc => ?_) path nlGame).mono (by omega)
    exact loc "chat" _ (s.label .finish) _ ForwardSite.lookup (by cases s <;> rfl)
  | false =>
    cases more : pending v with
    | true =>
      obtain ⟨w, ⟨j, hj, path⟩, passed⟩ := route s v m st i n
      rw [more, stop] at path
      have bound : pipeSpent l m ≤ prefixLimit (pos + 1) := pipeSpent_prefixLimit_skip spent
      have tail_ := next w m [] (afterSkip (more ▸ passed) idBound) live history.empty
        ⟨phase, epoch, user, mem⟩ bound
      simp only [callsObserved, List.flatMap_nil, List.append_nil] at tail_
      apply (CallsInvariant.steps (fun loc => ?_) path tail_).mono (by omega)
      exact loc "chat" _ (s.label .finish) _ ForwardSite.lookup (by cases s <;> rfl)
    | false =>
      have noGuide : fresh = false := by
        cases fresh with
        | false => rfl
        | true =>
          exact False.elim (by
            have hit : pending v = true := decide_eq_true (forced rfl)
            rw [more] at hit; contradiction)
      have available : pipeSpent l m ≤ prefixLimit pos := by
        simpa [noGuide, guideBytes] using spent
      have d := layout.decoded stop more
      obtain ⟨sc, w, store, checked, origin, ⟨j, hj, scanPath⟩, pieceEq, ptrEq, text, small,
        sp, bank, df, token, frame⟩ := decodedFrame d.input idBound i n more stop st scanner
      obtain ⟨liveS, memS, spentS⟩ := d.afterScan store frame
      have roomW : Decode.Scan.Room w store := by
        unfold Decode.Scan.Room; unfold Decode.Scan.bottom; rw [sp]; exact d.input.room.ofSpace frame.space
      have awayW : Musl.Stdio.StackApart store [] (callWrites s (word w 4)) :=
        sp ▸ d.away.restrict frame.space (fun _ hw => hw)
      obtain ⟨_, eqS⟩ := frame.eq
      have taskS : CallsTaskEntry store c.tid := mem.task.of_tasks (by rw [eqS]) (by rw [eqS])
      have reached : reachedScanner s v m base sc := origin
      have scanPrice : B sc ≤ scanBudget := d.price sc checked reached
      have beforeW : BeforeFlush s v w := ⟨sp, bank, df, token⟩
      have pieceSeg := pipePieceGame (K := K) (L := L) (obs := obs) (Q := Q) (acc := acc)
        (l := l) (c := c) (s := s) (v := w) (m := store) (H := H) sc.piece st roomW memS awayW taskS
        keep history liveS printBudget flushBudget b
        (fun em => d.print sc w store checked reached pieceEq beforeW ptrEq frame text em)
        (fun u n rs logged liveU bef spN memN costN =>
          d.flush sc u n rs logged checked reached liveU
            ⟨bef.stack.trans sp, bank.trans bef.bank, bef.df.trans df, fun h => (bef.token h).trans (token h)⟩
            (spN.trans frame.space) memN (by rw [spentS] at costN; exact costN))
        (fun u n rs logged liveU aft _ memN costN _ => by
          have aftFull : AfterFlush s v u :=
            ⟨aft.stack.trans sp, aft.bx.trans bank.1, aft.bp.trans bank.2.1,
             aft.count.trans bank.2.2.1, aft.sampler.trans bank.2.2.2.1,
             aft.r14.trans bank.2.2.2.2.1,
             by cases s with
                | initial => exact aft.sample.trans bank.2.2.2.2.2.1
                | subsequent => exact aft.sample.trans (congrArg (BitVec.setWidth 64) (token rfl)),
             aft.controls.trans bank.2.2.2.2.2.2, aft.df.trans df⟩
          have costM : pipeSpent l n ≤ pipeSpent l m + Decode.Scan.charge sc.piece := by
            rw [spentS] at costN; exact costN
          exact next u n rs (afterFlush aftFull idBound) liveU logged memN
            (pipeSpent_prefixLimit_piece available small costM))
      apply (CallsInvariant.steps (fun loc => ?_) scanPath pieceSeg).mono (by omega)
      exact loc "chat" _ (s.label .finish) _ ForwardSite.lookup (by cases s <;> rfl)

/-- Complete pipe-native model + sample + output step for one chat position,
    directly producing the exact `CallsSegment` required by `LoopPositionStep`
    and `Public.PipePaths.position`. -/
theorem pipeModelToLimit {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l : Launch} {c : Context} {s : Site} {pos : Nat} {fresh : Bool} {v : Regs} {m : KernelData}
    {H : Mallocng.HeapState} {phase : ChatInputPhase} {epoch : KernelData} {user : List UInt8}
    {arrays : Compute.Forward.Run.Arrays} {writes : List Range}
    (st : List (Frame KernelData))
    (selected : Selected c s pos fresh v m)
    (mem : PipeMemoryAt l c m H phase epoch user)
    (noFiles : c.files = [])
    (admits : ForwardSite.Input s v m arrays writes)
    (writesSafe : WriteLayout c H ([(word v 4 - 8, 8)] ++ writes))
    (text : ∀ w ∈ [(word v 4 - 8, 8)] ++ writes, NumDisjoint (Alloc.sp c.caller + 656, user.length + 1) w)
    (apart : Musl.Stdio.StackApart m [] ([(word v 4 - 8, 8)] ++ writes))
    (buffer : ∀ i, (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat →
      ∀ w ∈ [(word v 4 - 8, 8)] ++ writes, Apart m (field m stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)
    (spent : pipeSpent l m ≤ prefixLimit pos + guideBytes pos fresh)
    (persistent : KernelData → Prop)
    (retain : ∀ store, KeptBytes m store ([(word v 4 - 8, 8)] ++ writes) → persistent store)
    (history : HistoryRule) {B : ScanCall → Nat} (scanner : ∀ sc, Scan.Checked sc → Scan.Runs sc (B sc))
    (scanBudget printBudget flushBudget b : Nat)
    (layout : ∀ out store, ForwardSite.Sampled s v out m →
      KeptBytes m store ([(word v 4 - 8, 8)] ++ writes) →
      PipeMemoryAt l c store H phase epoch user →
      memLoad store (Alloc.sp c.caller + 92) 32 = memLoad m (Alloc.sp c.caller + 92) 32 →
      pipeSpent l store = pipeSpent l m →
      PipeOutputLayout (K := K) obs Q acc l c s out store
        (word c.caller.args 6) (memLoad store (word c.caller.args 6) 64) H B
        scanBudget printBudget flushBudget
        (fun k => memLoad k (Alloc.sp c.caller + 92) 32 = Assistant.length v ∧ persistent k) history)
    (next : ∀ out w store rs, ForwardSite.Sampled s v out m → AtLimit s out w →
      PipeState l c (pos + 1) w store → persistent store → history.holds rs →
      CallsSegment L c.tid obs Q b (acc ++ callsObserved obs rs) (atAction s .next w store st)) :
    CallsSegment L c.tid obs Q (modelBudget + max 167 (scanBudget + printBudget + flushBudget + 67) + b) acc
      ((ForwardSite.block s v m).withStack st) := by
  apply (sampleToPipeOutput mem admits noFiles st writesSafe text apart buffer
    (max 167 (scanBudget + printBudget + flushBudget + 67) + b) ?_).mono (by omega)
  intro out store sample frame memS countEq spentEq
  have size : (Assistant.length v).toNat < 2^31 := selected.count ▸ mem.tokensValid.length
  have ix : Assistant.index out = Assistant.index v := congrArg (BitVec.setWidth 32) sample.rbx
  have len : Assistant.length out = Assistant.length v := congrArg (BitVec.setWidth 32) sample.r12
  have fit : (ForwardSite.position s v).toNat < 512 := admits.forward.position
  have countS : memLoad store (Alloc.sp c.caller + 92) 32 = Assistant.length v :=
    countEq.trans selected.count.symm
  apply pipeOutputPosition (K := K) (L := L) (obs := obs) (Q := Q) (acc := acc)
    (l := l) (c := c) (s := s) (v := out) (m := store) (H := H) (phase := phase) (epoch := epoch) (user := user)
    (pos := pos) (fresh := fresh) st sample.token
    (ix ▸ Nat.lt_of_le_of_lt selected.indexBound size) (len ▸ size)
    (by rw [spentEq]; exact spent)
    (fun yes => ix ▸ len ▸ selected.forced yes)
    memS
    (fun k => memLoad k (Alloc.sp c.caller + 92) 32 = Assistant.length v ∧ persistent k)
    history ⟨countS, retain store frame⟩ scanner scanBudget printBudget flushBudget b
    (layout out store sample frame memS countEq spentEq)
  intro w n rs lim live logged memN charge
  have result := progress sample lim fit
  have state : PipeState l c (pos + 1) w n :=
    ⟨⟨H, memN⟩, lim.stack.trans (sample.stack.trans selected.stack),
     lim.sampler.trans (sample.sampler.trans selected.sampler),
     lim.controls.trans (sample.controls.trans selected.controls),
     (lim.df.trans sample.df) ▸ selected.df,
     lim.count.trans (len.trans live.1.symm),
     lim.bx ▸ lim.count ▸ ix ▸ len ▸ selected.indexBound, result.2.2, charge⟩
  exact next out w n rs sample lim state live.2 logged

/-- Complete pipe-native model + sample + output step for one chat position,
    carrying `c.heapFacts` and `encodeReserveAt c.sortedSlot (pos + 1)` across
    the fixed heap `H` to produce `ReservedPipeState l c (pos + 1)` directly
    for `Row.LoopPositionStep` and `Public.PipePaths.position`. -/
theorem pipeModelToLimitReserved {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l : Launch} {c : Context} {s : Site} {pos : Nat} {fresh : Bool} {v : Regs} {m : KernelData}
    {H : Mallocng.HeapState} {phase : ChatInputPhase} {epoch : KernelData} {user : List UInt8}
    {arrays : Compute.Forward.Run.Arrays} {writes : List Range}
    (st : List (Frame KernelData))
    (selected : Selected c s pos fresh v m)
    (mem : ReservedPipeMemoryAt l c m H phase epoch user (pos + 1))
    (noFiles : c.files = [])
    (admits : ForwardSite.Input s v m arrays writes)
    (writesSafe : WriteLayout c H ([(word v 4 - 8, 8)] ++ writes))
    (text : ∀ w ∈ [(word v 4 - 8, 8)] ++ writes, NumDisjoint (Alloc.sp c.caller + 656, user.length + 1) w)
    (apart : Musl.Stdio.StackApart m [] ([(word v 4 - 8, 8)] ++ writes))
    (buffer : ∀ i, (field m stdin 8 64).toNat + i < (field m stdin 16 64).toNat →
      ∀ w ∈ [(word v 4 - 8, 8)] ++ writes, Apart m (field m stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2)
    (spent : pipeSpent l m ≤ prefixLimit pos + guideBytes pos fresh)
    (persistent : KernelData → Prop)
    (retain : ∀ store, KeptBytes m store ([(word v 4 - 8, 8)] ++ writes) →
      persistent store ∧ c.heapFacts store H ∧ encodeReserveAt c.sortedSlot (pos + 1) store H)
    (history : HistoryRule) {B : ScanCall → Nat} (scanner : ∀ sc, Scan.Checked sc → Scan.Runs sc (B sc))
    (scanBudget printBudget flushBudget b : Nat)
    (layout : ∀ out store, ForwardSite.Sampled s v out m →
      KeptBytes m store ([(word v 4 - 8, 8)] ++ writes) →
      ReservedPipeMemoryAt l c store H phase epoch user (pos + 1) →
      memLoad store (Alloc.sp c.caller + 92) 32 = memLoad m (Alloc.sp c.caller + 92) 32 →
      pipeSpent l store = pipeSpent l m →
      PipeOutputLayout (K := K) obs Q acc l c s out store
        (word c.caller.args 6) (memLoad store (word c.caller.args 6) 64) H B
        scanBudget printBudget flushBudget
        (fun k => memLoad k (Alloc.sp c.caller + 92) 32 = Assistant.length v ∧
          persistent k ∧ c.heapFacts k H ∧ encodeReserveAt c.sortedSlot (pos + 1) k H) history)
    (next : ∀ out w store rs, ForwardSite.Sampled s v out m → AtLimit s out w →
      ReservedPipeState l c (pos + 1) w store → persistent store → history.holds rs →
      CallsSegment L c.tid obs Q b (acc ++ callsObserved obs rs) (atAction s .next w store st)) :
    CallsSegment L c.tid obs Q (modelBudget + max 167 (scanBudget + printBudget + flushBudget + 67) + b) acc
      ((ForwardSite.block s v m).withStack st) := by
  apply (sampleToPipeOutput mem.toPipeMemoryAt admits noFiles st writesSafe text apart buffer
    (max 167 (scanBudget + printBudget + flushBudget + 67) + b) ?_).mono (by omega)
  intro out store sample frame memS countEq spentEq
  have size : (Assistant.length v).toNat < 2^31 := selected.count ▸ mem.tokensValid.length
  have ix : Assistant.index out = Assistant.index v := congrArg (BitVec.setWidth 32) sample.rbx
  have len : Assistant.length out = Assistant.length v := congrArg (BitVec.setWidth 32) sample.r12
  have fit : (ForwardSite.position s v).toNat < 512 := admits.forward.position
  have countS : memLoad store (Alloc.sp c.caller + 92) 32 = Assistant.length v :=
    countEq.trans selected.count.symm
  obtain ⟨persS, factsS, resS⟩ := retain store frame
  have resMemS : ReservedPipeMemoryAt l c store H phase epoch user (pos + 1) :=
    ⟨memS, factsS, resS⟩
  apply pipeOutputPosition (K := K) (L := L) (obs := obs) (Q := Q) (acc := acc)
    (l := l) (c := c) (s := s) (v := out) (m := store) (H := H) (phase := phase) (epoch := epoch) (user := user)
    (pos := pos) (fresh := fresh) st sample.token
    (ix ▸ Nat.lt_of_le_of_lt selected.indexBound size) (len ▸ size)
    (by rw [spentEq]; exact spent)
    (fun yes => ix ▸ len ▸ selected.forced yes)
    memS
    (fun k => memLoad k (Alloc.sp c.caller + 92) 32 = Assistant.length v ∧
      persistent k ∧ c.heapFacts k H ∧ encodeReserveAt c.sortedSlot (pos + 1) k H)
    history ⟨countS, persS, factsS, resS⟩ scanner scanBudget printBudget flushBudget b
    (layout out store sample frame resMemS countEq spentEq)
  intro w n rs lim live logged ⟨ph', ep', u', memN⟩ charge
  have result := progress sample lim fit
  have state : ReservedPipeState l c (pos + 1) w n :=
    ⟨⟨H, ph', ep', u', ⟨memN, live.2.2.1, live.2.2.2⟩⟩,
     lim.stack.trans (sample.stack.trans selected.stack),
     lim.sampler.trans (sample.sampler.trans selected.sampler),
     lim.controls.trans (sample.controls.trans selected.controls),
     (lim.df.trans sample.df) ▸ selected.df,
     lim.count.trans (len.trans live.1.symm),
     lim.bx ▸ lim.count ▸ ix ▸ len ▸ selected.indexBound, result.2.2, charge⟩
  exact next out w n rs sample lim state live.2.1 logged

end ProvableZdr.Llama2c.ChatLoop.Loop
