import ProvableZdr.Llama2c.BuildTokenizer.EncodeBody

/-! Tightened input/merge rooms for `encode`:
    - `InputRoom.search` receives the proved UTF-8 group bound `key.length ≤ 4`;
    - `MergeRoom.probe` receives the proved token-buffer bound `ids.length ≤ 1152`.
    Every underlying step lemma (`inputGroup`, `lookupAt`, `emitResult`,
    `probeFramed`, `scanLookup`, `scoreWinner`, `advanceScan`, `resetScan`,
    `winnerBranch`, `replaceRun`, `enterScan`, `noEos`) is reused verbatim. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Llama2c.ChatLoop Calls.Tokenizer Musl.Fmt Img.Fn.encode
open Prelude.Execution.CallingConvention (mxcsrControlBits)

/-! ### Input phase with `key.length ≤ 4` -/

structure InputRoom (g : InputLayout) : Prop where
  buf : Musl.Fmt.Region g.seed g.buf 57
  array : Writable Img.image.code g.seed g.array 4608
  num : Writable Img.image.code g.seed g.num 4
  readCount : Readable g.seed g.num 4
  countArray : Apart g.seed g.num 4 g.array 4608
  arrayAway : ∀ r ∈ g.collectWrites, Apart g.seed g.array 4608 r.1 r.2
  numAway : ∀ r ∈ g.collectWrites, Apart g.seed g.num 4 r.1 r.2
  scratchAway : ∀ r ∈ g.lookupWrites, Apart g.seed g.buf 57 r.1 r.2
  low : ∀ r ∈ g.lookupWrites, r.1.toNat + r.2 ≤ Memory.userLimit
  injective : AllInjective g.seed
  search : ∀ v m key, g.RegsAt v → KeptBytes g.seed m g.writes → CString m g.buf key →
    key.length ≤ 4 → SearchMemory .codepoint v m key g.src

theorem InputRoom.bounds {g : InputLayout} (r : InputRoom g) :
    ∀ x ∈ g.writes, x.1.toNat + x.2 ≤ Memory.userLimit := by
  intro x hx
  rcases List.mem_append.mp hx with inside | outside
  · rcases List.mem_cons.mp inside with rfl | stack
    · exact r.buf.low
    · exact r.low _ stack
  · rcases List.mem_cons.mp outside with rfl | last
    · exact r.num.1
    · exact List.mem_singleton.mp last ▸ r.array.1

theorem InputRoom.extend {g m k W} (r : InputRoom g) (frame : KeptBytes g.seed m g.writes)
    (step : KeptBytes m k W) (sub : W ⊆ g.writes) : KeptBytes g.seed k g.writes :=
  frame.absorb step (fun x hx => ⟨x, sub hx, Nat.le_refl _, Nat.le_refl _, r.bounds x (sub hx)⟩)

theorem InputRoom.afterCollect {g m k ids W} (r : InputRoom g)
    (old : KeptBytes g.seed m g.writes) (now : KeptBytes m k W) (sub : W ⊆ g.collectWrites)
    (st : Stored m g.array g.num ids) (cap : ids.length ≤ 1152) : Stored k g.array g.num ids :=
  st.across now (old.readable r.readCount) cap
    (fun x hx => Apart.of_space' old.space (r.arrayAway x (sub hx)))
    (fun x hx => Apart.of_space' old.space (r.numAway x (sub hx)))

theorem inputStep {g v m b bs ids} (room : InputRoom g) (s : Frames) (old : InputState g v m (b :: bs) ids) :
    ∃ w k key tail extra,
      StepsLe Img.image 1109 (block 33 b33 v m s) (if tail = [] then block 5 b5 w k s else block 33 b33 w k s) ∧
      key ++ tail = b :: bs ∧ 0 < key.length ∧ key.length ≤ 4 ∧ Emission key extra ∧ InputState g w k tail (ids ++ extra) := by
  have left : (g.buf, 57) ∈ g.collectWrites := List.mem_cons_self
  have collect : g.collectWrites ⊆ g.writes := fun _ hx => List.mem_append_left _ hx
  have scratch : [(g.buf, 57)] ⊆ g.collectWrites := fun _ hx => List.mem_singleton.mp hx ▸ left
  have stack : g.lookupWrites ⊆ g.collectWrites := fun _ hx => List.mem_cons_of_mem _ hx
  have output : emitWrites g.array g.num ⊆ g.writes := fun _ hx => List.mem_append_right _ hx
  have buf := room.buf.ofSpace old.frame.space
  have cap := old.cap
  obtain ⟨x, n, key, tail, gather, cut, pos, limit, str, remaining, count, cursor, kept, writes, _⟩ :=
    inputGroup s (old.regs.buf ▸ buf) (room.injective.of_space old.frame.space) old.text
      (old.regs.buf ▸ old.apart _ (collect left)) old.al
  rw [old.regs.buf] at writes
  have xt := old.regs.pure kept
  have nFrame := room.extend old.frame writes (fun _ hx => collect (scratch hx))
  have array := room.afterCollect old.frame writes scratch old.stored (by omega)
  have last := old.apart.suffix old.text cut pos cursor writes.space
  have xtKey : CString n g.buf key := xt.buf ▸ str
  have search := room.search x n key xt nFrame xtKey limit
  obtain ⟨o, look, found, saved, sp, df, searchWrites⟩ := lookupAt .codepoint s search
  change KeptBytes n o.store (SearchSite.codepoint.stackWrites (word x 4)) at searchWrites
  rw [xt.sp] at searchWrites
  have oFrame := room.extend nFrame searchWrites (fun _ hx => collect (stack hx))
  obtain ⟨bx, bp, r12, r13, r14, r15, controls⟩ := saved
  have regs := xt.kept sp bp r12 r13 r14 controls df
  have stored := room.afterCollect nFrame searchWrites stack array (by omega)
  have bufLow := room.buf.low
  have keyApart (target : BitVec 64) (n' : Nat) (away : Apart g.seed g.buf 57 target n') :
      Apart o.store g.buf (key.length + 1) target n' :=
    Apart.of_space' oFrame.space (away.symm.sub bufLow (Nat.le_refl _) (by omega)).symm
  have keyLive : CString o.store g.buf key := Trinkle.unchangedString xtKey searchWrites (fun x hx =>
    Apart.of_space' nFrame.space ((room.scratchAway x hx).symm.sub bufLow (Nat.le_refl _) (by omega)).symm)
  have area : EmitArea o.store g.array g.num g.buf key :=
    ⟨oFrame.writable room.num, oFrame.readable room.readCount, oFrame.writable room.array,
      Apart.of_space' oFrame.space room.countArray,
      keyLive, keyApart _ _ (room.numAway _ left).symm, keyApart _ _ (room.arrayAway _ left).symm,
      room.injective.of_space oFrame.space⟩
  have args : EmitAt o.values g.array g.num g.buf key := ⟨regs.array, regs.num, regs.buf, r15.trans count⟩
  have cutLen := congrArg List.length cut
  simp only [List.length_append] at cutLen
  have text := Trinkle.unchangedString remaining searchWrites (fun x hx => last _ (collect (stack hx)))
  have safe : TextApart g o.store (word o.values 3 + 1) tail := by
    rw [bx]; exact fun r hr => Apart.of_space' searchWrites.space (last r hr)
  obtain ⟨w, k, extra, emit, made, out, ts, al, cur, held, writeIds⟩ := emitResult s area args stored found pos limit
    (by omega) (bx ▸ text) (fun x hx => safe x (output hx))
  have state : InputState g w k tail (ids ++ extra) := by
    have roomLeft := made.bounds
    refine ⟨regs.pure (fun i hi => held i (by intro e; apply hi; simp_all)), room.extend oFrame writeIds output,
      ts, ?_, ?_, out, old.valid.append roomLeft.2, ?_⟩
    · rw [cur]; exact fun r hr => Apart.of_space' writeIds.space (safe r hr)
    · rw [al]; simp
    · rw [List.length_append]; omega
  exact ⟨w, k, key, tail, extra, ((gather.trans look).trans emit).mono (by omega), cut, pos, limit, made, state⟩

theorem inputLoop {g} (room : InputRoom g) (s : Frames) (fuel : Nat) {v m bs ids}
    (state : InputState g v m bs ids) (size : bs.length ≤ fuel) :
    ∃ w k out, StepsLe Img.image (1109 * fuel)
        (if bs = [] then block 5 b5 v m s else block 33 b33 v m s) (block 5 b5 w k s) ∧
      InputState g w k [] out ∧ out.length ≤ ids.length + bs.length := by
  induction fuel generalizing v m bs ids with
  | zero =>
    obtain rfl : bs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨v, m, ids, StepsLe.refl _ _, state, by simp⟩
  | succ n ih =>
    cases bs with
    | nil => exact ⟨v, m, ids, (StepsLe.refl _ _).mono (Nat.zero_le _), state, by simp⟩
    | cons b bs =>
      obtain ⟨x, m', key, tail, extra, step, cut, pos, _, made, after⟩ := inputStep room s state
      have sizes := congrArg List.length cut
      simp only [List.length_append] at sizes
      obtain ⟨w, k, out, path, finish, le⟩ := ih after (by omega)
      have growth := made.bounds.1
      exact ⟨w, k, out, (step.trans path).mono (by omega), finish, by rw [List.length_append] at le; omega⟩

/-! ### Merge phase with `ids.length ≤ 1152` -/

structure MergeRoom (g : InputLayout) : Prop where
  count : Readable g.seed g.num 4
  id : Readable g.seed (g.sp + 4) 4
  idWrite : Writable Img.image.code g.seed (g.sp + 4) 4
  scoreWrite : Writable Img.image.code g.seed (g.sp + 8) 4
  rom : Readable g.seed 0x41374c 4
  scoreApart : Apart g.seed (g.sp + 4) 4 (g.sp + 8) 4
  idApart : ∀ r ∈ g.probeWrites, Apart g.seed (g.sp + 4) 4 r.1 r.2
  countApart : ∀ r ∈ g.passWrites, Apart g.seed g.num 4 r.1 r.2
  arrayApart : ∀ r ∈ g.passWrites, Apart g.seed g.array 4608 r.1 r.2
  low : ∀ r ∈ g.mergeWrites, r.1.toNat + r.2 ≤ Memory.userLimit
  probe : ∀ v m ids i (inside : i + 1 < ids.length), ids.length ≤ 1152 →
    g.RegsAt v → KeptBytes g.seed m g.mergeWrites →
    Stored m g.array g.num ids → Sequence ids → word v 15 = BitVec.ofNat 64 i →
    ProbeRoom v m (ids.get ⟨i, by omega⟩) (ids.get ⟨i + 1, inside⟩) g.src
  score : ∀ v m i, g.RegsAt v → KeptBytes g.seed m g.mergeWrites → i < 32000 →
    word v 0 = BitVec.ofNat 64 i → ScoreRoom v m

theorem MergeRoom.extend {g m k W} (r : MergeRoom g) (fr : KeptBytes g.seed m g.mergeWrites)
    (next : KeptBytes m k W) (sub : W ⊆ g.mergeWrites) : KeptBytes g.seed k g.mergeWrites :=
  fr.absorb next (fun x hx => ⟨x, sub hx, Nat.le_refl _, Nat.le_refl _, r.low _ (sub hx)⟩)

theorem MergeRoom.probeFrame {g m k key} (r : MergeRoom g) (fr : KeptBytes m k (pairWrites g.sp g.buf key))
    (cap : key.length + 1 ≤ 57) : KeptBytes m k g.probeWrites := by
  have sub : g.probeWrites ⊆ g.mergeWrites := fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx)
  apply (KeptBytes.refl m _).absorb fr
  intro w hw
  have same (h : w ∈ g.probeWrites) := And.intro (Nat.le_refl w.1.toNat) (And.intro (Nat.le_refl (w.1.toNat + w.2)) (r.low _ (sub h)))
  rcases List.mem_cons.mp hw with rfl | hw
  · have h : (g.sp - 8, 8) ∈ g.probeWrites := List.mem_cons_self
    exact ⟨_, h, Nat.le_refl _, Nat.le_refl _, r.low _ (sub h)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · have h : (g.buf, 57) ∈ g.probeWrites := List.mem_cons_of_mem _ List.mem_cons_self
    exact ⟨_, h, Nat.le_refl _, Nat.add_le_add_left cap _, r.low _ (sub h)⟩
  · have h : w ∈ g.probeWrites := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)
    exact ⟨_, h, same h⟩

theorem MergeRoom.stored {g m k ids W} (r : MergeRoom g) (old : KeptBytes g.seed m g.mergeWrites)
    (fr : KeptBytes m k W) (sub : W ⊆ g.passWrites) (st : Stored m g.array g.num ids) (cap : ids.length ≤ 1152) :
    Stored k g.array g.num ids :=
  st.across fr (old.readable r.count) cap (fun x hx => Apart.of_space' old.space (r.arrayApart x (sub hx)))
    (fun x hx => Apart.of_space' old.space (r.countApart x (sub hx)))

private theorem passKeptV5 {g ids win i v w m} (h : PassAt g ids win i v m) (held : RegistersKeptBut [0, 19] v w) :
    PassAt g ids win i w m := by
  have keep (j : Nat) (lt : j < Reg.count) (live : j ∉ ([0, 19] : List Nat)) : word w j lt = word v j lt :=
    congrArg (Value.get 64) (held.get j lt live)
  exact ⟨h.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all)), h.frame, h.stored,
    ⟨by rw [keep 3 (by decide) (by decide)]; exact h.candidate.pos,
     by rw [keep 4 (by decide) (by decide)]; exact h.candidate.id⟩, (keep 15 (by decide) (by decide)).trans h.cursor⟩

theorem testPair {g ids win i v m} (r : MergeRoom g) (s : Frames) (old : PassAt g ids win i v m)
    (valid : Sequence ids) (cap : ids.length ≤ 1152) (inside : i + 1 < ids.length) :
    ∃ w k winner, StepsLe Img.image 38605 (block 8 b8 v m s) (block 13 b13 w k s) ∧ PassAt g ids winner i w k := by
  let a := ids.get ⟨i, by omega⟩
  let b := ids.get ⟨i + 1, inside⟩
  have ha : a < 32000 := valid.valid _ (List.getElem_mem (by omega : i < ids.length))
  have hb : b < 32000 := valid.valid _ (List.getElem_mem inside)
  obtain ⟨o, probe, found, saved, sp, df, writes⟩ :=
    probeFramed v m s ha hb (r.probe v m ids i inside cap old.regs old.frame old.stored valid old.cursor)
  rw [old.regs.sp, old.regs.buf] at writes
  have fr := r.probeFrame writes (Nat.le_trans (pairFits ha hb) (by decide))
  have sub : g.probeWrites ⊆ g.passWrites := fun _ hx => List.mem_append_left _ hx
  have pass : g.passWrites ⊆ g.mergeWrites := fun _ hx => List.mem_append_left _ hx
  obtain ⟨bx, bp, r12, r13, r14, r15, controls⟩ := saved
  have regs := old.regs.kept sp bp r12 r13 r14 controls df
  have id := old.candidate.id
  rw [old.regs.sp] at id
  have here : PassAt g ids win i o.values o.store :=
    ⟨regs, r.extend old.frame fr (fun _ hx => pass (sub hx)), r.stored old.frame fr sub old.stored cap,
      ⟨by rw [bx]; exact old.candidate.pos,
       by rw [regs.sp]; exact (fr.load r.id.1 (fun x hx => Apart.of_space' old.frame.space (r.idApart x hx))).trans id⟩,
      r15.trans old.cursor⟩
  rcases scanLookup s found with ⟨x, miss, held, _⟩ | ⟨x, id, hit, held, ax, hi, eq⟩
  · exact ⟨x, o.store, win, (probe.trans miss).mono (by decide), passKeptV5 here (fun j hj => held j (by intro e; apply hj; simp_all))⟩
  · have current := passKeptV5 here held
    let candidate : Candidate ids := ⟨i, id, inside, hi, eq.symm⟩
    have room := r.score x o.store id current.regs current.frame hi ax
    have sep := Apart.of_space' current.frame.space r.scoreApart
    obtain ⟨w, score, next, _, ctrl, keep, fr'⟩ := scoreWinner s current.candidate candidate
      (by rw [ax, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)])
      (by rw [current.cursor, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]) room (current.regs.sp ▸ sep)
    have tail := StepsLe.blockAt (F := ir Img.place_encode) encodeFn score (by decide : max 1 (counts 12).length ≤ 10)
    have wr : KeptBytes o.store (scoreStore (scoreChoice x o.store) x o.store) g.scoreWrites := by
      change KeptBytes _ _ [(g.sp + 4, 4), (g.sp + 8, 4)]
      rw [← current.regs.sp]; exact fr'
    have subScore : g.scoreWrites ⊆ g.passWrites := fun _ hx => List.mem_append_right _ hx
    have after : g.RegsAt w := by
      apply current.regs.kept
      all_goals first | exact congrArg (Value.get 64) (keep.get _ (by decide) (by decide))
                      | exact ctrl | exact keep.get 22 (by decide) (by decide)
    exact ⟨w, _, _, (probe.trans hit).trans tail, after, r.extend current.frame wr (fun _ hx => pass (subScore hx)),
      r.stored current.frame wr subScore current.stored cap, next,
      (congrArg (Value.get 64) (keep.get 15 (by decide) (by decide))).trans current.cursor⟩

theorem scanPass {g ids} (r : MergeRoom g) (s : Frames) (remaining : Nat) {win i v m}
    (old : PassAt g ids win i v m) (valid : Sequence ids) (cap : ids.length ≤ 1152)
    (end_ : i + remaining + 1 = ids.length) :
    ∃ w k winner, StepsLe Img.image (38610 * remaining)
        (if remaining = 0 then block 14 b14 v m s else block 8 b8 v m s) (block 14 b14 w k s) ∧
      PassAt g ids winner (ids.length - 1) w k := by
  induction remaining generalizing win i v m with
  | zero =>
    have last : ids.length - 1 = i := by omega
    exact ⟨v, m, win, StepsLe.refl _ _, last ▸ old⟩
  | succ n ih =>
    have inside : i + 1 < ids.length := by omega
    obtain ⟨x, m', pick, test, here⟩ := testPair r s old valid cap inside
    have len : ids.length - 1 + 1 = ids.length := by omega
    have count : memLoad m' (word x 14) 32 = BitVec.ofNat 32 (ids.length - 1 + 1) := by rw [here.regs.num, len, here.stored.number]
    have rd : Readable m' (word x 14) 4 := here.regs.num ▸ here.frame.readable r.count
    obtain ⟨y, step, cursor, held⟩ := advanceScan s rd count here.cursor (by omega) (by omega)
    have regs := here.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all))
    have bx : word y 3 = word x 3 := congrArg (Value.get 64) (held.get 3 (by decide) (by decide))
    have sp : word y 4 = word x 4 := congrArg (Value.get 64) (held.get 4 (by decide) (by decide))
    have next : PassAt g ids pick (i + 1) y m' :=
      ⟨regs, here.frame, here.stored, ⟨bx ▸ here.candidate.pos, sp ▸ here.candidate.id⟩, cursor⟩
    obtain ⟨w, k, result, path, after⟩ := ih next (by omega)
    have check := StepsLe.blockAt (F := ir Img.place_encode) encodeFn step (by decide : max 1 (counts 13).length ≤ 5)
    by_cases done_ : n = 0
    · simp only [done_, ↓reduceIte] at path
      simp only [show ¬i + 1 < ids.length - 1 by omega, ↓reduceIte] at check
      exact ⟨w, k, result, ((test.trans check).trans path).mono (by omega), after⟩
    · simp only [done_, ↓reduceIte] at path
      simp only [show i + 1 < ids.length - 1 by omega, ↓reduceIte] at check
      exact ⟨w, k, result, ((test.trans check).trans path).mono (by omega), after⟩

theorem fullScan {g ids v m} (r : MergeRoom g) (s : Frames) (regs : g.RegsAt v)
    (frame : KeptBytes g.seed m g.mergeWrites) (stored : Stored m g.array g.num ids)
    (valid : Sequence ids) (cap : ids.length ≤ 1152) :
    ∃ w k winner, StepsLe Img.image (6 + 38610 * (ids.length - 1))
        (block 7 b7 v m s) (block 14 b14 w k s) ∧ PassAt g ids winner (ids.length - 1) w k := by
  obtain ⟨x, step, index, pos, held, wr⟩ := resetScan v m s (frame.readable r.rom)
    (regs.sp ▸ frame.writable r.idWrite) (regs.sp ▸ frame.writable r.scoreWrite)
  let k := startScores m (word v 4)
  have xregs : g.RegsAt x := by
    apply regs.kept
    all_goals first | exact congrArg (Value.get 64) (held.get _ (by decide) (by decide))
                    | apply savedControls_of_eq <;> first | exact congrArg (Value.get 64) (held.get _ (by decide) (by decide))
                                                          | exact congrArg (fun y : Value => mxcsrControlBits (y.get 32)) (held.get 39 (by decide) (by decide))
                    | exact held.get 22 (by decide) (by decide)
  have writes : KeptBytes m k g.scoreWrites := by change KeptBytes m k [(g.sp + 4, 4), (g.sp + 8, 4)]; rw [← regs.sp]; exact wr
  have score : g.scoreWrites ⊆ g.passWrites := fun _ hx => List.mem_append_right _ hx
  have all_ : g.passWrites ⊆ g.mergeWrites := fun _ hx => List.mem_append_left _ hx
  have num : memLoad k (g.sp + 4) 32 = 0xffffffff := by
    have first := KeptBytes.store m (g.sp + 4) (0xffffffff#32)
    have second := KeptBytes.store (memStore m (g.sp + 4) (0xffffffff#32)) (g.sp + 8) (initialScore m)
    unfold k startScores; rw [regs.sp]
    exact (second.load r.id.1 (fun x hx => List.mem_singleton.mp hx ▸ Apart.of_space' (first.space.trans frame.space) r.scoreApart)).trans
      (memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ (frame.writable r.idWrite))
  have at0 : PassAt g ids none 0 x k := ⟨xregs, r.extend frame writes (fun _ hx => all_ (score hx)),
    r.stored frame writes score stored cap, ⟨pos, xregs.sp ▸ num⟩, index⟩
  have two := valid.min
  obtain ⟨w, k', result, path, after⟩ := scanPass r s (ids.length - 1) at0 valid cap (by omega)
  simp only [show ids.length - 1 ≠ 0 by omega, ↓reduceIte] at path
  exact ⟨w, k', result, (StepsLe.blockAt (F := ir Img.place_encode) encodeFn step (by decide : max 1 (counts 7).length ≤ 6)).trans path, after⟩

structure MergeArea (g : InputLayout) : Prop where
  scan : MergeRoom g
  array : Writable Img.image.code g.seed g.array 4608
  count : Writable Img.image.code g.seed g.num 4
  separate : Apart g.seed g.num 4 g.array 4608
  injective : AllInjective g.seed

theorem mergePass {g v m ids} (s : Frames) (r : MergeArea g) (old : MergeState g ids v m) :
    (∃ w k, StepsLe Img.image passLimit (block 7 b7 v m s) (block 19 b19 w k s) ∧ MergeState g ids w k ∧
      WinnerAt (ids := ids) none w k) ∨
    (∃ w k, ∃ c : Candidate ids, StepsLe Img.image passLimit (block 7 b7 v m s) (block 7 b7 w k s) ∧
      MergeState g c.replace w k ∧ c.replace.length + 1 = ids.length) := by
  obtain ⟨x, k, win, scan, here⟩ := fullScan r.scan s old.regs old.frame old.stored old.valid old.cap
  obtain ⟨y, branch, held⟩ := winnerBranch s win here.candidate old.cap
  have next := StepsLe.blockAt (F := ir Img.place_encode) encodeFn branch (by decide : max 1 (counts 14).length ≤ 2)
  have regs := here.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all))
  have bx : word y 3 = word x 3 := congrArg (Value.get 64) (held.get 3 (by decide) (by decide))
  have sp : word y 4 = word x 4 := congrArg (Value.get 64) (held.get 4 (by decide) (by decide))
  have candidate : WinnerAt win y k := ⟨bx ▸ here.candidate.pos, sp ▸ here.candidate.id⟩
  have cap := old.cap
  cases win with
  | none =>
    exact .inl ⟨y, k, (scan.trans next).mono (by unfold passLimit; omega),
      ⟨regs, here.frame, here.stored, old.valid, cap⟩, candidate⟩
  | some c =>
    have area : ReplaceArea k g.array g.num ids.length :=
      ⟨⟨here.stored.read, here.frame.writable r.array, here.frame.readable r.scan.count,
        Apart.of_space' here.frame.space r.separate, here.stored.number, cap⟩,
        here.frame.writable r.count, r.injective.of_space here.frame.space⟩
    obtain ⟨w, body, kept, out, seq, len, wr⟩ := replaceRun s area c candidate (regs.sp ▸ here.frame.readable r.scan.id)
      regs.array regs.num here.stored old.valid
    have regs' : g.RegsAt w := by
      apply regs.kept
      all_goals first | exact congrArg (Value.get 64) (kept.get _ (by decide) (by decide))
                      | apply savedControls_of_eq <;> first | exact congrArg (Value.get 64) (kept.get _ (by decide) (by decide))
                                                            | exact congrArg (fun z : Value => mxcsrControlBits (z.get 32)) (kept.get 39 (by decide) (by decide))
                      | exact kept.get 22 (by decide) (by decide)
    have frame := r.scan.extend here.frame wr (fun _ hx => List.mem_append_right g.passWrites hx)
    exact .inr ⟨w, _, c, ((scan.trans next).trans body).mono (by unfold passLimit; omega),
      ⟨regs', frame, out, seq, by omega⟩, len⟩

theorem mergeLoop {g} (s : Frames) (r : MergeArea g) (fuel : Nat) {ids v m}
    (old : MergeState g ids v m) (bound : ids.length ≤ fuel) :
    ∃ w k out, StepsLe Img.image (44500000 * fuel) (block 7 b7 v m s) (block 19 b19 w k s) ∧
      MergeState g out w k ∧ out.length ≤ ids.length ∧ WinnerAt (ids := out) none w k := by
  induction fuel generalizing ids v m with
  | zero => have := old.valid.min; omega
  | succ n ih =>
    rcases mergePass s r old with ⟨w, k, step, fin, miss⟩ | ⟨x, m', c, step, after, len⟩
    · exact ⟨w, k, ids, step.mono (by unfold passLimit; omega), fin, Nat.le_refl _, miss⟩
    · obtain ⟨w, k, out, path, fin, le, miss⟩ := ih after (by omega)
      exact ⟨w, k, out, (step.trans path).mono (by unfold passLimit; omega), fin, by omega, miss⟩

theorem mergeToRelease {g ids v m} (s : Frames) (r : MergeArea g) (old : MergeState g ids v m)
    (eos : ∀ k, KeptBytes g.seed k g.mergeWrites → Readable k (g.sp + 12) 1 ∧ memLoad k (g.sp + 12) 8 = 0) :
    ∃ w k out, StepsLe Img.image (6 + 44500000 * ids.length) (block 5 b5 v m s) (block 21 b21 w k s) ∧
      MergeState g out w k ∧ out.length ≤ ids.length := by
  obtain ⟨x, entry, _, held⟩ := enterScan s (old.regs.num ▸ old.frame.readable r.scan.count)
    (old.regs.num ▸ old.stored.number) old.valid.min old.cap
  have regs := old.regs.pure (fun j hj => held j (by intro e; apply hj; simp_all))
  obtain ⟨y, k, out, body, fin, len, _⟩ := mergeLoop s r ids.length { old with regs := regs } (Nat.le_refl _)
  obtain ⟨rd, zero⟩ := eos k fin.frame
  obtain ⟨w, step, keep⟩ := noEos (v := y) s (fin.regs.sp ▸ rd) (fin.regs.sp ▸ zero)
  have end_ := StepsLe.blockAt (F := ir Img.place_encode) encodeFn step (by decide : max 1 (counts 19).length ≤ 2)
  exact ⟨w, k, out, ((entry.trans body).trans end_).mono (by omega),
    { fin with regs := fin.regs.pure (fun j hj => keep j (by intro e; apply hj; simp_all)) }, len⟩

theorem body {g v m b bs ids} (s : Frames) (input : InputRoom g) (merge : MergeArea g)
    (old : InputState g v m (b :: bs) ids)
    (eos : ∀ k, KeptBytes g.seed k g.mergeWrites → Readable k (g.sp + 12) 1 ∧ memLoad k (g.sp + 12) 8 = 0) :
    ∃ w k out, StepsLe Img.image (1109 * 1152 + (6 + 44500000 * 1152)) (block 33 b33 v m s) (block 21 b21 w k s) ∧
      MergeState g out w k ∧ out.length ≤ ids.length + (b :: bs).length ∧
      2 ≤ (memLoad k g.num 32).toNat ∧ (memLoad k g.num 32).toNat ≤ 1152 ∧
      Llama2c.ChatLoop.Assistant.Tokens k g.array (memLoad k g.num 32).toNat := by
  obtain ⟨x, n, seed, read, done_, size⟩ := inputLoop input s (b :: bs).length old (Nat.le_refl _)
  have broad := merge.scan.extend (KeptBytes.refl g.seed g.mergeWrites) done_.frame g.inputWritesWithin
  have seedCap : seed.length ≤ 1152 := by simpa using done_.cap
  have start : MergeState g seed x n := ⟨done_.regs, broad, done_.stored, done_.valid, seedCap⟩
  obtain ⟨w, k, out, path, fin, le⟩ := mergeToRelease s merge start eos
  have cap := old.cap
  exact ⟨w, k, out, (read.trans path).mono (by omega), fin, Nat.le_trans le size,
    fin.stored.chat fin.valid fin.cap⟩

end ProvableZdr.Llama2c.BuildTokenizer.Encode
