import ProvableZdr.Gate.Proof.Files.ModelMonitor

/-! # The file handler and the accounted bytes

`fileStep` is the only handler that feeds a successful file result. Its outcomes on the
bytes accounted for inode 7: they are kept, the creating open resets them to none, or a
PID 1 write at their end appends the checked buffer. -/

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open ProvableZdr.Gate.Contracts.Attempt (feed_def fileStep_def)
open ProvableZdr.Gate.Contracts.Reply (Cls cls Pushed feed_eff)
open ProvableZdr.Gate.Proof (packed_list)

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

/-! ## Bytes -/

theorem bytes_length (b : ByteArray) : b.toList.length = b.size := by
  rw [packed_list, Array.length_toList]; rfl

theorem extract_bytes (b : ByteArray) (i k : Nat) :
    (b.extract i (i + k)).toList = (b.toList.drop i).take k := by
  rw [packed_list, packed_list, ByteArray.data_extract, Array.toList_extract,
    List.extract_eq_drop_take]
  simp

/-- The handler's test of the model target. -/
theorem target_model {t : OpenTarget} (h : ¬(t != OpenTarget.file 7) = true) : t = .file 7 := by
  have eq : (t == OpenTarget.file 7) = true := by simpa [bne] using h
  cases t with
  | file id =>
    have : (id == 7) = true := eq
    rw [beq_iff_eq.mp this]
  | _ => nomatch eq

/-- The last `writeModel` action carries the last written chunk. -/
theorem chunks_back {s : Session} {i : Nat} {expected : ByteArray} {fin : Bool}
    (back : s.actions.back? = some (.writeModel i expected fin)) :
    ∃ init, writtenChunks s = init ++ [expected] := by
  unfold writtenChunks
  have last : s.actions.toList.getLast? = some (.writeModel i expected fin) := by
    rw [← back]; simp
  obtain ⟨l, eq⟩ := List.getLast?_eq_some_iff.mp last
  rw [eq, List.filterMap_append]
  exact ⟨_, rfl⟩

/-! ## Accounting facts at the ends -/

theorem Acct.of_late {m : Monitor} (late : stage m.session = .loaded ∨ stage m.session = .done) :
    Acct m :=
  ⟨fun p => by (rcases late with l | l <;> rw [l] at p <;> cases p),
   fun j p => by (rcases late with l | l <;> rw [l] at p <;> cases p),
   fun j p => by (rcases late with l | l <;> rw [l] at p <;> cases p)⟩

theorem not_tracked_done {m : Monitor} (done : stage m.session = .done) :
    ¬Tracked (cls m.session.phase) := by
  intro t
  rcases (tracked_iff _).mp t with ⟨j, p⟩ | ⟨j, p⟩ | p <;> (change stage m.session = _ at p) <;>
    rw [done] at p <;> cases p

/-- Resetting the file count keeps the accounting facts. -/
theorem Acct.reset {a b : Monitor} (acct : Acct a) (session : b.session = a.session)
    (attempts : b.attempts.size = a.attempts.size) (fileBytes : b.fileBytes = 0) : Acct b := by
  refine ⟨fun p => ?_, fun j p => ?_, fun j p => ?_⟩
  · rw [session] at p ⊢; rw [attempts]; exact acct.pre p
  · rw [session] at p ⊢; rw [attempts]
    exact ⟨(acct.weights j p).1, fileBytes, (acct.weights j p).2.2⟩
  · rw [session] at p ⊢; rw [attempts]
    obtain ⟨init, last, split, len, size, _, noAtt⟩ := acct.writing j p
    exact ⟨init, last, split, len, size, by rw [fileBytes]; exact Nat.zero_le _, noAtt⟩

private theorem pushed_size {b x : Monitor} {s : Session} (pushed : Pushed b s x)
    (early : stage s ≠ .loaded) : x.attempts.size = b.attempts.size := by
  rcases pushed with same | ⟨_, keys, starting⟩
  · exact same
  · exact absurd (by rw [stage, starting]; rfl) early

/-- After the creating open succeeds, nothing is accounted. -/
theorem acct_created {next x : Monitor} {kw keys} (acct : Acct next)
    (phase : next.session.phase = .creating kw keys)
    (sess : x.session = step next.session (.fileResult true)) (fb : x.fileBytes = 0)
    (pushed : Pushed next (step next.session (.fileResult true)) x) :
    Acct x ∧ (Tracked (cls x.session.phase) → stored x = []) := by
  have pre : stage next.session = .pre := by simp [stage, cls, Stage.of, phase]
  obtain ⟨noChunks, noAtt⟩ := acct.pre pre
  rw [← sess] at pushed
  rcases step_created phase with done | ⟨at0, chunks⟩ | ⟨plain, at0, chunks, plainSize⟩
  · rw [← sess] at done
    exact ⟨Acct.of_late (.inr done), fun t => (not_tracked_done done t).elim⟩
  · rw [← sess] at at0 chunks
    have size := (pushed_size pushed (by rw [at0]; intro h; cases h)).trans noAtt
    refine ⟨⟨fun p => ?_, fun j p => ?_, fun j p => ?_⟩, fun _ => ?_⟩
    · rw [at0] at p; cases p
    · rw [at0] at p; cases p
      rw [chunks, noChunks]; exact ⟨by simp, fb, size⟩
    · rw [at0] at p; cases p
    · rw [stored_eq, at0, chunks, noChunks]; rfl
  · rw [← sess] at at0 chunks
    have size := (pushed_size pushed (by rw [at0]; intro h; cases h)).trans noAtt
    refine ⟨⟨fun p => ?_, fun j p => ?_, fun j p => ?_⟩, fun _ => ?_⟩
    · rw [at0] at p; cases p
    · rw [at0] at p; cases p
    · rw [at0] at p; cases p
      exact ⟨[], plain, by rw [chunks, noChunks], by simp, plainSize,
        by rw [fb]; exact Nat.zero_le _, size⟩
    · rw [stored_eq, at0, chunks, noChunks, fb]; simp [storedOf]

/-- After a complete chunk that is not the last, every chunk so far is accounted. -/
theorem acct_written {next x : Monitor} {kw keys j} (acct : Acct next)
    (phase : next.session.phase = .writing kw keys j) (more : j + 1 < chunkCount)
    (sess : x.session = step next.session (.fileResult true)) (fb : x.fileBytes = 0)
    (pushed : Pushed next (step next.session (.fileResult true)) x) :
    Acct x ∧ (Tracked (cls x.session.phase) →
      stored x = (writtenChunks next.session).flatMap (·.toList)) := by
  have wr : stage next.session = .writing j := by simp [stage, cls, Stage.of, phase]
  obtain ⟨init, last, split, len, lastSize, _, noAtt⟩ := acct.writing j wr
  have cs : chunkSize j = chunkSize 0 := by
    have : ¬ j + 1 = chunkCount := by omega
    simp [chunkSize, chunkCount] at this ⊢
    omega
  have total : ((writtenChunks next.session).flatMap (·.toList)).length = (j+1) * chunkSize 0 := by
    rw [split, List.flatMap_append, List.length_append, len, Nat.add_mul, Nat.one_mul]
    simp [bytes_length, lastSize, cs]
  rw [← sess] at pushed
  rcases step_written phase more with done | ⟨at0, chunks⟩ | ⟨plain, at0, chunks, plainSize⟩
  · rw [← sess] at done
    exact ⟨Acct.of_late (.inr done), fun t => (not_tracked_done done t).elim⟩
  · rw [← sess] at at0 chunks
    have size := (pushed_size pushed (by rw [at0]; intro h; cases h)).trans noAtt
    refine ⟨⟨fun p => ?_, fun i p => ?_, fun i p => ?_⟩, fun _ => ?_⟩
    · rw [at0] at p; cases p
    · rw [at0] at p; cases p
      rw [chunks]; exact ⟨total, fb, size⟩
    · rw [at0] at p; cases p
    · rw [stored_eq, at0, chunks]; rfl
  · rw [← sess] at at0 chunks
    have size := (pushed_size pushed (by rw [at0]; intro h; cases h)).trans noAtt
    refine ⟨⟨fun p => ?_, fun i p => ?_, fun i p => ?_⟩, fun _ => ?_⟩
    · rw [at0] at p; cases p
    · rw [at0] at p; cases p
    · rw [at0] at p; cases p
      exact ⟨_, plain, chunks, total, plainSize, by rw [fb]; exact Nat.zero_le _, size⟩
    · rw [stored_eq, at0, chunks, fb]; simp [storedOf]

/-- After the close of the last chunk, every chunk is accounted. -/
theorem acct_closed {next x : Monitor} {kw keys j} (phase : next.session.phase = .writing kw keys j)
    (last : ¬ j + 1 < chunkCount) (sess : x.session = step next.session (.fileResult true)) :
    Acct x ∧ (Tracked (cls x.session.phase) →
      stored x = (writtenChunks next.session).flatMap (·.toList)) := by
  rcases step_closed phase last with done | ⟨loaded, chunks⟩
  · rw [← sess] at done
    exact ⟨Acct.of_late (.inr done), fun t => (not_tracked_done done t).elim⟩
  · rw [← sess] at loaded chunks
    exact ⟨Acct.of_late (.inl loaded), fun _ => by rw [stored_eq, loaded, chunks]; rfl⟩

/-- The accounted bytes while chunk `j` is being written. -/
theorem stored_writing {next : Monitor} {kw keys j} (acct : Acct next)
    (phase : next.session.phase = .writing kw keys j) :
    ∃ init last, writtenChunks next.session = init ++ [last] ∧
      (init.flatMap (·.toList)).length = j * chunkSize 0 ∧ last.size = chunkSize j ∧
      next.fileBytes ≤ last.size ∧ next.attempts.size = 0 ∧
      stage next.session = .writing j ∧
      stored next = init.flatMap (·.toList) ++ last.toList.take next.fileBytes ∧
      (stored next).length = j * chunkSize 0 + next.fileBytes := by
  have wr : stage next.session = .writing j := by simp [stage, cls, Stage.of, phase]
  obtain ⟨init, last, split, len, lastSize, le, noAtt⟩ := acct.writing j wr
  have eq : stored next = init.flatMap (·.toList) ++ last.toList.take next.fileBytes := by
    rw [stored_eq, wr, split]; simp [storedOf]
  refine ⟨init, last, split, len, lastSize, le, noAtt, wr, eq, ?_⟩
  rw [eq, List.length_append, len, List.length_take, bytes_length]
  omega

/-! ## The file handler -/

/-- What the file handler does to the accounted bytes: it keeps them (and then a write to
inode 7 while a chunk is being written was interrupted), or it is the creating open, or it is
a PID 1 write at their end that appends the checked buffer. -/
def FileOut (next : Monitor) (e : Edge) (c : Call) (n : Int) (x : Monitor) : Prop :=
  (Tracked (cls next.session.phase) ∧ stored x = stored next ∧
    (c.nr = 1 → ∀ f, e.callFile c = some f → f.target = .file 7 →
      ∀ kw keys j, next.session.phase = .writing kw keys j → n = -4)) ∨
  (c.nr = 2 ∧ 0 ≤ n ∧ memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0) ∧
    c.args.arg2 = 0x800c1 ∧ c.args.arg3 = 0o444 ∧ stored x = []) ∨
  (Tracked (cls next.session.phase) ∧ ∃ f bytes, c.nr = 1 ∧ e.callFile c = some f ∧
    f.target = .file 7 ∧ 0 < n ∧ f.offset = (stored next).length ∧
    memory e.before pid1 c.args.arg2.toNat n.toNat = some bytes ∧
    stored x = stored next ++ bytes.toList)

/-- The handler's result: the accounting facts, and in a tracked phase one of the outcomes. -/
def Res (next : Monitor) (e : Edge) (c : Call) (n : Int) (x : Monitor) : Prop :=
  Acct x ∧ (Tracked (cls x.session.phase) → FileOut next e c n x)

theorem res_keep {next : Monitor} {e : Edge} {c : Call} {n : Int} (acct : Acct next)
    (quiet : c.nr = 1 → ∀ f, e.callFile c = some f → f.target = .file 7 →
      ∀ kw keys j, next.session.phase = .writing kw keys j → n = -4) : Res next e c n next :=
  ⟨acct, fun t => .inl ⟨t, rfl, quiet⟩⟩

private theorem feed_facts {next b' : Monitor} (input : Input) (session : b'.session = next.session)
    (attempts : b'.attempts.size = next.attempts.size) :
    (Feed b' input).session = step next.session input ∧
      Pushed next (step next.session input) (Feed b' input) ∧
      (Feed b' input).fileBytes = b'.fileBytes := by
  obtain ⟨sess, pushed⟩ := feed_eff b' input
  rw [session] at sess pushed
  refine ⟨sess, ?_, feed_fileBytes b' input⟩
  unfold Pushed at pushed ⊢
  rw [attempts] at pushed
  exact pushed

theorem res_created {next b' : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys} (acct : Acct next)
    (phase : next.session.phase = .creating kw keys) (session : b'.session = next.session)
    (attempts : b'.attempts.size = next.attempts.size) (fileBytes : b'.fileBytes = 0)
    (nr : c.nr = 2) (pos : 0 ≤ n)
    (name : memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0))
    (flags : c.args.arg2 = 0x800c1) (mode : c.args.arg3 = 0o444) :
    Res next e c n (Feed b' (.fileResult true)) := by
  obtain ⟨sess, pushed, fb⟩ := feed_facts (.fileResult true) session attempts
  obtain ⟨ax, sx⟩ := acct_created acct phase sess (fb.trans fileBytes) pushed
  exact ⟨ax, fun t => .inr (.inl ⟨nr, pos, name, flags, mode, sx t⟩)⟩

theorem res_untracked {next b' : Monitor} {e : Edge} {c : Call} {n : Int} {input : Input}
    (acct : Acct next) (session : b'.session = next.session)
    (attempts : b'.attempts.size = next.attempts.size) (fileBytes : b'.fileBytes = 0)
    (generic : input ≠ .fileResult true) (untracked : ¬Tracked (cls next.session.phase))
    (valid : (Feed b' input).valid = true) : Res next e c n (Feed b' input) := by
  have acctB := acct.reset session attempts fileBytes
  have gen : Gen b' (Feed b' input) := (Gen.refl b').eff (Eff.feed rfl rfl rfl id input generic)
  obtain ⟨ax, tx⟩ := stored_gen acctB gen valid
  exact ⟨ax, fun t => absurd (session ▸ (tx t).1) untracked⟩

theorem res_failed {next b' : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys j}
    (phase : next.session.phase = .writing kw keys j) (session : b'.session = next.session) :
    Res next e c n (Feed b' (.fileResult false)) := by
  have sess := (feed_eff b' (.fileResult false)).1
  rw [session] at sess
  have done : stage (Feed b' (.fileResult false)).session = .done := by
    rw [sess]; exact step_failed phase
  exact ⟨Acct.of_late (.inr done), fun t => (not_tracked_done done t).elim⟩

theorem res_closed {next b' : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys j} (acct : Acct next)
    (phase : next.session.phase = .writing kw keys j) (session : b'.session = next.session)
    (nr : c.nr = 3) (lastChunk : j + 1 = chunkCount) (full : next.fileBytes = chunkSize j) :
    Res next e c n (Feed b' (.fileResult true)) := by
  have sess := (feed_eff b' (.fileResult true)).1
  rw [session] at sess
  obtain ⟨ax, sx⟩ := acct_closed phase (by omega) sess
  obtain ⟨init, last, chunks, len, lastSize, le, noAtt, wr, storedNext, _⟩ := stored_writing acct phase
  refine ⟨ax, fun t => .inl ⟨by rw [phase]; trivial, ?_, fun one => absurd (nr.symm.trans one) (by decide)⟩⟩
  rw [sx t, storedNext, chunks, full, ← lastSize, List.flatMap_append,
    List.take_of_length_le (by rw [bytes_length]; exact Nat.le_refl _)]
  simp

/-- The chunk being written is the one the session asked for last. -/
private theorem writing_expected {next : Monitor} {kw keys j} (acct : Acct next)
    (phase : next.session.phase = .writing kw keys j) {i : Nat} {expected : ByteArray} {fin : Bool}
    (back : next.session.actions.back? = some (.writeModel i expected fin)) :
    ∃ init, writtenChunks next.session = init ++ [expected] ∧
      (init.flatMap (·.toList)).length = j * chunkSize 0 ∧ expected.size = chunkSize j ∧
      next.fileBytes ≤ expected.size ∧ next.attempts.size = 0 ∧
      stage next.session = .writing j ∧
      stored next = init.flatMap (·.toList) ++ expected.toList.take next.fileBytes ∧
      (stored next).length = j * chunkSize 0 + next.fileBytes := by
  obtain ⟨init, last, chunks, rest⟩ := stored_writing acct phase
  obtain ⟨init', eq⟩ := chunks_back back
  obtain ⟨rfl, one⟩ := List.append_inj' (chunks.symm.trans eq) rfl
  cases one
  exact ⟨init, chunks, rest⟩

theorem res_partial {next x : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys j} {f : OpenFile}
    {i : Nat} {expected : ByteArray} {fin : Bool} (acct : Acct next)
    (phase : next.session.phase = .writing kw keys j)
    (back : next.session.actions.back? = some (.writeModel i expected fin))
    (session : x.session = next.session) (attempts : x.attempts.size = next.attempts.size)
    (fileBytes : x.fileBytes = next.fileBytes + n.toNat)
    (nr : c.nr = 1) (file : e.callFile c = some f) (target : f.target = .file 7) (pos : 0 < n)
    (fits : next.fileBytes + n.toNat ≤ expected.size)
    (offset : f.offset = j * chunkSize 0 + next.fileBytes)
    (buffer : memory e.before pid1 c.args.arg2.toNat n.toNat =
      some (expected.extract next.fileBytes (next.fileBytes + n.toNat))) :
    Res next e c n x := by
  obtain ⟨init, chunks, len, size, le, noAtt, wr, storedNext, storedLen⟩ :=
    writing_expected acct phase back
  have wrx : stage x.session = .writing j := by rw [session]; exact wr
  refine ⟨⟨fun p => ?_, fun k p => ?_, fun k p => ?_⟩, fun _ => .inr (.inr ⟨by rw [phase]; trivial,
    f, _, nr, file, target, pos, offset.trans storedLen.symm, buffer, ?_⟩)⟩
  · rw [wrx] at p; cases p
  · rw [wrx] at p; cases p
  · rw [wrx] at p; cases p
    exact ⟨init, expected, by rw [session]; exact chunks, len, size, by rw [fileBytes]; exact fits,
      attempts.trans noAtt⟩
  · rw [stored_eq, session, wr, chunks, fileBytes, storedNext, extract_bytes]
    simp [storedOf, List.take_add]

theorem res_complete {next b' : Monitor} {e : Edge} {c : Call} {n : Int} {kw keys j} {f : OpenFile}
    {i : Nat} {expected : ByteArray} {fin : Bool} (acct : Acct next)
    (phase : next.session.phase = .writing kw keys j)
    (back : next.session.actions.back? = some (.writeModel i expected fin))
    (session : b'.session = next.session) (attempts : b'.attempts.size = next.attempts.size)
    (fileBytes : b'.fileBytes = 0) (more : j + 1 < chunkCount)
    (stop : next.fileBytes + n.toNat = expected.size)
    (nr : c.nr = 1) (file : e.callFile c = some f) (target : f.target = .file 7) (pos : 0 < n)
    (offset : f.offset = j * chunkSize 0 + next.fileBytes)
    (buffer : memory e.before pid1 c.args.arg2.toNat n.toNat =
      some (expected.extract next.fileBytes (next.fileBytes + n.toNat))) :
    Res next e c n (Feed b' (.fileResult true)) := by
  obtain ⟨init, chunks, len, size, le, noAtt, wr, storedNext, storedLen⟩ :=
    writing_expected acct phase back
  obtain ⟨sess, pushed, fb⟩ := feed_facts (.fileResult true) session attempts
  obtain ⟨ax, sx⟩ := acct_written acct phase more sess (fb.trans fileBytes) pushed
  refine ⟨ax, fun t => .inr (.inr ⟨by rw [phase]; trivial, f, _, nr, file, target, pos,
    offset.trans storedLen.symm, buffer, ?_⟩)⟩
  rw [sx t, storedNext, chunks, extract_bytes, List.flatMap_append, List.append_assoc,
    ← List.take_add, stop, List.take_of_length_le (by rw [bytes_length]; exact Nat.le_refl _)]
  simp

set_option maxHeartbeats 1600000 in
/-- The outcomes of the file handler on a monitor with the accounting facts. -/
theorem fileStep_stored {next : Monitor} {e : Edge} {c : Call} {n : Int} (acct : Acct next)
    (valid : (FileStep next e c n).valid = true) : Res next e c n (FileStep next e c n) := by
  revert valid
  rw [fileStep_def]
  dsimp only [Id.run, pure]
  split
  · rename_i kw keys phase
    have untracked : ¬Tracked (cls next.session.phase) := by rw [phase]; exact id
    split
    · intro _
      exact res_keep acct (fun _ _ _ _ _ _ _ ph => by rw [phase] at ph; cases ph)
    · rename_i nr
      have two : c.nr = 2 := by simpa using nr
      intro valid
      by_cases pos : 0 ≤ n
      · have inp : decide (n ≥ 0) = true := decide_eq_true pos
        simp only [inp] at valid ⊢
        have v0 := feed_valid _ _ valid
        simp only [Bool.and_eq_true, beq_iff_eq] at v0
        obtain ⟨_, ⟨name, flags⟩, mode⟩ := v0
        exact res_created acct phase rfl rfl rfl two pos name flags mode
      · have inp : decide (n ≥ 0) = false := decide_eq_false pos
        simp only [inp] at valid ⊢
        exact res_untracked acct rfl rfl rfl (by intro h; cases h) untracked valid
  · rename_i kw keys j phase
    split
    · rename_i f file
      split
      · rename_i other
        intro _
        exact res_keep acct (fun _ g file' target _ _ _ _ => by
          rw [file] at file'; cases file'; rw [target] at other; exact absurd other (by decide))
      · rename_i isModel
        have target : f.target = .file 7 := target_model isModel
        split
        · rename_i close
          simp only [Bool.and_eq_true, beq_iff_eq] at close
          obtain ⟨⟨nr, lastChunk⟩, full⟩ := close
          intro valid
          by_cases zero : n = 0
          · have inp : (n == 0) = true := by simpa using zero
            simp only [inp] at valid ⊢
            exact res_closed acct phase rfl nr lastChunk full
          · have inp : (n == 0) = false := by simpa using zero
            simp only [inp] at valid ⊢
            exact res_failed phase rfl
        · split
          · rename_i quiet
            intro _
            exact res_keep acct (fun one _ _ _ _ _ _ _ => by simpa [one] using quiet)
          · rename_i loud
            have loud' : c.nr = 1 ∧ n ≠ -4 := by simpa using loud
            split
            · intro v; exact Bool.noConfusion v
            · split
              · intro _; exact res_failed phase rfl
              · rename_i nonneg
                split
                · intro v; exact Bool.noConfusion v
                · rename_i nonzero
                  have pos : 0 < n := by
                    have : n ≠ 0 := by simpa using nonzero
                    omega
                  split
                  · rename_i i expected fin back
                    split
                    · rename_i complete
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at complete
                      intro valid
                      have v0 := feed_valid _ _ valid
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at v0
                      obtain ⟨_, ⟨fits, offset⟩, buffer⟩ := v0
                      exact res_complete acct phase back rfl rfl rfl complete.2 complete.1 loud'.1 file
                        target pos offset buffer
                    · intro valid
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
                      obtain ⟨_, ⟨fits, offset⟩, buffer⟩ := valid
                      exact res_partial acct phase back rfl rfl rfl loud'.1 file target pos fits offset
                        buffer
                  · intro v; exact Bool.noConfusion v
    · rename_i noFile
      intro _
      exact res_keep acct (fun _ f file _ _ _ _ _ => (noFile f file).elim)
  · rename_i notCreating notWriting
    intro _
    exact res_keep acct (fun _ _ _ _ kw keys j ph => (notWriting kw keys j ph).elim)

end ProvableZdr.Gate.Proof.Files
