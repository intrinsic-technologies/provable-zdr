import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteSize
import ProvableZdr.Gate.Contracts.Reply.SessionMonitor
import ProvableZdr.Gate.Contracts.Reply.MonitorWindow

/-! # Wholeness of inode 7 on an archived history

The monitor checks the OFD offset on every positive model write in the archive.
The size accounting identifies this offset with the source inode's length, even
when the last accepted write was short or the current write completes a chunk.
-/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Files
open ProvableZdr.Gate.Contracts.Reply (cls)
open ProvableZdr.Gate.Contracts.Attempt (fileStep_def)

namespace ModelFile
set_option quotPrecheck false
local notation "FileStep" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.fileStep

private theorem expected_size {a : Monitor} {kw keys j i bytes fin}
    (acct : Acct a) (phase : a.session.phase = .writing kw keys j)
    (wanted : a.session.actions.back? = some (.writeModel i bytes fin)) : bytes.size = chunkSize j := by
  obtain ⟨_, _, chunks, _, size, _⟩ := stored_writing acct phase
  obtain ⟨_, chunks'⟩ := chunks_back wanted
  obtain ⟨_, same⟩ := List.append_inj' (chunks.symm.trans chunks') rfl
  cases same
  exact size

private theorem checked_fileStep {a : Monitor} {kw keys j e c f n} (acct : Acct a)
    (phase : a.session.phase = .writing kw keys j) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7) (positive : 0 < n)
    (valid : (FileStep a e c n).valid = true) :
    f.offset = j * chunkSize 0 + a.fileBytes ∧ a.fileBytes + n.toNat ≤ chunkSize j := by
  have intr : n ≠ -4 := by omega
  rw [fileStep_def] at valid
  simp [phase, file, target, nr, intr, Int.not_lt.mpr (Int.le_of_lt positive),
    Int.ne_of_gt positive, Id.run, pure] at valid
  repeat' split at valid
  all_goals first
    | contradiction
    | exact Bool.noConfusion valid
    | (have ok := feed_valid _ _ valid
       simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
       exact ⟨ok.2.1.2, (expected_size acct phase ‹_›) ▸ ok.2.1.1⟩)
    | (simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
       exact ⟨valid.2.1.2, (expected_size acct phase ‹_›) ▸ valid.2.1.1⟩)

private theorem chunk_index {h : List Edge} {j}
    (st : stage (monAt installed h).session = .writing j ∨ stage (monAt installed h).session = .weights j) :
    j < chunkCount := by
  obtain ⟨⟨_, parse, _⟩, _⟩ := Contracts.Reply.monInv_all h
  change _ ∨ ∃ _, _ ∧ Contracts.Reply.Stage _ (cls (monAt installed h).session.phase) _ at parse
  rcases parse with done | ⟨cs, _, reached⟩
  · change cls (monAt installed h).session.phase = .done at done
    simp [stage, done, Stage.of] at st
  · cases tag : cls (monAt installed h).session.phase <;>
      simp only [stage, tag, Stage.of, reduceCtorEq, or_false, false_or, Stage.writing.injEq,
        Stage.weights.injEq] at st <;> try contradiction
    all_goals rw [tag] at reached; subst j
    · obtain ⟨_, _, _, _, index, _⟩ := reached; exact index
    · obtain ⟨_, _, _, index, _⟩ := reached; exact index

private theorem writing_index {h : List Edge} {next : Monitor} {kw keys j} (gen : Gen (monAt installed h) next)
    (ok : next.valid = true) (phase : next.session.phase = .writing kw keys j) : j < chunkCount := by
  have writing : stage next.session = .writing j := by simp [stage, phase, cls, Stage.of]
  rcases gen with bad | ⟨gs, _⟩
  · rw [ok] at bad; cases bad
  rcases gs with done | ⟨same, _⟩ | ⟨i, plain, old, newStage, _⟩
  · rw [writing] at done; cases done
  · exact chunk_index (.inl (same.symm.trans writing))
  · rw [writing] at newStage; cases newStage
    exact chunk_index (.inr old)

private theorem archived_offset {h : List Edge} {e : Edge} {c f n}
    (acct : Acct (monAt installed h)) (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7)
    (result : c.result = some n) (positive : 0 < n) (valid : (observe installed (monAt installed h) e).valid = true) :
    Tracked (cls (monAt installed h).session.phase) ∧ f.offset = (stored (monAt installed h)).length ∧
      f.offset + n.toNat ≤ weightsBytes := by
  obtain ⟨next, gen, out⟩ := observe_model_write installed (monAt installed h) e call pid nr file target result
  rcases out with bad | ⟨⟨kw, keys, j, phase⟩, eq | ⟨i, q, active, found, eq⟩⟩
  · rw [valid] at bad; cases bad
  · rw [eq] at valid
    obtain ⟨acctNext, back⟩ := stored_gen acct gen (ModelAccounting.fileStep_valid _ _ _ _ valid)
    obtain ⟨tracked, same⟩ := back (by rw [phase]; trivial)
    obtain ⟨_, _, _, _, _, _, _, _, _, size⟩ := stored_writing acctNext phase
    rw [← same, size]
    obtain ⟨offset, fits⟩ := checked_fileStep acctNext phase nr file target positive valid
    have index := writing_index gen (ModelAccounting.fileStep_valid _ _ _ _ valid) phase
    exact ⟨tracked, offset, Receive.weights_write_end_bound index offset fits (Nat.le_refl _)⟩
  · rw [eq] at valid
    obtain ⟨acctNext, _⟩ := stored_gen acct gen ((requestStep_eff next q e c n).2.1 valid)
    obtain ⟨_, _, _, _, _, _, empty, _⟩ := stored_writing acctNext phase
    have idx := (Array.getElem?_eq_some_iff.mp found).1
    omega

private theorem archived_write_whole {h s w u es answers c f}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : (Edge.mk s (.reply answers) u es).callFile c = some f) (target : f.target = .file 7)
    (valid : (observe installed (monAt installed h) ⟨s, .reply answers, u, es⟩).valid = true)
    (whole : WholeFs s.external.fileSystem) : WholeFs u.external.fileSystem := by
  obtain ⟨v, k, last, result, _, same, effect, tree⟩ := write_out src.machine step call pid nr file target
  rcases effect with ⟨_, contents, _⟩ | ⟨space, n, sz, ps, _, pos, bound, rfl, row, _, contents, _⟩
  · exact whole.of_lookup (.inl (by rw [tree, contents, same]))
  · rw [weights_int_of_count bound] at result
    obtain ⟨acct, known⟩ := tracked_size inv src
    obtain ⟨tracked, offset, _⟩ := archived_offset acct call pid nr file target result (Int.natCast_pos.mpr pos) valid
    obtain ⟨pages, source⟩ := known tracked
    have sourceRow := row
    rw [same] at sourceRow
    cases Option.some.inj (sourceRow.symm.trans source)
    have wrote := writeFile_whole (bytes := (space.readPrefix k.backing .read c.args.arg2.toNat n).bytes)
      row (same ▸ whole) (Nat.le_refl _)
    rw [offset, ite_self] at contents
    exact wrote.of_lookup (.inl (by rw [tree, contents]))

/-- Every earlier model write fits the checkpoint, including the last write of a chunk. -/
theorem archived_write_bound {h s w e c f} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (before : e.before = s) (call : e.call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : e.callFile c = some f) (target : f.target = .file 7)
    (valid : (observe installed (monAt installed h) e).valid = true) : WeightsReplyBound e c := by
  intro g found pos atPos n positive _ result
  cases Option.some.inj (file.symm.trans found)
  obtain ⟨acct, known⟩ := tracked_size inv src
  obtain ⟨tracked, offset, fits⟩ := archived_offset acct call pid nr file target result
    (Int.natCast_pos.mpr positive) valid
  obtain ⟨pages, size⟩ := known tracked
  unfold writePosition? at atPos
  rw [before] at atPos
  have eqPos : pos = f.offset := by
    split at atPos
    · rw [size] at atPos
      exact (Option.some.inj atPos).symm.trans offset.symm
    · exact (Option.some.inj atPos).symm
  rw [eqPos]
  exact fits

/-- The sparse-page invariant at a source cut follows from earlier validated writes. -/
theorem weights_storage {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    WeightsStorage 222 s.external := by
  apply weights_storage_of_writers inv
  · intro before after ans es c mem call pid nr desc _
    let e := Edge.mk before (.reply ans) after es
    obtain ⟨pre, tail, split⟩ := List.append_of_mem mem
    have ix : h[pre.length]? = some e := by simp [split, e]
    obtain ⟨_, p⟩ := inv.prefix _ _ ix
    have take : h.take pre.length = pre := by rw [split, List.take_left]
    rw [take] at p
    have srcP := src.earlier split
    obtain ⟨f, file, target, fd⟩ := weights_reply_description call desc
    have valid := Contracts.Reply.valid_at ix inv.endpoint.monitor
    change (observe installed (monAt installed (h.take pre.length)) e).valid = true at valid
    rw [take] at valid
    refine ⟨archived_write_bound p srcP rfl call pid nr file target valid, ?_⟩
    intro r ran t found
    have current := (actor_of_call call).trans (congrArg some pid)
    have tables := write_tables_of_defaults p.endpoint.pid1Process p.endpoint.pid1Quiet current
      srcP.machine.defaultActions target fd ran
    exact p.endpoint.pid1Quiet.not_pending (by simpa only [KernelData.task?, tables] using found)
  · intro before after tid ans es mem writer
    obtain ⟨_, _, pinv, psrc, step⟩ := past_edge inv src mem
    exact pid1ModelResumes_holds pinv psrc step writer

end ModelFile

/-- The model file has a page for every index below its size at every valid prefix. -/
theorem modelFileWhole_holds {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ModelFileWhole s.external := by
  suffices guarded : (monAt installed h).valid = true → ModelFileWhole s.external from
    guarded inv.endpoint.monitor
  apply SourceFacts.carriedEdges (X := fun h s => (monAt installed h).valid = true → ModelFileWhole s.external) _ _ inv src
  · intro b s _ loaded _ sz pages row
    rw [(Files.boot_files loaded).1] at row; cases row
  · intro h s w d u es inv src ih step facts valid
    have whole : ModelFile.WholeFs s.external.fileSystem := ih inv.endpoint.monitor
    change ModelFile.WholeFs u.external.fileSystem
    have after : (observe installed (monAt installed h) ⟨s, d, u, es⟩).valid = true := by
      simpa only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil] using valid
    rcases facts.files.1 with unchanged | ⟨c, call, pid, which⟩
    · exact whole.of_lookup (.inl unchanged.1.symm)
    · cases d <;> try contradiction
      case reply ans =>
        rcases which with ⟨nr, flags, _⟩ | ⟨nr, f, file, target⟩
        · rcases List.mem_cons.mp flags with create | trunc
          · exact ModelFile.create_reply_whole inv src step call pid nr (BitVec.eq_of_toNat_eq create) whole
          · obtain ⟨_, frame, returned⟩ := ModelFile.truncate_reply_frame inv src step call pid nr
              (BitVec.eq_of_toNat_eq (List.mem_singleton.mp trunc))
            rw [returned.tree]; exact whole.of_lookup frame.model
        · exact ModelFile.archived_write_whole inv src step call pid nr file target after whole
      case resume tid ans =>
        exact whole.of_lookup (.inl (pid1ModelResumes_holds inv src step ⟨c, call, pid, which⟩).symm)

end ProvableZdr.Gate.Proof.Pid1Entries
