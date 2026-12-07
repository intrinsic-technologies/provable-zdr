import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelAccounting
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ModelWriteKernel
import ProvableZdr.Gate.Proof.Files.GoodCreatePresent
import ProvableZdr.Gate.Contracts.Receive.LoadMonitor

/-! # Inode 7's size at the source of a WEIGHTS write

The archive gives monitor validity and the file effect on every earlier edge. During
tracked phases the inode's known size is the length of the bytes the monitor has
accounted for. In particular, a short write advances both sizes by the admitted
count, independently of how many pages it allocates.
-/
namespace ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open ProvableZdr.Gate.Proof.Files
open ProvableZdr.Gate.Contracts.Reply (cls)

def KnownSize (k : KernelData) (n : Nat) : Prop :=
  ∃ pages, k.fileSystem.contents.get? 7 = some (.known n pages)

private theorem writeFile_size {k : KernelData} {n pages} (atSize : k.fileSystem.contents.get? 7 = some (.known n pages))
    (data : List UInt8) : KnownSize (k.writeFile 7 n data) (n + data.length) := by
  cases data with
  | nil => exact ⟨_, atSize⟩
  | cons x xs =>
    unfold KernelData.writeFile
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, atSize]
    generalize writes : List.foldl _ _ _ = st
    obtain ⟨b', ps⟩ := st
    let k' : KernelData := {k with backing := b', fileSystem := (k.fileSystem.setContents 7
      (.known (max n (n + (x :: xs).length)) ps))}
    have hit : k'.fileSystem.contents.get? 7 = some (.known (n + (x :: xs).length) ps) := by
      simp [k', FileSystem.setContents, Std.TreeMap.get?_eq_getElem?, Nat.le_add_right]
    obtain ⟨ps', row, _⟩ := syncFile_keeps k' hit
    exact ⟨ps', row⟩

private theorem good_size {h s d u es} (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (only : OnlyModelFile ⟨s, d, u, es⟩)
    (good : GoodCreate ⟨s, d, u, es⟩) : KnownSize u.external 0 := by
  obtain ⟨c, n, call, pid, nr, result, nonneg, _, flags, _⟩ := good
  rcases Contracts.Attempt.call_cases call with ⟨ans, rfl, _⟩ | ⟨ans, eq⟩
  · obtain ⟨fs, parent, name, md, after⟩ := good_create_effect src.machine.pid1.pid1Process
      src.machine.pid1.pid1Quiet step call pid nr flags result nonneg only
    refine ⟨{}, ?_⟩
    rw [after]
    change (fs.contents.insert 7 (.known 0 {})).get? 7 = _
    simp
  · change d = .resume c.tid ans at eq
    subst d
    obtain ⟨_, t, entry, wait, found, ph, number, _⟩ := Contracts.Attempt.call_resume rfl call
    rw [pid] at found
    exact (src.extra.stop.pid1_open_not_blocked found ph (number.symm.trans nr)).elim

private theorem quiet_size {h s d u es n} (src : SourceFacts h s)
    (step : Engine.step P s d = .next u es) (only : OnlyModelFile ⟨s, d, u, es⟩)
    (quiet : QuietWriter ⟨s, d, u, es⟩) (old : KnownSize s.external n) : KnownSize u.external n := by
  obtain ⟨pages, row⟩ := old
  rcases only.1 with unchanged | ⟨c, call, pid, shape⟩
  · exact ⟨_, unchanged.1.symm.trans row⟩
  rcases Contracts.Attempt.call_cases call with ⟨ans, eq, _⟩ | ⟨ans, eq⟩
  · change d = .reply ans at eq
    subst d
    rcases shape with ⟨nr, flags, _⟩ | ⟨nr, f, file, target⟩
    · obtain ⟨r, dispatch, complete⟩ := pid1_dispatch src.machine.pid1.pid1Process step call pid
      rw [nr] at dispatch
      obtain ⟨tasks, _, v, returned⟩ := open_dispatch_tables dispatch
      have live (t : Task) (found : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseq = none := by
        have atSource : s.external.task? pid1 = some t := by simpa only [KernelData.task?, tasks] using found
        exact ⟨src.machine.pid1.pid1Quiet.not_pending atSource, src.machine.childCalls.rseq pid1 t atSource⟩
      rcases List.mem_cons.mp flags with create | trunc
      · have created : c.args.arg2 = 0x800c1 := BitVec.eq_of_toNat_eq create
        obtain ⟨same, _⟩ := ModelOpen.model_open_dispatch created (by rw [row]; rfl) dispatch
        have f := quiet_return_unregistered (protectedPage := fun _ => True) returned live complete
        exact ⟨pages, by rw [f.tree, same]; exact row⟩
      · have truncates : c.args.arg2 = 0x80201 := BitVec.eq_of_toNat_eq (List.mem_singleton.mp trunc)
        have none := (quiet c call pid).1 nr truncates
        rw [quiet_reply_result call pid returned (fun t h => (live t h).1) complete] at none
        cases none
    · obtain ⟨v, k', last, value, _, same, body, tree⟩ := write_out src.machine step call pid nr file target
      have intr : v.toInt = -4 := by
        rcases (quiet c call pid).2 nr f file target with none | result
        · rw [value] at none; cases none
        · exact Option.some.inj (value.symm.trans result)
      rcases body with ⟨_, contents, _⟩ | ⟨_, count, _, _, _, _, bound, rfl, _⟩
      · exact ⟨pages, by rw [tree, contents, same]; exact row⟩
      · rw [weights_int_of_count bound] at intr; cases intr
  · change d = .resume c.tid ans at eq
    subst d
    rw [pid] at step shape call
    rcases shape with ⟨nr, _⟩ | ⟨_, f, file, target⟩
    · obtain ⟨_, _, _, _, found, ph, number, _⟩ := Contracts.Attempt.call_resume rfl call
      exact (src.extra.stop.pid1_open_not_blocked found ph (number.symm.trans nr)).elim
    · rcases resume_target src.machine step call file with ⟨_, pipe⟩ | ⟨_, sock⟩
      · rw [target] at pipe; cases pipe
      · rw [target] at sock; cases sock

private theorem append_size {h s d u es c f n old bytes}
    (src : SourceFacts h s) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 1)
    (file : (Edge.mk s d u es).callFile c = some f) (target : f.target = .file 7)
    (result : c.result = some n) (positive : 0 < n) (oldSize : KnownSize s.external old)
    (offset : f.offset = old) (mem : memory s pid1 c.args.arg2.toNat n.toNat = some bytes) :
    KnownSize u.external (old + bytes.toList.length) := by
  rcases Contracts.Attempt.call_cases call with ⟨ans, eq, _⟩ | ⟨ans, eq⟩
  · change d = .reply ans at eq
    subst d
    obtain ⟨v, k', last, value, _, same, body, tree⟩ := write_out src.machine step call pid nr file target
    have number := Option.some.inj (result.symm.trans value)
    rcases body with ⟨neg | zero, _⟩ | ⟨sp, count, sz, ps, _, _, bound, rfl, cell, len, contents, _⟩
    · exact (Int.not_lt_of_ge (Int.le_of_lt (number ▸ positive)) neg).elim
    · rw [zero] at number; change n = 0 at number; omega
    · rw [weights_int_of_count bound] at number
      subst n
      obtain ⟨pages, before⟩ := oldSize
      have here := cell
      rw [same] at here
      cases Option.some.inj (here.symm.trans before)
      rw [offset, ite_self] at contents
      have ⟨ps', atEnd⟩ := writeFile_size cell (sp.readPrefix k'.backing .read c.args.arg2.toNat count).bytes
      refine ⟨ps', ?_⟩
      rw [tree, contents, Files.bytes_length, Receive.memory_size mem]
      rwa [len] at atEnd
  · change d = .resume c.tid ans at eq
    subst d
    rw [pid] at step call file
    rcases resume_target src.machine step call file with ⟨_, pipe⟩ | ⟨_, sock⟩
    · rw [target] at pipe; cases pipe
    · rw [target] at sock; cases sock

private def Accounted (h : List Edge) (s : KernelState) : Prop :=
  let a := monAt installed h
  a.valid = true → Acct a ∧ (Tracked (cls a.session.phase) → KnownSize s.external (stored a).length)

private theorem accounted {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Accounted h s := by
  apply SourceFacts.carriedEdges (X := Accounted) _ _ inv src
  · intro b s _ _ _
    constructor
    · constructor
      · exact fun _ => ⟨rfl, rfl⟩
      · intro j eq; cases eq
      · intro j eq; cases eq
    · exact fun t => (show False from t).elim
  · intro h s w d u es inv src ih step facts valid
    let e := Edge.mk s d u es
    let a := monAt installed h
    let after := observe installed a e
    have snoc : monAt installed (h ++ [e]) = {after with pos := a.pos + 1} := by
      simp [a, after, monAt, monitor, List.foldl_append]
    change (monAt installed (h ++ [e])).valid = true at valid
    rw [snoc] at valid
    change Acct (monAt installed (h ++ [e])) ∧ _
    rw [snoc]
    obtain ⟨acct, before⟩ := ih inv.endpoint.monitor
    obtain ⟨next, rel⟩ := ModelAccounting.observe_stored (a := a) (e := e) acct valid
    refine ⟨⟨next.pre, next.weights, next.writing⟩, fun tracked => ?_⟩
    rcases rel tracked with ⟨was, eq, quiet⟩ | ⟨good, empty⟩ | ⟨was, c, f, n, bs, call, pid, nr, file, tgt, val, pos, off, mem, app⟩
    · change KnownSize u.external (stored after).length
      rw [eq]
      exact quiet_size src step facts.files quiet (before was)
    · change KnownSize u.external (stored after).length
      rw [empty]
      exact good_size src step facts.files good
    · change KnownSize u.external (stored after).length
      rw [app, List.length_append]
      exact append_size src step call pid nr file tgt val pos (before was) off mem

/-- At a valid prefix the monitor accounts for the inode size in every tracked phase. -/
theorem tracked_size {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Acct (monAt installed h) ∧ (Tracked (cls (monAt installed h).session.phase) →
      KnownSize s.external (stored (monAt installed h)).length) :=
  accounted inv src inv.endpoint.monitor

end ProvableZdr.Gate.Proof.Pid1Entries.ModelFile
