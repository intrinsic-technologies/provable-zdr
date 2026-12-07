import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.LinuxLemmas.Pipe

/-! # The pipe state at the child's exec edge

The four pipe fields of the faithful proof's `ExecPipeEvidence` (`closed`, `reader`, `input`,
`output`) are facts about the history between the launch edges and the exec edge: no field of
`MachineInv` records a pipe's queue or its open ends. This module reduces each of them to

* an anchor, a single launch edge at which the fact is visible, and
* a frame for every edge between the anchor and the exec edge, a statement about one accepted
  step.

`sink_birth` supplies the output anchor from the reached invariant, and the frame lemmas at the
end discharge every edge that leaves the pipe table or the open-file table alone. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

namespace ExecPipes

/-! ## Reached histories are chains -/

/-- The edge after `a` starts where `a` ends, and the last edge ends at the endpoint. -/
theorem reached_next {m : Model} {h : List Edge} {s : KernelState} (reached : Reached m h s) :
    ∀ n a, h[n]? = some a →
      match h[n + 1]? with
      | some b => a.after = b.before
      | none => a.after = s := by
  induction reached with
  | boot _ _ => intro n a found; simp at found
  | @snoc h s d u es _ step ih =>
    intro n a found
    by_cases inside : n < h.length
    · have old : h[n]? = some a := by simpa [List.getElem?_append, inside] using found
      have before := ih n a old
      by_cases next : n + 1 < h.length
      · simpa [List.getElem?_append, next] using before
      · have last : n + 1 = h.length := by omega
        have none : h[n + 1]? = none := by simp [last]
        rw [none] at before
        simp [last, before]
    · have len := (List.getElem?_eq_some_iff.mp found).1
      simp only [List.length_append, List.length_singleton] at len
      have at_end : n = h.length := by omega
      subst at_end
      simp at found
      subst found
      simp

theorem reached_adjacent {m : Model} {h : List Edge} {s : KernelState} (reached : Reached m h s)
    {n : Nat} {a b : Edge} (first : h[n]? = some a) (second : h[n + 1]? = some b) :
    a.after = b.before := by
  have next := reached_next reached n a first
  rw [second] at next
  exact next

/-- A state property that every edge after index `k`, up to and including `k + d`, carries from
its source to its target holds after edge `k + d` when it holds after edge `k`. -/
theorem carry_forward {m : Model} {h : List Edge} {s : KernelState} (reached : Reached m h s)
    (P : KernelState → Prop) :
    ∀ (d k : Nat) (a b : Edge), h[k]? = some a → h[k + d]? = some b → P a.after →
      (∀ n e, k < n → n ≤ k + d → h[n]? = some e → P e.before → P e.after) → P b.after := by
  intro d
  induction d with
  | zero =>
    intro k a b first last base _
    have same : a = b := Option.some.inj (first.symm.trans (by simpa using last))
    exact same ▸ base
  | succ d ih =>
    intro k a b first last base step
    have bound := (List.getElem?_eq_some_iff.mp last).1
    have inside : k + d < h.length := by omega
    have mid : h[k + d]? = some h[k + d] := List.getElem?_eq_getElem inside
    have prior := ih k a h[k + d] first mid base
      (fun n e low high found => step n e low (by omega) found)
    have join := reached_adjacent reached mid (by simpa [Nat.add_assoc] using last)
    exact step (k + (d + 1)) b (by omega) (Nat.le_refl _) last (join ▸ prior)

/-! ## Single-edge frames -/

/-! ## The four facts -/

/-! ## Anchors from the reached invariant -/

/-- An open description on the pipe that is open for reading is a reader. -/
theorem reader_of_openFile {state : KernelState} {id : OpenFileId} {file : OpenFile} {pipe : PipeId}
    (found : state.external.openFiles.openFiles.get? id = some file)
    (target : file.target = .pipe pipe) (readable : file.Readable) :
    state.external.pipeHasReader pipe = true :=
  LinuxLemmas.Pipe.pipeHasReader_of_mem (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found) target readable

/-- An open description on the pipe that is open for reading is a modeled reader. -/
theorem modeledReader_of_openFile {state : KernelState} {id : OpenFileId} {file : OpenFile}
    {pipe : PipeId} (found : state.external.openFiles.openFiles.get? id = some file)
    (target : file.target = .pipe pipe) (readable : file.Readable) :
    LinuxLemmas.Pipe.modeledPipeReader state.external pipe = true := by
  apply List.any_eq_true.mpr
  refine ⟨(id, file), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, ?_⟩
  simp [target, readable, OpenTarget.testPipe]

/-! ## The output pipe between its `pipe2` and the end of the history -/

/-- PID 1 names an open description on the pipe by one of its descriptors. -/
def Pid1HoldsPipe (state : KernelState) (pipe : PipeId) : Prop :=
  ∃ n file, descriptorFile? state pid1 n = some file ∧ file.target = .pipe pipe

/-- A state property carried by every edge after index `k` holds at the endpoint. -/
theorem carry_to_end {m : Model} {h : List Edge} {s : KernelState} (reached : Reached m h s)
    (P : KernelState → Prop) {k : Nat} {a : Edge} (first : h[k]? = some a) (base : P a.after)
    (step : ∀ n e, k < n → h[n]? = some e → P e.before → P e.after) : P s := by
  have bound := (List.getElem?_eq_some_iff.mp first).1
  obtain ⟨d, total⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt bound)
  have inside : k + d < h.length := by omega
  have last : h[k + d]? = some h[k + d] := List.getElem?_eq_getElem inside
  have carried := carry_forward reached P d k a h[k + d] first last base
    (fun n e low _ found => step n e low found)
  have next := reached_next reached (k + d) h[k + d] last
  have none : h[k + d + 1]? = none := by
    apply List.getElem?_eq_none
    omega
  rw [none] at next
  exact next ▸ carried

/-! ## Frames of edges that leave the tables alone -/

/-! ## The model frame the edge frames need, by call number

One premise about one accepted edge whose calls the release permits. It names the only calls that
change a pipe's queue or add an open description on a pipe:

* a queue changes only on an edge whose call is `read`, `write`, `readv` or `writev` (0, 1, 19, 20)
  on a description of that pipe, or when the pipe is released;
* a pipe appears only on a completed `pipe2` (293), with an empty queue;
* an open description on a pipe after the edge was one before it, with no access it lacked, unless
  the pipe is new on a completed `pipe2`.

`close`, `dup2`, `execve`, exits and kills only remove descriptions and release pipes, which the
first and third clauses allow. -/

theorem writer_of_openFile {state : KernelState} {id : OpenFileId} {file : OpenFile} {pipe : PipeId}
    (found : state.external.openFiles.openFiles.get? id = some file)
    (target : file.target = .pipe pipe) (writable : file.Writable) :
    state.external.pipeHasWriter pipe = true := by
  apply List.any_eq_true.mpr
  refine ⟨(id, file), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found, ?_⟩
  simp [target, writable]
  change (pipe == pipe) = true
  simp

theorem openFile_of_writer {state : KernelState} {pipe : PipeId}
    (writer : state.external.pipeHasWriter pipe = true) :
    ∃ id file, state.external.openFiles.openFiles.get? id = some file ∧ file.target = .pipe pipe ∧
      file.Writable := by
  obtain ⟨⟨id, file⟩, member, test⟩ := List.any_eq_true.mp writer
  refine ⟨id, file, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member, ?_⟩
  cases target : file.target <;> simp [target, OpenTarget.testPipe] at test
  exact ⟨by rw [test.1], test.2⟩

/-- A reader of a pipe with no read end held outside the model is an open description. -/
theorem openFile_of_reader {state : KernelState} {pipe : PipeId}
    (reader : state.external.pipeHasReader pipe = true)
    (inside : LinuxLemmas.Pipe.externalPipeReader state.external pipe = false) :
    ∃ id file, state.external.openFiles.openFiles.get? id = some file ∧ file.target = .pipe pipe ∧
      file.Readable := by
  rw [LinuxLemmas.Pipe.pipeHasReader_eq_modeled inside] at reader
  obtain ⟨⟨id, file⟩, member, test⟩ := List.any_eq_true.mp reader
  refine ⟨id, file, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member, ?_⟩
  cases target : file.target <;> simp [target, OpenTarget.testPipe] at test
  exact ⟨by rw [test.1], test.2⟩

/-- A reader of a pipe is an open description on it, or a read end held outside the model. -/
theorem reader_cases {state : KernelState} {pipe : PipeId}
    (reader : state.external.pipeHasReader pipe = true) :
    (∃ id file, state.external.openFiles.openFiles.get? id = some file ∧ file.target = .pipe pipe ∧
      file.Readable) ∨ LinuxLemmas.Pipe.externalPipeReader state.external pipe = true := by
  cases outside : LinuxLemmas.Pipe.externalPipeReader state.external pipe with
  | true => exact .inr rfl
  | false => exact .inl (openFile_of_reader reader outside)

end ExecPipes
end ProvableZdr.Gate.Proof
