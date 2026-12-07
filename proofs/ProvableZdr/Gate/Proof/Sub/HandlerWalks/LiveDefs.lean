import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Walk

/-! # Pipes named by open descriptions are live

`PipesLive k`: each pipe an open description of `k` names is a pipe of `k`. It is the kernel
statement of the main-proof leaf `openPipeLive`, carried on reached states.

`PipeFrame k u` is a preorder that transports it: every pipe a description of `u` names is named
by a description of `k`, and a pipe of `k` stays while a description of `u` names it. A pipe
goes only with the last description on it (`KernelData.dropUnopenedPipes`), so every kernel
update keeps the frame except the installations of `pipe2`, which name its fresh pipe before
the pipe is inserted. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers

/-- Some open description of `k` names pipe `p`. -/
def Named (k : KernelData) (p : PipeId) : Prop :=
  ∃ id f, k.openFiles.openFiles.get? id = some f ∧ f.target = .pipe p

/-- Each pipe an open description names is a pipe of the kernel. -/
def PipesLive (k : KernelData) : Prop :=
  ∀ {id : OpenFileId} {file : OpenFile} {p : PipeId},
    k.openFiles.openFiles.get? id = some file → file.target = .pipe p → k.pipes.contains p = true

/-- The pipes `u`'s descriptions name were named in `k`, and `k`'s pipes stay while named. -/
structure PipeFrame (k u : KernelData) : Prop where
  named : ∀ {p}, Named u p → Named k p
  kept : ∀ {p}, k.pipes.contains p = true → Named u p → u.pipes.contains p = true

namespace PipeFrame
variable {k u : KernelData}

theorem refl (k : KernelData) : PipeFrame k k := ⟨id, fun h _ => h⟩

theorem trans {a b c : KernelData} (ab : PipeFrame a b) (bc : PipeFrame b c) : PipeFrame a c :=
  ⟨fun n => ab.named (bc.named n), fun hp n => bc.kept (ab.kept hp (bc.named n)) n⟩

instance : Pre PipeFrame := ⟨refl, trans⟩

/-- The frame carries `PipesLive`. -/
theorem live (fr : PipeFrame k u) (old : PipesLive k) : PipesLive u := by
  intro id f p got t
  have n : Named u p := ⟨id, f, got, t⟩
  obtain ⟨_, _, got', t'⟩ := fr.named n
  exact fr.kept (old got' t') n

/-- Each pipe-naming description of `u` names a pipe `k` names, and no pipe goes. -/
theorem of_parts
    (named : ∀ {id f p}, u.openFiles.openFiles.get? id = some f → f.target = .pipe p → Named k p)
    (keys : ∀ {p}, k.pipes.contains p = true → u.pipes.contains p = true) : PipeFrame k u :=
  ⟨fun ⟨_, _, got, t⟩ => named got t, fun hp _ => keys hp⟩

/-- An update that keeps both tables. -/
theorem same (pipes : u.pipes = k.pipes := by rfl)
    (opened : u.openFiles.openFiles = k.openFiles.openFiles := by rfl) : PipeFrame k u :=
  of_parts (fun {id f _} got t => ⟨id, f, by rwa [opened] at got, t⟩) (fun hp => by rwa [pipes])

/-- An update that keeps the pipes and each pipe-naming description. -/
theorem of_opened (pipes : u.pipes = k.pipes)
    (opened : ∀ {id f p}, u.openFiles.openFiles.get? id = some f → f.target = .pipe p →
      k.openFiles.openFiles.get? id = some f) : PipeFrame k u :=
  of_parts (fun {id f _} got t => ⟨id, f, opened got t, t⟩) (fun hp => by rwa [pipes])

/-! ## Leaves -/

theorem insertPipe (k : KernelData) (id : PipeId) (pipe : Pipe) :
    PipeFrame k { k with pipes := k.pipes.insert id pipe } :=
  of_parts (fun {i g _} got t => ⟨i, g, got, t⟩)
    (fun hp => by simp only [Std.TreeMap.contains_insert, hp, Bool.or_true])

/-- A description whose pipe, if any, `k` names, under any identity. -/
theorem insertNamed (k : KernelData) (id : OpenFileId) (f : OpenFile)
    (target : ∀ p, f.target = .pipe p → Named k p) :
    PipeFrame k { k with openFiles.openFiles := k.openFiles.openFiles.insert id f } := by
  refine of_parts (fun {i g p} got t => ?_) (fun hp => hp)
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got
  split at got
  · cases got; exact target p t
  · exact ⟨i, g, by rwa [Std.TreeMap.get?_eq_getElem?], t⟩

theorem insertOpenFile (k : KernelData) (id : OpenFileId) (f : OpenFile)
    (target : ∀ p, f.target = .pipe p → Named k p) :
    PipeFrame k { k with openFiles := k.openFiles.insert id f } :=
  insertNamed k id f target

/-- A description `k` holds, with another offset or status. -/
theorem named_of_present {id : OpenFileId} {g : OpenFile} (present : k.openFiles.openFiles.get? id = some g)
    {f : OpenFile} (same : f.target = g.target) : ∀ p, f.target = .pipe p → Named k p :=
  fun _ t => ⟨id, g, present, same ▸ t⟩

theorem setOpenFileOffset {id : OpenFileId} {g : OpenFile}
    (present : k.openFiles.openFiles.get? id = some g) (offset : Nat) :
    PipeFrame k (k.setOpenFileOffset id g offset) :=
  insertOpenFile k id _ (named_of_present present rfl)

/-- A description that names no pipe. -/
theorem insertPlain (k : KernelData) (id : OpenFileId) (f : OpenFile) (plain : ∀ p, f.target ≠ .pipe p) :
    PipeFrame k { k with openFiles := k.openFiles.insert id f } :=
  insertOpenFile k id f (fun p t => (plain p t).elim)

theorem modifyOpenFile (k : KernelData) (id : OpenFileId) (g : OpenFile → OpenFile)
    (target : ∀ f p, (g f).target = .pipe p → f.target = .pipe p) :
    PipeFrame k { k with openFiles.openFiles := k.openFiles.openFiles.modify id g } := by
  refine of_parts (fun {i f p} got t => ?_) (fun hp => hp)
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at got
  split at got
  · rename_i eq
    obtain rfl : id = i := Std.LawfulEqCmp.eq_of_compare eq
    obtain ⟨f0, h0, rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨id, f0, by rw [Std.TreeMap.get?_eq_getElem?]; exact h0, target f0 p t⟩
  · exact ⟨i, f, by rwa [Std.TreeMap.get?_eq_getElem?], t⟩

/-- Every epoll payload changes; no other description does. -/
theorem mapEpolls_get {files : OpenFileTable} {g : Epoll.State → Epoll.State} {id : OpenFileId}
    {f : OpenFile} {p : PipeId}
    (got : (files.mapEpolls g).openFiles.get? id = some f) (target : f.target = .pipe p) :
    files.openFiles.get? id = some f := by
  simp only [OpenFileTable.mapEpolls, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at got ⊢
  obtain ⟨f0, h0, rfl⟩ := Option.map_eq_some_iff.mp got
  rw [h0]
  cases t : f0.target with
  | epoll st => simp [t, OpenTarget.testEpoll] at target
  | _ => simp [OpenTarget.testEpoll]

theorem mapEpolls (k : KernelData) (g : Epoll.State → Epoll.State) :
    PipeFrame k { k with openFiles := k.openFiles.mapEpolls g } :=
  of_opened rfl (fun got t => mapEpolls_get got t)

theorem erase_get {files : OpenFileTable} {x id : OpenFileId} {f : OpenFile} {p : PipeId}
    (got : (files.erase x).openFiles.get? id = some f) (target : f.target = .pipe p) :
    files.openFiles.get? id = some f := by
  have g := mapEpolls_get got target
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at g ⊢
  split at g
  · simp at g
  · exact g

theorem erase (k : KernelData) (x : OpenFileId) :
    PipeFrame k { k with openFiles := k.openFiles.erase x } :=
  of_opened rfl (fun got t => erase_get got t)

theorem dropUnopenedPipes (k : KernelData) : PipeFrame k k.dropUnopenedPipes := by
  refine ⟨fun n => n, fun {p} hp ⟨id, f, got, t⟩ => ?_⟩
  have mem : (id, f) ∈ k.openFiles.openFiles.toList := by
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, ← Std.TreeMap.get?_eq_getElem?]; exact got
  unfold KernelData.dropUnopenedPipes
  rw [Std.TreeMap.contains_eq_isSome_getElem?] at hp ⊢
  rw [Std.TreeMap.getElem?_filter']
  cases h : k.pipes[p]? with
  | none => simp [h] at hp
  | some q =>
    simp only [Option.filter_some]
    split
    · rfl
    · rename_i no
      refine (no ?_).elim
      simp only [Bool.or_eq_true]
      exact Or.inr (List.any_eq_true.mpr ⟨(id, f), mem, by simp [t, OpenTarget.testPipe]⟩)

end PipeFrame

end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
