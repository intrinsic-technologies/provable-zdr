import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Walk
import ProvableZdr.Gate.Proof.Machine.Quiet.FileRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Stores
import ProvableZdr.Gate.Contracts.Attempt.Private
import LinuxUserProofs.VM.ExitGroup
import ProvableZdr.Gate.LinuxLemmas.Close

/-! # Walking a handler for the pipe bytes

`PipeKept k u`: no pipe of `u` holds a byte value that the same pipe of `k` does not hold. The
model changes pipe contents in four places only: `pipe2` adds an empty pipe, a read consumes
bytes from the front (`Pipe.consume`), a write appends (`Pipe.writePass`), and the release of a
pipe's last open description drops the pipe (`KernelData.dropUnopenedPipes`). The releases keep
`PipesSub` (every pipe of `u` is the same pipe of `k`), which implies `PipeKept`. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

/-- The bytes queued in pipe `id` (`Llama2c.pipeBytes` on the kernel). -/
def pbytes (k : KernelData) (id : PipeId) : List UInt8 :=
  ((k.pipe? id).map fun p => p.buffers.flatMap (·.bytes)).getD []

theorem pipeBytes_eq (s : KernelState) (id : PipeId) :
    Llama2c.pipeBytes s id = pbytes s.external id := rfl

/-- No pipe gains a byte value. -/
def PipeKept (k u : KernelData) : Prop := ∀ id b, b ∈ pbytes u id → b ∈ pbytes k id

theorem PipeKept.refl (k : KernelData) : PipeKept k k := fun _ _ h => h

theorem PipeKept.trans {a b c : KernelData} (ab : PipeKept a b) (bc : PipeKept b c) : PipeKept a c :=
  fun id x h => ab id x (bc id x h)

instance : Pre PipeKept := ⟨PipeKept.refl, fun ab bc => ab.trans bc⟩

theorem PipeKept.same {k u : KernelData} (h : u.pipes = k.pipes) : PipeKept k u := by
  intro id b mem
  simpa [pbytes, KernelData.pipe?, h] using mem

/-! ## Pipes only dropped -/

/-- Every pipe of `u` is the same pipe of `k`. -/
def PipesSub (k u : KernelData) : Prop :=
  ∀ (id : PipeId) (p : Pipe), u.pipes[id]? = some p → k.pipes[id]? = some p

theorem PipesSub.refl (k : KernelData) : PipesSub k k := fun _ _ h => h

theorem PipesSub.trans {a b c : KernelData} (ab : PipesSub a b) (bc : PipesSub b c) : PipesSub a c :=
  fun id p h => ab id p (bc id p h)

theorem PipesSub.of_eq {k u : KernelData} (h : u.pipes = k.pipes := by rfl) : PipesSub k u :=
  fun id p found => h ▸ found

theorem PipesSub.kept {k u : KernelData} (h : PipesSub k u) : PipeKept k u := by
  intro id b mem
  unfold pbytes KernelData.pipe? at *
  rw [Std.TreeMap.get?_eq_getElem?] at *
  cases found : u.pipes[id]? with
  | none => simp [found] at mem
  | some p => rw [h id p found]; simpa [found] using mem

theorem PipesSub.dropUnopenedPipes (k : KernelData) : PipesSub k k.dropUnopenedPipes := by
  intro id p found
  unfold KernelData.dropUnopenedPipes at found
  simp only [Std.TreeMap.getElem?_filter'] at found
  cases h : k.pipes[id]? with
  | none => simp [h] at found
  | some q => simp only [h, Option.filter_some] at found; split at found <;> simp_all

private theorem driver_sub (k : KernelData) (fd : OpenFileId) :
    PipesSub k ((k.releaseDriverFile fd).releaseDriverReferences fd) := by
  have counter (u : KernelData) (fd : OpenFileId) : (u.consumeEventfdCounter fd).2.pipes = u.pipes := by
    unfold KernelData.consumeEventfdCounter
    repeat first | rfl | split
  have irqVm (u : KernelData) (vm : KvmVmId) : (u.releaseKvmVmIrqfds vm).pipes = u.pipes := by
    unfold KernelData.releaseKvmVmIrqfds
    split
    · rfl
    · apply List.foldlRecOn (motive := fun (v : KernelData) => v.pipes = u.pipes) _ _ rfl
      intro v before reg _
      dsimp only
      split <;> exact (counter v reg.openFileId).trans before
  have first : (k.releaseDriverFile fd).pipes = k.pipes := by
    unfold KernelData.releaseDriverFile
    repeat first | rfl | exact irqVm _ _ | split
  have irq (u : KernelData) : (u.releaseEventfdIrqfd fd).pipes = u.pipes := by
    unfold KernelData.releaseEventfdIrqfd
    exact List.foldlRecOn (motive := fun (v : KernelData) => v.pipes = u.pipes) _ _ rfl (fun _ ih _ _ => ih)
  have io (u : KernelData) : (u.releaseEventfdIoeventfds fd).pipes = u.pipes := by
    unfold KernelData.releaseEventfdIoeventfds
    exact List.foldlRecOn (motive := fun (v : KernelData) => v.pipes = u.pipes) _ _ rfl (fun _ ih _ _ => ih)
  have both : ((k.releaseDriverFile fd).releaseDriverReferences fd).pipes = k.pipes := by
    unfold KernelData.releaseDriverReferences
    repeat first | exact first | exact ((io _).trans (irq _)).trans first | split
  exact PipesSub.of_eq both

/-- Releasing an open description (lean-x86: a total function) keeps every pipe it
does not drop. -/
theorem PipesSub.releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    PipesSub k (k.releaseOpenFile file) := by
  unfold KernelData.releaseOpenFile
  split
  · exact PipesSub.refl _
  · dsimp only
    refine ((driver_sub k file).trans (PipesSub.of_eq ?_)).trans (PipesSub.dropUnopenedPipes _)
    repeat' first
      | split
      | rfl

theorem PipesSub.releaseOpenFile {k u : KernelData} {file es}
    (ok : k.releaseOpenFileE file = .ok (u, es)) : PipesSub k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ok
  exact PipesSub.releaseOpenFilePure k file

theorem PipesSub.releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : PipesSub k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ok
  exact PipesSub.releaseOpenFilePure k file

/-- `releaseOpenFileChecked` in lean-x86's own shape. -/
theorem PipesSub.releaseOpenFileCheckedOk {k u : KernelData} {file}
    (ok : k.releaseOpenFileChecked file = .ok u) : PipesSub k u := by
  obtain ⟨-, rfl⟩ := KernelData.releaseOpenFileChecked_ok ok
  exact PipesSub.releaseOpenFilePure k file

theorem PipesSub.releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : PipesSub k u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ok
  exact KernelData.releaseFold_trans PipesSub (PipesSub.refl k)
    (fun m file prior _ => prior.trans (PipesSub.releaseOpenFilePure m file)) fold

/-! ## Leaf closers -/

private theorem stores_pipes {k u : KernelData} (h : KernelFrame.StoreEdits k u) : u.pipes = k.pipes := by
  induction h with
  | refl => rfl
  | page copied =>
    unfold KernelData.copyFilePage at copied
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at copied
    obtain ⟨_, _, ⟨_, _⟩, _, eq⟩ := copied
    cases eq; rfl
  | backing => rfl
  | trans _ _ a b => exact b.trans a

theorem PipeKept.ofStores {k u : KernelData} (h : KernelFrame.StoreEdits k u) : PipeKept k u :=
  PipeKept.same (stores_pipes h)

theorem PipeKept.copyToUser {k u : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some u) :
    PipeKept k u := .ofStores (.copy ok)

theorem PipeKept.copyFilePage_eq {k u : KernelData} {sid page} (h : k.copyFilePage sid page = some u) :
    PipeKept k u := .ofStores (.page h)

theorem PipeKept.copyFilePage (k : KernelData) (sid page) :
    PipeKept k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact PipeKept.refl k
  | some u => exact PipeKept.copyFilePage_eq h

theorem PipeKept.copyFilePages (k : KernelData) (sid address count) :
    PipeKept k (k.copyFilePages sid address count) := .ofStores (.pages _ _ _ _)

theorem PipeKept.failedStore (k : KernelData) (addr n) : PipeKept k (k.failedStore addr n) :=
  .ofStores (.failedStore _ _ _)

/-- Installing at `id` a pipe whose bytes the pipe `p` of `k` held, after a kernel `m` that keeps
`PipeKept` from `k`. -/
theorem PipeKept.insert_from {k m : KernelData} {id : PipeId} {p q : Pipe} (km : PipeKept k m)
    (found : k.pipe? id = some p)
    (sub : ∀ b, b ∈ q.buffers.flatMap (·.bytes) → b ∈ p.buffers.flatMap (·.bytes)) :
    PipeKept k { m with pipes := m.pipes.insert id q } := by
  intro j b mem
  simp only [pbytes, KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at mem
  by_cases e : id = j
  · subst e
    simp only [Nat.compare_eq_eq.mpr rfl, ite_true, Option.map_some, Option.getD_some] at mem
    have := sub b mem
    simpa [pbytes, found] using this
  · have hne : compare id j ≠ .eq := fun hc => e (Nat.compare_eq_eq.mp hc)
    simp only [hne, ite_false] at mem
    exact km j b (by simpa [pbytes, KernelData.pipe?] using mem)

theorem PipeKept.insertEmpty (k : KernelData) (id : PipeId) :
    PipeKept k { k with pipes := k.pipes.insert id {} } := by
  intro j b mem
  simp only [pbytes, KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at mem
  by_cases e : id = j
  · subst e
    simp [Nat.compare_eq_eq.mpr rfl] at mem
  · have hne : compare id j ≠ .eq := fun hc => e (Nat.compare_eq_eq.mp hc)
    simp only [hne, ite_false] at mem
    simpa [pbytes, KernelData.pipe?] using mem

theorem consume_go_sub (bs : List Pipe.Buffer) (n : Nat) :
    ∀ b, b ∈ (Pipe.consume.go bs n).flatMap (·.bytes) → b ∈ bs.flatMap (·.bytes) := by
  induction bs generalizing n with
  | nil => intro b h; simp [Pipe.consume.go] at h
  | cons x rest ih =>
    intro b h
    rw [List.flatMap_cons]
    unfold Pipe.consume.go at h
    split at h
    · exact List.mem_append_right _ (ih _ b h)
    · simp only [List.flatMap_cons, List.mem_append] at h
      rcases h with h | h
      · exact List.mem_append_left _ (List.mem_of_mem_drop h)
      · exact List.mem_append_right _ h

/-! ## Releases as `PipeKept` -/

theorem PipeKept.releaseOpenFilePure (k : KernelData) (file : OpenFileId) :
    PipeKept k (k.releaseOpenFile file) := (PipesSub.releaseOpenFilePure k file).kept
theorem PipeKept.releaseOpenFile {k u : KernelData} {file es}
    (ok : k.releaseOpenFileE file = .ok (u, es)) : PipeKept k u :=
  (PipesSub.releaseOpenFile ok).kept
theorem PipeKept.releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : PipeKept k u :=
  (PipesSub.releaseOpenFileChecked ok).kept
theorem PipeKept.releaseOpenFileCheckedOk {k u : KernelData} {file}
    (ok : k.releaseOpenFileChecked file = .ok u) : PipeKept k u :=
  (PipesSub.releaseOpenFileCheckedOk ok).kept
theorem PipeKept.releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : PipeKept k u :=
  (PipesSub.releaseOpenFilesChecked ok).kept
theorem PipeKept.dropUnopenedPipes (k : KernelData) : PipeKept k k.dropUnopenedPipes :=
  (PipesSub.dropUnopenedPipes k).kept

/-! ## Signal masks -/

private theorem retarget_pipes (k : KernelData) (tid t mask) :
    (k.retargetSignals tid t mask).pipes = k.pipes := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => b.2.pipes)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]; rfl
      · simp only [ite_eq_right wake]; rfl

theorem setSignalMask_pipes (k : KernelData) (tid mask) : (k.setSignalMask tid mask).pipes = k.pipes := by
  unfold KernelData.setSignalMask
  simp only [Id.run]
  repeat' first | rfl | exact retarget_pipes k tid _ _ | split

theorem PipeKept.setSignalMask (k : KernelData) (tid mask) : PipeKept k (k.setSignalMask tid mask) :=
  PipeKept.same (setSignalMask_pipes k tid mask)

/-! ## The walker hook -/

/-- A leaf `PipeKept a u` where an equation `f m … = some/ok (… u …)` produced `u`. -/
macro "pipe_eq" t:term : tactic =>
  `(tactic| with_reducible refine PipeKept.trans ?_ ($t (by with_reducible assumption)))

/-- Close `u.pipes = k.pipes` by unfolding `u`. -/
macro "pipes_eq" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | with_reducible rfl
  | split
  | hunfold_lhs))

/-- The relation-specific closers for `PipeKept k u`. -/
macro "pipe_base" : tactic => `(tactic| first
  | with_reducible exact PipeKept.refl _
  | pipe_eq PipeKept.copyToUser
  | pipe_eq PipeKept.copyFilePage_eq
  | pipe_eq PipeKept.releaseOpenFileCheckedOk
  | pipe_eq PipeKept.releaseOpenFileChecked
  | pipe_eq PipeKept.releaseOpenFile
  | pipe_eq PipeKept.releaseOpenFilesChecked
  | with_reducible refine PipeKept.trans ?_ (PipeKept.releaseOpenFilePure _ _)
  | with_reducible exact PipeKept.copyFilePage _ _ _
  | with_reducible exact PipeKept.copyFilePages _ _ _ _
  | with_reducible exact PipeKept.failedStore _ _ _
  | with_reducible exact PipeKept.insertEmpty _ _
  | with_reducible exact PipeKept.dropUnopenedPipes _
  | with_reducible exact PipeKept.setSignalMask _ _ _
  | (refine PipeKept.same ?_; pipes_eq; done))

/-- Close `PipeKept k u` by unfolding the update. -/
macro "pipe_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | pipe_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; pipe_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); pipe_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); pipe_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); pipe_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeKept _ _); pipe_leaf; done))

/-! ## Pipe reads -/

set_option quotPrecheck false in
local notation "ReadPass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass as readPass_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf as pipeOf_def
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe as setPipe_def

private theorem pipeOf_ok {c m : Context} {id : PipeId} {p : Pipe}
    (ran : ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id).run c = .ok (p, m)) :
    m = c ∧ c.kernel.pipe? id = some p := by
  rw [pipeOf_def] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran
  · rename_i q found
    cases ran
    exact ⟨rfl, found⟩
  · cases ran

/-- A step that leaves the kernel as it found it. -/
private theorem from_reads {k : KernelData} {α : Type} {op : SysM α}
    (reads : ProvableZdr.Gate.Proof.Walk.Reads op) : Walk.From PipeKept k op := by
  intro ctx last v prior ran
  rw [reads ran]
  exact prior

set_option maxHeartbeats 1000000 in
/-- `writeUserBytesEnd` changes the kernel only by `copyToUser`. -/
private theorem copyEnd_kept (a bs n full) : Walk.Act PipeKept (writeUserBytesEnd a bs n full) :=
  Walk.Act.of_from fun _ => by
    unfold writeUserBytesEnd
    repeat' first
      | with_reducible exact from_reads (ProvableZdr.Gate.Proof.Walk.Reads.access _ _ _)
      | with_reducible exact from_reads ProvableZdr.Gate.Proof.Walk.Reads.space
      | ((with_reducible refine Walk.From.setKernel ?_);
          exact PipeKept.trans (by assumption) (PipeKept.copyToUser (by assumption)))
      | ((with_reducible refine Walk.From.set _ ?_);
          exact PipeKept.trans (by assumption) (PipeKept.copyToUser (by assumption)))
      | hwalk

set_option maxHeartbeats 1000000 in
/-- The read pass's copy-out (`scatterWithCount` with the reply's count), its end discarded. -/
private theorem scatter_kept (bs bytes n) :
    Walk.Act PipeKept (discard (Files.scatterWithCount bs bytes n)) :=
  Walk.Act.of_from fun _ => by
    repeat' first
      | with_reducible exact Walk.From.of_act (copyEnd_kept _ _ _ _)
      | hwalk
      | unfold Files.scatterWithCount

set_option maxHeartbeats 2000000 in
/-- A pipe read pass only consumes from the front of the pipe it read. -/
theorem readPass_kept (file : OpenFileId) (opened : OpenFile) (id : PipeId) (bs : List UserBuffer)
    (count : Nat) (first : Bool) : Walk.Act PipeKept (ReadPass file opened id bs count first) := by
  intro ctx last v ran
  rw [readPass_def] at ran
  obtain ⟨pipe, mid, r1, ran⟩ := Walk.run_bind_ok ran
  obtain ⟨same, found⟩ := pipeOf_ok r1
  subst mid
  dsimp only at ran
  split at ran
  · refine (?_ : Walk.From PipeKept ctx.kernel _) (PipeKept.refl _) ran
    repeat' hwalk
  · obtain ⟨copied, m2, r2, ran⟩ := Walk.run_bind_ok ran
    have k2 : PipeKept ctx.kernel m2.kernel := by
      refine (?_ : Walk.From PipeKept ctx.kernel _) (PipeKept.refl _) r2
      repeat' hwalk
    try dsimp only at ran
    obtain ⟨_, m2s, r2s, ran⟩ := Walk.run_bind_ok ran
    have k2s : PipeKept ctx.kernel m2s.kernel := k2.trans (scatter_kept _ _ _ r2s)
    try dsimp only at ran
    obtain ⟨choice, m2c, r2c, ran⟩ := Walk.run_bind_ok ran
    have k2c : PipeKept ctx.kernel m2c.kernel := by
      refine (?_ : Walk.From PipeKept ctx.kernel _) k2s r2c
      repeat' hwalk
    cases choice
    try dsimp only at ran
    obtain ⟨_, m3, r3, ran⟩ := Walk.run_bind_ok ran
    rw [setPipe_def] at r3
    have k3 : PipeKept ctx.kernel m3.kernel := by
      cases r3
      exact PipeKept.insert_from k2c found (consume_go_sub pipe.buffers _)
    refine (?_ : Walk.From PipeKept ctx.kernel _) k3 ran
    repeat' hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (readPass_kept _ _ _ _ _ _))

end ProvableZdr.Gate.Proof.Quiet.Handlers
