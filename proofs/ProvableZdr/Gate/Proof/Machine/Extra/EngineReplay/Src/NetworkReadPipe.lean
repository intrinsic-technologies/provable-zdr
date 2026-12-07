import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkReadNet
import ProvableZdr.Gate.Contracts.Attempt.Wait

/-! Socket-table irrelevance of the pipe read paths (`Pipe.read`, `Pipe.vector`), with the
caller parked or its rows kept (`Done`). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs

/-- `TF` with a post-condition on the value and the final kernel. -/
def TFQ (F : KernelData → Prop) {α : Type} (Q : α → KernelData → Prop) (S : SocketTable)
    (mj ms : SysM α) : Prop :=
  ∀ c, F c.kernel → mj.run (lift S c) = (ms.run c).map (liftPair S) ∧
    ∀ x c', ms.run c = .ok (x,c') → Q x c'.kernel

variable {F : KernelData → Prop} {S : SocketTable}

theorem tfq_of_tf {α : Type} {Q : α → KernelData → Prop} {mj ms : SysM α} (h : TF F S mj ms)
    (imp : ∀ x k, F k → Q x k) : TFQ F Q S mj ms := fun c held =>
  let ⟨eq,keep⟩ := h c held
  ⟨eq,fun x c' ran => imp x _ (keep x c' ran)⟩

theorem tfq_mono {α : Type} {F' : KernelData → Prop} {Q Q' : α → KernelData → Prop} {mj ms : SysM α}
    (h : TFQ F Q S mj ms) (pre : ∀ k, F' k → F k) (post : ∀ x k, Q x k → Q' x k) : TFQ F' Q' S mj ms :=
  fun c held =>
  let ⟨eq,keep⟩ := h c (pre _ held)
  ⟨eq,fun x c' ran => post x _ (keep x c' ran)⟩

theorem tfq_bind {α β : Type} {Q : α → KernelData → Prop} {R : β → KernelData → Prop}
    {mj ms : SysM α} {fj fs : α → SysM β} (first : TFQ F Q S mj ms)
    (next : ∀ a, TFQ (Q a) R S (fj a) (fs a)) : TFQ F R S (mj >>= fj) (ms >>= fs) := by
  intro c rows
  obtain ⟨eq,keep⟩ := first c rows
  rw [StateT.run_bind,StateT.run_bind,eq]
  cases ran : ms.run c with
  | error e => exact ⟨rfl,fun _ _ h => by cases h⟩
  | ok p =>
    obtain ⟨a,c1⟩ := p
    exact next a c1 (keep a c1 ran)

theorem tfq_tf_bind {α β : Type} {R : β → KernelData → Prop} {mj ms : SysM α} {fj fs : α → SysM β}
    (first : TF F S mj ms) (next : ∀ a, TFQ F R S (fj a) (fs a)) : TFQ F R S (mj >>= fj) (ms >>= fs) :=
  tfq_bind (Q := fun _ => F) (tfq_of_tf first fun _ _ h => h) next

theorem tfq_pure {α : Type} {Q : α → KernelData → Prop} (a : α) (post : ∀ k, F k → Q a k) :
    TFQ F Q S (Pure.pure a : SysM α) (Pure.pure a) :=
  fun _ held => ⟨rfl,fun _ _ ran => by cases ran; exact post _ held⟩

theorem tfq_throw {α : Type} {Q : α → KernelData → Prop} (e : Stop) :
    TFQ F Q S (throw e : SysM α) (throw e) :=
  fun _ _ => ⟨rfl,fun _ _ ran => by cases ran⟩

theorem tfq_ite {α : Type} {Q : α → KernelData → Prop} (p : Prop) [Decidable p] {aj a2 bj b2 : SysM α}
    (yes : TFQ F Q S aj a2) (no : TFQ F Q S bj b2) :
    TFQ F Q S (if p then aj else bj) (if p then a2 else b2) := by
  by_cases h : p
  · simp only [h,↓reduceIte]; exact yes
  · simp only [h,↓reduceIte]; exact no

theorem tfq_get_bind {β : Type} {Q : β → KernelData → Prop} {fj fs : Context → SysM β}
    (next : ∀ c, F c.kernel → TFQ F Q S (fj (lift S c)) (fs c)) :
    TFQ F Q S (get >>= fj) (get >>= fs) := by
  intro c rows
  simp only [StateT.run_bind,StateT.run_get,pure_bind]
  exact next c rows c rows

theorem tfq_get_same {β : Type} {Q : β → KernelData → Prop} {f : Context → SysM β}
    (same : ∀ c, f (lift S c) = f c) (next : ∀ c, F c.kernel → TFQ F Q S (f c) (f c)) :
    TFQ F Q S (get >>= f) (get >>= f) :=
  tfq_get_bind fun c rows => by rw [same c]; exact next c rows

/-! ## The caller's state after a pipe read -/

/-- The caller blocked in its pending call, everything else of the rows kept. -/
def Parked (k0 k : KernelData) : Prop :=
  k.current = k0.current ∧ k.openFiles = k0.openFiles ∧ k.drivers.kvm = k0.drivers.kvm ∧
    ∃ tid t en w, k0.current = some tid ∧ k0.task? tid = some t ∧ t.phase = .syscall en ∧
      k.task? tid = some {t with phase := .blocked en w}

/-- A read returns with the rows of `k0`, or parks the caller. -/
def Done (k0 : KernelData) : Outcome → KernelData → Prop
  | .returns _, k => Rows k0 k
  | .blocked, k => Parked k0 k
  | _, _ => False

theorem tf_block (w : Wait) : TF (fun _ => True) S (block w) (block w) := by
  unfold LinuxUser.Syscalls.block LinuxUser.Syscalls.getSyscallEntry LinuxUser.Syscalls.modifyCurrentTask
  repeat' first
    | with_reducible exact tf_modifyKernel (fun _ => rfl) (fun _ _ => trivial)
    | tf_step

theorem tfq_block (k0 : KernelData) (w : Wait) : TFQ (Rows k0) (Done k0) S (block w) (block w) := by
  intro c held
  refine ⟨(tf_block w c trivial).1,fun o c' ran => ?_⟩
  obtain ⟨blocked,tid,t,en,current,found,phase,after⟩ := ProvableZdr.Gate.Contracts.Attempt.block_run_frame ran
  subst blocked
  have tasks : c.kernel.task? = k0.task? := funext fun id => by simp only [KernelData.task?,held.2.1]
  refine ⟨?_,?_,?_,tid,t,en,w,held.1 ▸ current,tasks ▸ found,phase,?_⟩
  · rw [after]; exact held.1
  · rw [after]; exact held.2.2.2.1
  · rw [after]; exact held.2.2.2.2
  · rw [after,task?_setTask]; simp

theorem tfq_block_pure (k0 : KernelData) (w : Wait) :
    TFQ (Rows k0) (Done k0) S (block w >>= fun r => pure r) (block w >>= fun r => pure r) := by
  simp only [bind_pure]
  exact tfq_block k0 w

/-! ## Pipe helpers -/

/-- No open description is an epoll. -/
def Plain (k : KernelData) : Prop :=
  ∀ id f, k.openFiles.openFiles.get? id = some f → ∀ st, f.target ≠ .epoll st

private theorem readMapFixed {α β : Type} [Ord α] (f : α → β → β)
    (t : Std.DTreeMap.Internal.Impl α (fun _ => β))
    (fixes : ∀ x ∈ t.toListModel, f x.1 x.2 = x.2) : t.map f = t := by
  induction t with
  | leaf => rfl
  | inner sz k v l r ihl ihr =>
    simp only [Std.DTreeMap.Internal.Impl.toListModel_inner, List.mem_append, List.mem_cons] at fixes
    rw [Std.DTreeMap.Internal.Impl.map, fixes ⟨k,v⟩ (Or.inr (Or.inl rfl)),
      ihl (fun x member => fixes x (Or.inl member)), ihr (fun x member => fixes x (Or.inr (Or.inr member)))]

theorem readMapEpollsFixed (table : OpenFileTable)
    (plain : ∀ id f, table.openFiles.get? id = some f → ∀ st, f.target ≠ .epoll st)
    (update : Epoll.State → Epoll.State) : table.mapEpolls update = table := by
  rcases table with ⟨⟨⟨tree,wf⟩⟩,cursor⟩
  simp only [OpenFileTable.mapEpolls, OpenFileTable.mk.injEq, Std.TreeMap.map, Std.DTreeMap.map,
    Std.TreeMap.mk.injEq, Std.DTreeMap.mk.injEq, and_self, and_true]
  apply readMapFixed
  rintro ⟨key,file⟩ inTree
  have member : (key,file) ∈ Std.DTreeMap.Internal.Impl.Const.toList tree := by
    rw [Std.DTreeMap.Internal.Impl.Const.toList_eq_toListModel_map]
    exact List.mem_map.mpr ⟨⟨key,file⟩,inTree,rfl⟩
  have row : (Std.TreeMap.mk (Std.DTreeMap.mk tree wf)).get? key = some file :=
    Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  have excludes := plain key file row
  rcases file with ⟨target,offset,status⟩
  cases target <;> first | rfl | exact (excludes _ rfl).elim

expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf as pipeOf_eq
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe as setPipe_eq
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders as notifyReaders_eq
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters as notifyWriters_eq
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass as readPass_eq
expose_eqn LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator as readIterator_eq

theorem tf_pipeOf (id : PipeId) :
    TF F S ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  rw [pipeOf_eq]
  repeat' tf_step

theorem tf_setPipe (k0 : KernelData) (id : PipeId) (pipe : LinuxUser.Pipe) :
    TF (Rows k0) S ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe) := by
  rw [setPipe_eq]
  exact tf_modifyKernel (fun _ => rfl) fun _ held => held

theorem tf_notifyReaders (k0 : KernelData) (plain : Plain k0) (id : PipeId) :
    TF (Rows k0) S ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rw [notifyReaders_eq]
  refine tf_modifyKernel (fun _ => rfl) fun k held => ?_
  unfold KernelData.notifyPipeReaders
  dsimp only
  rw [readMapEpollsFixed _ (held.2.2.2.1 ▸ plain)]
  exact held

theorem tf_notifyWriters (k0 : KernelData) (plain : Plain k0) (id : PipeId) :
    TF (Rows k0) S ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rw [notifyWriters_eq]
  refine tf_modifyKernel (fun _ => rfl) fun k held => ?_
  unfold KernelData.notifyPipeWriters
  dsimp only
  rw [readMapEpollsFixed _ (held.2.2.2.1 ▸ plain)]
  exact held

theorem tf_readCount : TF F S LinuxUser.Syscalls.readCount LinuxUser.Syscalls.readCount := by
  unfold LinuxUser.Syscalls.readCount
  repeat' tf_step

theorem tf_readChoiceOfCount (available count : Nat) :
    TF F S (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available count)
      (LinuxUser.Syscalls.Pipe.ReadChoice.ofCount available count) := by
  unfold LinuxUser.Syscalls.Pipe.ReadChoice.ofCount
  repeat' tf_step

theorem tf_discardMap {α : Type} {mj ms : SysM α} (h : TF F S mj ms) : TF F S (discard mj) (discard ms) :=
  tf_map (fun _ => PUnit.unit) h

/-- The pipe operations a read pass runs, for the walker. -/
macro "tf_pipe_step" k0:term:max plain:term:max : tactic => `(tactic| first
  | with_reducible exact tf_pipeOf _
  | with_reducible exact tf_setPipe $k0 _ _
  | with_reducible exact tf_notifyReaders $k0 $plain _
  | with_reducible exact tf_notifyWriters $k0 $plain _
  | with_reducible exact tf_scatterWithCount (Closed.rows $k0) _ _
  | with_reducible exact tf_readCount
  | with_reducible exact tf_readChoiceOfCount _ _
  | with_reducible refine tf_discardMap ?_
  | with_reducible exact tf_importUserIovecs _ _
  | tf_step)

macro "tfq_step" k0:term:max plain:term:max : tactic => `(tactic| first
  | with_reducible exact tfq_throw _
  | exact tfq_block_pure _ _
  | exact tfq_block _ _
  | exact tfq_pure _ (fun _ h => h)
  | ((with_reducible refine tfq_get_same ?_ (fun _ _ => ?_)); · exact fun _ => rfl)
  | ((with_reducible refine tfq_tf_bind ?_ (fun _ => ?_)); · repeat' tf_pipe_step $k0 $plain)
  | with_reducible refine tfq_ite _ ?_ ?_
  | split
  | dsimp only)

theorem tfq_readPass (k0 : KernelData) (plain : Plain k0) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (buffers : List UserBuffer) (count : Nat) (first : Bool) :
    TFQ (Rows k0) (Done k0) S
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers count first)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id buffers count first) := by
  rw [readPass_eq]
  repeat' tfq_step k0 plain

theorem tfq_readIterator (k0 : KernelData) (plain : Plain k0) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (buffers : List UserBuffer) (count : Nat) :
    TFQ (Rows k0) (Done k0) S
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id buffers count)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id buffers count) := by
  rw [readIterator_eq]
  repeat' first
    | with_reducible exact tfq_readPass k0 plain _ _ _ _ _ _
    | tfq_step k0 plain

theorem tfq_pipeRead (k0 : KernelData) (plain : Plain k0) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (buffer count : BitVec 64) :
    TFQ (Rows k0) (Done k0) S (Pipe.read file opened id buffer count) (Pipe.read file opened id buffer count) := by
  unfold LinuxUser.Syscalls.Pipe.read
  exact tfq_readIterator k0 plain _ _ _ _ _

theorem tfq_pipeVector (k0 : KernelData) (plain : Plain k0) (file : OpenFileId) (opened : OpenFile)
    (id : PipeId) (vector : BitVec 64) (count : BitVec 32) :
    TFQ (Rows k0) (Done k0) S (Pipe.vector file opened id vector count false)
      (Pipe.vector file opened id vector count false) := by
  unfold LinuxUser.Syscalls.Pipe.vector
  simp only [Bool.false_eq_true,↓reduceIte]
  repeat' first
    | with_reducible exact tfq_readIterator k0 plain _ _ _ _ _
    | tfq_step k0 plain

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
