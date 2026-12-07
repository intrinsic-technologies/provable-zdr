import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.NetworkSite
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! Socket-table irrelevance for the read paths of the network premise (N1).

A network step changes only the socket table (`NetworkWrite.networkSockets`). A handler program
`mj` run on a context whose kernel has another socket table `S` (`lift S`) agrees with `ms` on the
context itself (`TF`): the same error, or the same value with the lifted final context. `TF` also
carries the caller's selection and the task rows of a reference kernel `k0`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
open LinuxUser LinuxUser.Syscalls

/-- The context with the socket table `S`. -/
def lift (S : SocketTable) (c : Context) : Context := {c with kernel := {c.kernel with sockets := S}}

def liftPair {α : Type} (S : SocketTable) (p : α × Context) : α × Context := (p.1, lift S p.2)

/-- The caller's selection, the task rows, descriptor tables, open descriptions and KVM objects
of `k0`. -/
def Rows (k0 k : KernelData) : Prop :=
  k.current = k0.current ∧ k.tasks = k0.tasks ∧ k.fileTables = k0.fileTables ∧
    k.openFiles = k0.openFiles ∧ k.drivers.kvm = k0.drivers.kvm

theorem Rows.refl (k : KernelData) : Rows k k := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Rows.trans {a b c : KernelData} (ab : Rows a b) (bc : Rows b c) : Rows a c :=
  ⟨bc.1.trans ab.1,bc.2.1.trans ab.2.1,bc.2.2.1.trans ab.2.2.1,bc.2.2.2.1.trans ab.2.2.2.1,
    bc.2.2.2.2.trans ab.2.2.2.2⟩

/-- `mj` on the context with socket table `S` runs as `ms` on the context itself, from any state
whose kernel satisfies `F`, which `ms` keeps. -/
def TF (F : KernelData → Prop) (S : SocketTable) {α : Type} (mj ms : SysM α) : Prop :=
  ∀ c, F c.kernel → mj.run (lift S c) = (ms.run c).map (liftPair S) ∧
    ∀ x c', ms.run c = .ok (x,c') → F c'.kernel

/-- `F` survives every change outside the rows. -/
def Closed (F : KernelData → Prop) : Prop := ∀ {k k'}, F k → Rows k k' → F k'

theorem Closed.rows (k0 : KernelData) : Closed (Rows k0) := fun h r => h.trans r

variable {F : KernelData → Prop} {S : SocketTable}

theorem tf_pure {α : Type} (a : α) : TF F S (Pure.pure a : SysM α) (Pure.pure a) :=
  fun _ rows => ⟨rfl,fun _ _ ran => by cases ran; exact rows⟩

theorem tf_throw {α : Type} (e : Stop) : TF F S (throw e : SysM α) (throw e) :=
  fun _ _ => ⟨rfl,fun _ _ ran => by cases ran⟩

theorem tf_bind {α β : Type} {mj ms : SysM α} {fj fs : α → SysM β} (first : TF F S mj ms)
    (next : ∀ a, TF F S (fj a) (fs a)) : TF F S (mj >>= fj) (ms >>= fs) := by
  intro c rows
  obtain ⟨eq,keep⟩ := first c rows
  rw [StateT.run_bind,StateT.run_bind,eq]
  cases ran : ms.run c with
  | error e => exact ⟨rfl,fun _ _ h => by cases h⟩
  | ok p =>
    obtain ⟨a,c1⟩ := p
    exact next a c1 (keep a c1 ran)

theorem tf_throw_bind {α β : Type} (e : Stop) (fj fs : α → SysM β) :
    TF F S (throw e >>= fj) (throw e >>= fs) :=
  fun _ _ => ⟨rfl,fun _ _ ran => by cases ran⟩

theorem tf_get_bind {β : Type} {fj fs : Context → SysM β}
    (next : ∀ c, F c.kernel → TF F S (fj (lift S c)) (fs c)) :
    TF F S (get >>= fj) (get >>= fs) := by
  intro c rows
  simp only [StateT.run_bind,StateT.run_get,pure_bind]
  exact next c rows c rows

theorem tf_get_same {β : Type} {f : Context → SysM β} (same : ∀ c, f (lift S c) = f c)
    (next : ∀ c, F c.kernel → TF F S (f c) (f c)) : TF F S (get >>= f) (get >>= f) :=
  tf_get_bind fun c rows => by rw [same c]; exact next c rows

theorem tf_ite {α : Type} (p : Prop) [Decidable p] {aj a2 bj b2 : SysM α} (yes : TF F S aj a2)
    (no : TF F S bj b2) : TF F S (if p then aj else bj) (if p then a2 else b2) := by
  by_cases h : p
  · simp only [h,↓reduceIte]; exact yes
  · simp only [h,↓reduceIte]; exact no

theorem tf_map {α β : Type} (f : α → β) {mj ms : SysM α} (h : TF F S mj ms) :
    TF F S (f <$> mj) (f <$> ms) := by
  intro c rows
  obtain ⟨eq,keep⟩ := h c rows
  rw [StateT.run_map,StateT.run_map,eq]
  cases ran : ms.run c with
  | error e => exact ⟨rfl,fun _ _ h => by cases h⟩
  | ok p => exact ⟨rfl,fun _ _ h => by cases h; exact keep _ _ ran⟩

theorem tf_modify {g : Context → Context} (comm : ∀ c, g (lift S c) = lift S (g c))
    (rows : ∀ c, F c.kernel → F (g c).kernel) : TF F S (modify g) (modify g) := by
  intro c held
  refine ⟨?_,fun _ _ ran => ?_⟩
  · change Except.ok ((),g (lift S c)) = Except.ok ((),lift S (g c))
    rw [comm]
  · cases ran; exact rows c held

theorem tf_setKernel {k : KernelData} (rows : F k) :
    TF F S (setKernel {k with sockets := S}) (setKernel k) := by
  intro c _
  exact ⟨rfl,fun _ _ ran => by cases ran; exact rows⟩

theorem tf_modifyKernel {g : KernelData → KernelData} (comm : ∀ k, g {k with sockets := S} = {g k with sockets := S})
    (rows : ∀ k, F k → F (g k)) : TF F S (modifyKernel g) (modifyKernel g) := by
  unfold LinuxUser.Syscalls.modifyKernel
  refine tf_get_bind fun c held => ?_
  change TF F S (LinuxUser.Syscalls.setKernel (g {c.kernel with sockets := S})) _
  rw [comm]
  exact tf_setKernel (rows _ held)

theorem tf_readAnswer : TF F S readAnswer readAnswer := by
  intro c rows
  rcases c with ⟨k,ans,ev,g,cpu⟩
  cases ans with
  | nil => exact ⟨rfl,fun _ _ h => by cases h⟩
  | cons a rest => exact ⟨rfl,fun _ _ h => by cases h; exact rows⟩

theorem tf_readSucceedsOr (e : Errno) : TF F S (readSucceedsOr e) (readSucceedsOr e) := by
  unfold LinuxUser.Syscalls.readSucceedsOr
  refine tf_bind tf_readAnswer fun a => ?_
  split <;> first | exact tf_pure _ | exact tf_throw _

theorem tf_getAddressSpace : TF F S getAddressSpace getAddressSpace := by
  unfold LinuxUser.Syscalls.getAddressSpace
  refine tf_get_same (fun _ => rfl) fun c _ => ?_
  split <;> first | exact tf_pure _ | exact tf_throw _

theorem tf_getFileTable : TF F S getFileTable getFileTable := by
  unfold LinuxUser.Syscalls.getFileTable
  refine tf_get_same (fun _ => rfl) fun c _ => ?_
  split <;> first | exact tf_pure _ | exact tf_throw _

theorem tf_getCurrent : TF F S getCurrent getCurrent := by
  unfold LinuxUser.Syscalls.getCurrent
  refine tf_get_same (fun _ => rfl) fun c _ => ?_
  split <;> first | exact tf_pure _ | exact tf_throw _

theorem tf_getCurrentTask : TF F S getCurrentTask getCurrentTask := by
  unfold LinuxUser.Syscalls.getCurrentTask
  refine tf_get_same (fun _ => rfl) fun c _ => ?_
  split <;> first | exact tf_pure _ | exact tf_throw _

/-! ## Kernel functions that neither read nor write sockets -/

theorem grow_lift (k : KernelData) (sid : AddressSpaceId) (start count : Nat) p kind :
    StackGrowth.grow {k with sockets := S} sid start count p kind =
      {StackGrowth.grow k sid start count p kind with sockets := S} := by
  unfold StackGrowth.grow
  split <;> rfl

theorem grow_rows (k : KernelData) (sid : AddressSpaceId) (start count : Nat) p kind :
    Rows k (StackGrowth.grow k sid start count p kind) := by
  unfold StackGrowth.grow
  split <;> exact Rows.refl _

theorem copyFilePage_lift (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    ({k with sockets := S} : KernelData).copyFilePage sid page =
      (k.copyFilePage sid page).map fun k' => {k' with sockets := S} := by
  unfold KernelData.copyFilePage
  have sp : ({k with sockets := S} : KernelData).space? sid = k.space? sid := rfl
  rw [sp]
  cases k.space? sid with
  | none => rfl
  | some space =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases space.copyFilePage k.backing page with
    | none => rfl
    | some r => rfl

theorem copyFilePage_rows {k k' : KernelData} {sid : AddressSpaceId} {page : Nat}
    (h : k.copyFilePage sid page = some k') : Rows k k' := by
  unfold KernelData.copyFilePage at h
  cases hs : k.space? sid with
  | none => rw [hs] at h; cases h
  | some space =>
    rw [hs] at h
    simp only [Option.bind_eq_bind,Option.bind_some] at h
    cases hc : space.copyFilePage k.backing page with
    | none => rw [hc] at h; cases h
    | some r =>
      rw [hc] at h
      cases h
      exact Rows.refl _

theorem copyFilePagesGo_lift (sid : AddressSpaceId) (k : KernelData) (page pages : Nat) :
    KernelData.copyFilePages.go sid {k with sockets := S} page pages =
      {KernelData.copyFilePages.go sid k page pages with sockets := S} := by
  induction pages generalizing k page with
  | zero => rfl
  | succ n ih =>
    rw [KernelData.copyFilePages.go,KernelData.copyFilePages.go]
    have sp : ({k with sockets := S} : KernelData).space? sid = k.space? sid := rfl
    rw [sp,copyFilePage_lift]
    by_cases a : (!AddressSpace.isUserAddress (page * KernelData.pageSize)) = true
    · simp only [a,↓reduceIte]
    · simp only [a,Bool.false_eq_true,↓reduceIte]
      cases (k.space? sid).bind (·.mapping? page) with
      | none => rfl
      | some m =>
        by_cases b : (!m.kernelAllows .write) = true
        · simp only [b,↓reduceIte]
        · simp only [b,Bool.false_eq_true,↓reduceIte]
          cases k.copyFilePage sid page with
          | none => exact ih k (page + 1)
          | some k' => exact ih k' (page + 1)

theorem copyFilePagesGo_rows (sid : AddressSpaceId) (k : KernelData) (page pages : Nat) :
    Rows k (KernelData.copyFilePages.go sid k page pages) := by
  induction pages generalizing k page with
  | zero => exact Rows.refl _
  | succ n ih =>
    unfold KernelData.copyFilePages.go
    split
    · exact Rows.refl _
    · split
      · exact Rows.refl _
      · split
        · exact Rows.refl _
        · cases hc : k.copyFilePage sid page with
          | none => exact ih k (page + 1)
          | some k' => exact (copyFilePage_rows hc).trans (ih k' (page + 1))

theorem copyFilePages_lift (k : KernelData) (sid : AddressSpaceId) (address length : Nat) :
    ({k with sockets := S} : KernelData).copyFilePages sid address length =
      {k.copyFilePages sid address length with sockets := S} := by
  unfold KernelData.copyFilePages
  split
  · rfl
  · exact copyFilePagesGo_lift sid k _ _

theorem copyFilePages_rows (k : KernelData) (sid : AddressSpaceId) (address length : Nat) :
    Rows k (k.copyFilePages sid address length) := by
  unfold KernelData.copyFilePages
  split
  · exact Rows.refl _
  · exact copyFilePagesGo_rows sid k _ _

theorem copyToUser_lift (k : KernelData) (address : Nat) (bytes : List UInt8) :
    ({k with sockets := S} : KernelData).copyToUser address bytes =
      (k.copyToUser address bytes).map fun k' => {k' with sockets := S} := by
  unfold KernelData.copyToUser
  have ct : ({k with sockets := S} : KernelData).currentTask? = k.currentTask? := rfl
  rw [ct]
  cases k.currentTask? with
  | none => rfl
  | some task =>
    simp only [Option.bind_eq_bind,Option.bind_some,copyFilePages_lift]
    have cs : ({k.copyFilePages task.space address bytes.length with sockets := S} : KernelData).currentSpace? =
        (k.copyFilePages task.space address bytes.length).currentSpace? := rfl
    rw [cs]
    cases (k.copyFilePages task.space address bytes.length).currentSpace? with
    | none => rfl
    | some space =>
      simp only [Option.bind_some]
      cases space.writeBytes (k.copyFilePages task.space address bytes.length).backing address bytes with
      | none => rfl
      | some b => rfl

theorem copyToUser_rows {k k' : KernelData} {address : Nat} {bytes : List UInt8}
    (h : k.copyToUser address bytes = some k') : Rows k k' := by
  unfold KernelData.copyToUser at h
  cases ht : k.currentTask? with
  | none => rw [ht] at h; cases h
  | some task =>
    simp only [ht,Option.bind_eq_bind,Option.bind_some] at h
    cases hs : (k.copyFilePages task.space address bytes.length).currentSpace? with
    | none => rw [hs] at h; cases h
    | some space =>
      rw [hs] at h
      simp only [Option.bind_some] at h
      cases hb : space.writeBytes (k.copyFilePages task.space address bytes.length).backing address bytes with
      | none => rw [hb] at h; cases h
      | some b =>
        rw [hb] at h
        cases h
        exact copyFilePages_rows k task.space address bytes.length


/-! ## Walking handler programs -/

theorem tf_forIn {α β : Type} (xs : List α) (b : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x b, TF F S (f x b) (f x b)) : TF F S (forIn xs b f) (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact tf_pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine tf_bind (each x b) fun r => ?_
    cases r with
    | done b' => exact tf_pure _
    | yield b' => exact ih b'

theorem tf_modifyGrowths (g : Option (List (AddressSpaceId × Nat))) :
    TF F S (_root_.modify fun c : Context => ({c with failedGrowths := g} : Context))
      (_root_.modify fun c : Context => ({c with failedGrowths := g} : Context)) :=
  tf_modify (fun _ => rfl) (fun _ h => h)

macro "tf_step" : tactic => `(tactic| first
  | with_reducible exact tf_pure _
  | with_reducible exact tf_throw _
  | with_reducible exact tf_readAnswer
  | with_reducible exact tf_readSucceedsOr _
  | with_reducible exact tf_getAddressSpace
  | with_reducible exact tf_getFileTable
  | with_reducible exact tf_getCurrent
  | with_reducible exact tf_getCurrentTask
  | with_reducible exact tf_modifyGrowths _
  | ((with_reducible refine tf_get_same ?_ (fun _ _ => ?_)); · exact fun _ => rfl)
  | with_reducible refine tf_forIn _ _ _ (fun _ _ => ?_)
  | with_reducible refine tf_map _ ?_
  | with_reducible exact tf_throw_bind _ _ _
  | with_reducible refine tf_bind ?_ (fun _ => ?_)
  | with_reducible refine tf_ite _ ?_ ?_
  | split
  | dsimp only)

theorem tf_peekAnswer : TF F S peekAnswer? peekAnswer? := by
  unfold LinuxUser.Syscalls.peekAnswer?
  repeat' tf_step

theorem tf_peekError : TF F S peekError? peekError? := by
  unfold LinuxUser.Syscalls.peekError?
  repeat' first | with_reducible exact tf_peekAnswer | tf_step

expose_eqn LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor as checkStackGrowthFor_eq

theorem tf_checkStackGrowthFor (task : Task) (acc : AddressSpace.Access) (address length : Nat) :
    TF F S ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) task acc address length)
      ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor) task acc address length) := by
  rw [checkStackGrowthFor_eq]
  repeat' tf_step

theorem tf_checkUserAccessFor (task : Task) (acc : AddressSpace.Access) (address length : Nat) :
    TF F S (checkUserAccessFor task acc address length) (checkUserAccessFor task acc address length) := by
  unfold LinuxUser.Syscalls.checkUserAccessFor
  repeat' first | with_reducible exact tf_checkStackGrowthFor _ _ _ _ | tf_step

theorem tf_checkUserAccess (acc : AddressSpace.Access) (address length : Nat) :
    TF F S (checkUserAccess acc address length) (checkUserAccess acc address length) := by
  unfold LinuxUser.Syscalls.checkUserAccess
  repeat' first | with_reducible exact tf_checkUserAccessFor _ _ _ _ | tf_step

theorem tf_checkShortCopyFault (count reachable : Nat) :
    TF F S (checkShortCopyFault count reachable) (checkShortCopyFault count reachable) := by
  unfold LinuxUser.Syscalls.checkShortCopyFault
  repeat' tf_step

theorem tf_readUserBytes (address : BitVec 64) (count : Nat) :
    TF F S (readUserBytes address count) (readUserBytes address count) := by
  unfold LinuxUser.Syscalls.readUserBytes
  repeat' first | with_reducible exact tf_checkUserAccess _ _ _ | tf_step

theorem tf_writeUserBytesEnd (closed : Closed F) (address : BitVec 64) (bytes : List UInt8) (count : Nat)
    (full : Bool) :
    TF F S (writeUserBytesEnd address bytes count full) (writeUserBytesEnd address bytes count full) := by
  unfold LinuxUser.Syscalls.writeUserBytesEnd
  dsimp only
  refine tf_ite _ (tf_bind (tf_checkUserAccess _ _ _) fun _ => ?_) ?_
  all_goals
    refine tf_get_bind fun c held => ?_
    dsimp only [lift]
    refine tf_bind tf_getAddressSpace fun space => ?_
    refine tf_ite _ (by repeat' tf_step) ?_
    refine tf_ite _ (by repeat' tf_step) ?_
    rw [copyToUser_lift]
    cases h : c.kernel.copyToUser address.toNat (List.take count bytes) with
    | none => exact tf_throw _
    | some k' =>
      dsimp only [Option.map_some]
      refine tf_bind (tf_checkShortCopyFault _ _) fun _ => ?_
      exact tf_bind (tf_setKernel (closed held (copyToUser_rows h))) fun _ => tf_pure _

theorem tf_scatterWithCount (closed : Closed F) (buffers : List UserBuffer) (bytes : List UInt8) {count : Nat} :
    TF F S (Files.scatterWithCount buffers bytes count) (Files.scatterWithCount buffers bytes count) := by
  unfold LinuxUser.Syscalls.Files.scatterWithCount
  repeat' first | with_reducible exact tf_writeUserBytesEnd closed _ _ _ _ | tf_step

theorem tf_copyIovecsLoop (vector : Nat) (n : Nat) (copied : List Files.Iovec) :
    TF F S (Files.copyIovecs.loop vector n copied) (Files.copyIovecs.loop vector n copied) := by
  induction n generalizing copied with
  | zero => exact tf_pure _
  | succ n ih =>
    unfold Files.copyIovecs.loop
    repeat' (first | with_reducible exact tf_readUserBytes _ _ | with_reducible exact tf_checkUserAccess _ _ _ |
      with_reducible exact ih _ | tf_step)

theorem tf_copyIovecs (vector count : Nat) :
    TF F S (Files.copyIovecs vector count) (Files.copyIovecs vector count) := by
  unfold LinuxUser.Syscalls.Files.copyIovecs
  repeat' first | with_reducible exact tf_copyIovecsLoop _ _ _ | tf_step

theorem tf_allocationRead (count : Nat) :
    TF F S (Files.IovecAllocationChoice.read count) (Files.IovecAllocationChoice.read count) := by
  unfold LinuxUser.Syscalls.Files.IovecAllocationChoice.read
  repeat' first | with_reducible exact tf_peekError | tf_step

theorem tf_importUserIovecs (vector : BitVec 64) (count : Nat) :
    TF F S (Files.importUserIovecs vector count) (Files.importUserIovecs vector count) := by
  unfold LinuxUser.Syscalls.Files.importUserIovecs
  repeat' first | with_reducible exact tf_copyIovecs _ _ | with_reducible exact tf_allocationRead _ | tf_step

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.NetworkReadNet
