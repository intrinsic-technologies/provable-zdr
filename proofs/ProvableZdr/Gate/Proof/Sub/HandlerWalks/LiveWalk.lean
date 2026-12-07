import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SealedNoKvm
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.LiveRelease
import ProvableZdr.Gate.Proof.Machine.ChildPipe
import ProvableZdr.Gate.LinuxLemmas.UserMemory

/-! # Walking a handler for `PipeFrame`

The leaves of the walker (`hwalk`) for `PipeFrame`: kernel stores, stack growth and
task updates keep both tables; a description release keeps the frame (`LiveRelease`); a new
description names no pipe, or a pipe the kernel names; a description of the kernel gets another
offset or status; a pipe is inserted or its queue replaced. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.Sub.CatalogFrames ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

namespace PipeFrame
variable {k u : KernelData}

theorem of_stores (h : StoreEdits k u) : PipeFrame k u :=
  have o := Kept.Others.of_stores h
  same o.pipes (congrArg OpenFileTable.openFiles o.openFiles)

theorem copyToUser {addr bytes} (copied : k.copyToUser addr bytes = some u) : PipeFrame k u :=
  of_stores (StoreEdits.copy copied)

theorem copyFilePage_eq {id n} (copied : k.copyFilePage id n = some u) : PipeFrame k u :=
  of_stores (StoreEdits.page copied)

theorem copyFilePage (k : KernelData) (id : AddressSpaceId) (n : Nat) :
    PipeFrame k ((k.copyFilePage id n).getD k) := by
  cases copied : k.copyFilePage id n with
  | none => exact refl k
  | some u => exact copyFilePage_eq copied

theorem copyFilePages (k : KernelData) (id : AddressSpaceId) (addr n : Nat) :
    PipeFrame k (k.copyFilePages id addr n) := of_stores (StoreEdits.pages k id addr n)

theorem failedStore (k : KernelData) (addr n : Nat) : PipeFrame k (k.failedStore addr n) :=
  of_stores (StoreEdits.failedStore k addr n)

theorem grow (k : KernelData) (id : AddressSpaceId) (start count : Nat)
    (perm : AddressSpace.Permissions) (kind : AddressSpace.BackingKind) :
    PipeFrame k (StackGrowth.grow k id start count perm kind) := by
  unfold StackGrowth.grow
  split <;> exact same

theorem setSignalMask (k : KernelData) (tid mask) : PipeFrame k (k.setSignalMask tid mask) := by
  have h := setSignalMask_fields k tid mask
  simp only [fieldsOf, Prod.mk.injEq] at h
  exact same h.2.2.2.2.1 (congrArg OpenFileTable.openFiles h.2.2.2.2.2.1)

/-- Installing a description that names no pipe. -/
theorem installPlain (k : KernelData) (table : FileTableId) (fd : DescriptorNumber) (f : OpenFile)
    (flag : Bool) (plain : ∀ p, f.target ≠ .pipe p) : PipeFrame k (k.installOpenFile table fd f flag) := by
  refine of_opened rfl (fun {id g p} got t => ?_)
  rw [openFiles_installOpenFile] at got
  split at got
  · cases got; exact (plain p t).elim
  · exact got

/-- A copy-out from a snapshot, then a description of the snapshot gets another offset. -/
theorem copyThenOffset {addr : Nat} {bytes : List UInt8} (copied : k.copyToUser addr bytes = some u)
    {id : OpenFileId} {g : OpenFile} (present : k.openFiles.openFiles.get? id = some g) (offset : Nat) :
    PipeFrame k (u.setOpenFileOffset id g offset) := by
  have o := Kept.Others.of_stores (StoreEdits.copy copied)
  refine (copyToUser copied).trans (setOpenFileOffset ?_ offset)
  rw [o.openFiles]; exact present

theorem copyThenOffsetRet {addr : Nat} {bytes : List UInt8} (copied : k.copyToUser addr bytes = some u)
    {id : OpenFileId} {g : OpenFile} (present : k.openFiles.openFiles.get? id = some g) (offset : Nat)
    (r : BitVec 64) :
    PipeFrame k (Syscalls.Effect.returning r (u.setOpenFileOffset id g offset)).kernel :=
  copyThenOffset copied present offset

theorem copyRet {addr : Nat} {bytes : List UInt8} (copied : k.copyToUser addr bytes = some u)
    (r : BitVec 64) : PipeFrame k (Syscalls.Effect.returning r u).kernel :=
  copyToUser copied

/-! ### The same leaves over an inner kernel the walk relates first -/

theorem installPlain_after {m : KernelData} {table : FileTableId} {fd : DescriptorNumber} {f : OpenFile}
    {flag : Bool} (plain : ∀ p, f.target = .pipe p → False) (h : PipeFrame k m) :
    PipeFrame k (m.installOpenFile table fd f flag) := h.trans (installPlain m table fd f flag plain)

theorem insertPlain_after {m : KernelData} {id : OpenFileId} {f : OpenFile} (plain : ∀ p, f.target = .pipe p → False)
    (h : PipeFrame k m) : PipeFrame k { m with openFiles := m.openFiles.insert id f } :=
  h.trans (insertPlain m id f plain)

theorem insertPlain_after' {m : KernelData} {id : OpenFileId} {f : OpenFile} (plain : ∀ p, f.target = .pipe p → False)
    (h : PipeFrame k m) : PipeFrame k { m with openFiles.openFiles := m.openFiles.openFiles.insert id f } :=
  h.trans (insertNamed m id f (fun p t => (plain p t).elim))

theorem insertPipe_after {m : KernelData} {id : PipeId} {pipe : Pipe} (h : PipeFrame k m) :
    PipeFrame k { m with pipes := m.pipes.insert id pipe } := h.trans (insertPipe m id pipe)

theorem mapEpolls_after {m : KernelData} {g : Epoll.State → Epoll.State} (h : PipeFrame k m) :
    PipeFrame k { m with openFiles := m.openFiles.mapEpolls g } := h.trans (mapEpolls m g)

theorem erase_after {m : KernelData} {x : OpenFileId} (h : PipeFrame k m) :
    PipeFrame k { m with openFiles := m.openFiles.erase x } := h.trans (erase m x)

theorem dropUnopenedPipes_after {m : KernelData} (h : PipeFrame k m) : PipeFrame k m.dropUnopenedPipes :=
  h.trans (dropUnopenedPipes m)

/-- `KernelData.releaseOpenFile` is pure (lean-x86): `close` and `dup2` install
`releaseOpenFile` of a table update with `applyRelease`. -/
theorem releaseOpenFile_after {m : KernelData} {x : OpenFileId} (h : PipeFrame k m) :
    PipeFrame k (m.releaseOpenFile x) := h.trans (releaseOpenFilePure m x)

end PipeFrame

/-! ## The walk -/

/-- A leaf `PipeFrame a u` where an equation `f m … = some (… u …)` produced `u`. -/
macro "pf_eq" t:term : tactic =>
  `(tactic| with_reducible refine PipeFrame.trans ?_ ($t (by with_reducible assumption)))

/-- The relation's closers for `PipeFrame k u`. -/
macro "pf_base" : tactic => `(tactic| first
  | with_reducible exact PipeFrame.refl _
  | pf_eq PipeFrame.copyToUser
  | pf_eq PipeFrame.copyFilePage_eq
  | with_reducible exact PipeFrame.copyFilePage _ _ _
  | with_reducible exact PipeFrame.copyFilePages _ _ _ _
  | with_reducible exact PipeFrame.failedStore _ _ _
  | with_reducible exact PipeFrame.grow _ _ _ _ _ _
  | with_reducible exact PipeFrame.setSignalMask _ _ _
  | with_reducible exact PipeFrame.releaseOpenFilePure _ _
  | (with_reducible refine PipeFrame.releaseOpenFile_after ?_)
  | pf_eq PipeFrame.releaseOpenFileCheckedPure
  | pf_eq PipeFrame.releaseOpenFile
  | pf_eq PipeFrame.releaseOpenFileChecked
  | pf_eq PipeFrame.releaseOpenFilesChecked
  | pf_eq PipeFrame.releaseSocket
  | pf_eq PipeFrame.setDgramPeer
  | pf_eq PipeFrame.unixSocketWriteSpace
  | pf_eq PipeFrame.dequeueRecord
  | pf_eq PipeFrame.dequeueStreamChunk
  | with_reducible exact PipeFrame.notifyPipeReaders _ _ _
  | with_reducible exact PipeFrame.notifyPipeWriters _ _ _
  | with_reducible exact PipeFrame.notifySocket _ _ _
  | with_reducible exact PipeFrame.notifyReady _ _ _
  | with_reducible exact PipeFrame.notifyTty _ _ _
  | with_reducible exact PipeFrame.wakeSocketPeerWait _ _ _
  | with_reducible exact PipeFrame.mapEpolls _ _
  | with_reducible exact PipeFrame.erase _ _
  | with_reducible exact PipeFrame.dropUnopenedPipes _
  | with_reducible exact PipeFrame.releasedFileResources _ _
  | with_reducible exact PipeFrame.insertPipe _ _ _
  | with_reducible exact PipeFrame.setOpenFileOffset (Files.DescriptorContext.openFilePresent _) _
  | with_reducible exact PipeFrame.setOpenFileOffset (by assumption) _
  | (with_reducible refine PipeFrame.installPlain _ _ _ _ _ ?_; intro _ h; cases h)
  | (with_reducible refine PipeFrame.installPlain_after (by intro _ h; cases h) ?_)
  | (with_reducible refine PipeFrame.insertPlain_after (by intro _ h; cases h) ?_)
  | (with_reducible refine PipeFrame.insertPlain_after' (by intro _ h; cases h) ?_)
  | (with_reducible refine PipeFrame.insertPipe_after ?_)
  | (with_reducible refine PipeFrame.mapEpolls_after ?_)
  | (with_reducible refine PipeFrame.erase_after ?_)
  | (with_reducible refine PipeFrame.dropUnopenedPipes_after ?_)
  | (with_reducible refine PipeFrame.insertPlain _ _ _ ?_; intro _ h; cases h)
  | (with_reducible refine PipeFrame.insertNamed _ _ _ ?_; intro _ h; cases h)
  | (with_reducible refine PipeFrame.modifyOpenFile _ _ _ ?_; intro _ _ h; cases h)
  | (refine PipeFrame.same ?_ ?_ <;> (ttys_eq; done)))

/-- Close `PipeFrame k u` by unfolding the update; results of `Option` and `Except` computations
are introduced with their equations. -/
macro "pf_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | pf_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; pf_base)
  | ((with_reducible show Walk.ExP _ _); intro _ _; (try dsimp only); pf_base)
  | ((with_reducible show Walk.OptP _ _); intro _ _; (try dsimp only); pf_base)
  | ((with_reducible show Walk.ExP _ _); rintro ⟨_, _⟩ _; (try dsimp only); pf_base)
  | ((with_reducible show Walk.OptP _ _); rintro ⟨_, _⟩ _; (try dsimp only); pf_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeFrame _ _); pf_leaf; done))

theorem pf_from_growing {k : KernelData} {α : Type} {body : SysM α} (hb : From PipeFrame k body) :
    From PipeFrame k (growingStacks body) :=
  Walk.From.growing (fun _ _ _ _ _ _ => PipeFrame.grow _ _ _ _ _ _) hb

macro_rules | `(tactic| hwalk_lemma) => `(tactic| with_reducible refine pf_from_growing ?_)

theorem pf_growing {α : Type} {body : SysM α} (h : Walk.Act PipeFrame body) :
    Walk.Act PipeFrame (growingStacks body) :=
  act_growing (fun _ _ _ _ _ _ => PipeFrame.grow _ _ _ _ _ _) h

/-! ## Shared subroutines -/

set_option maxHeartbeats 1000000 in
theorem pf_writeUserScalar (n a v) : Walk.Act PipeFrame ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n a v) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pf_writeUserScalar _ _ _))

set_option maxHeartbeats 1000000 in
theorem pf_writeUserBytesWithCount (a bs n full) :
    Walk.Act PipeFrame (writeUserBytesWithCount a bs n full) :=
  Walk.Act.of_from fun _ => by repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact Walk.From.of_act (pf_writeUserBytesWithCount _ _ _ _))

/-! ## Rows: `lseek`, `close`, `dup2`, `socket` -/

set_option maxHeartbeats 8000000 in
theorem pf_close a : Walk.Act PipeFrame (Files.Close.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
/-- lean-x86: the socket create is `Socket.Create.execute`. -/
theorem pf_socket a : Walk.Act PipeFrame (Socket.Create.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

set_option maxHeartbeats 8000000 in
theorem pf_dup2 a : Walk.Act PipeFrame (Files.Dup2.execute a) :=
  Walk.Act.of_from fun _ => by repeat' hwalk


end ProvableZdr.Gate.Proof.Sub.HandlerWalks.Live
