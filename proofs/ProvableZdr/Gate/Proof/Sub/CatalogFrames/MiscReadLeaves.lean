import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscLeaves
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KvmLeaves

/-! # Subroutines of `read` and `readv` in the tty and `SN` walks

`read`'s file and tty targets work from the kernel snapshot taken at the start
(`Read.executeFile`, `Read.executeTty` take it as an implicit argument); their lemmas take the
relation from the origin to that snapshot. An eventfd or timerfd read replaces its description's
target by another of the same kind, which keeps `VM.NoKvm` (`noKvm_insertOpenFile`,
`noKvm_modifyOpenFile`). On main (lean-x86) the only socket receive is AF_VSOCK's. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-! ## `VM.NoKvm` across a description's new target -/

theorem noKvm_insertOpenFile {k : KernelData} (free : VM.NoKvm k) (id : OpenFileId) (file : OpenFile)
    (target : ∀ o, file.target ≠ .driver (.kvm o)) :
    VM.NoKvm { k with openFiles := k.openFiles.insert id file } := by
  refine ⟨?_, free.vms⟩
  intro id' file' found o
  simp only [OpenFileTable.insert, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at found
  split at found
  · cases found
    exact target o
  · exact free.files id' file' (by simpa only [Std.TreeMap.get?_eq_getElem?] using found) o

theorem noKvm_modifyOpenFile {k : KernelData} (free : VM.NoKvm k) (id : OpenFileId)
    (g : OpenFile → OpenFile) (target : ∀ f o, (g f).target ≠ .driver (.kvm o)) :
    VM.NoKvm { k with openFiles.openFiles := k.openFiles.openFiles.modify id g } := by
  refine ⟨?_, free.vms⟩
  intro id' file' found o
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_modify] at found
  split at found
  · obtain ⟨f, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact target f o
  · exact free.files id' file' (by simpa only [Std.TreeMap.get?_eq_getElem?] using found) o

theorem SN.insertOpenFile (k : KernelData) (id : OpenFileId) (file : OpenFile)
    (target : ∀ o, file.target ≠ .driver (.kvm o)) :
    SN k { k with openFiles := k.openFiles.insert id file } :=
  SN.of_files rfl rfl rfl fun free => noKvm_insertOpenFile free id file target

theorem SN.modifyOpenFile (k : KernelData) (id : OpenFileId) (g : OpenFile → OpenFile)
    (target : ∀ f o, (g f).target ≠ .driver (.kvm o)) :
    SN k { k with openFiles.openFiles := k.openFiles.openFiles.modify id g } :=
  SN.of_files rfl rfl rfl fun free => noKvm_modifyOpenFile free id g target

/-! ## A copy-out, then the description's offset or the tty's state

`read`'s file target copies out from the snapshot and sets the offset of the description the
snapshot holds; its tty target copies out and replaces the tty the snapshot holds by the result
of `Tty.readInput`, which keeps the output (`tty_readInput_output`). -/

theorem TtyKept.copyRet {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (copied : k.copyToUser addr bytes = some u) (r : BitVec 64) :
    TtyKept k (Syscalls.Effect.returning r u).kernel :=
  TtyKept.copyToUser copied

theorem TtyKept.copyThenOffset {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (copied : k.copyToUser addr bytes = some u) (r : BitVec 64) (id : OpenFileId) (file : OpenFile)
    (offset : Nat) : TtyKept k (Syscalls.Effect.returning r (u.setOpenFileOffset id file offset)).kernel :=
  (TtyKept.copyToUser copied).trans (TtyKept.same rfl)

theorem TtyKept.copyThenTty {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (copied : k.copyToUser addr bytes = some u) {id : TtyId} {t t' : Tty} {r c : Nat}
    {out : List UInt8} (found : k.tty? id = some t) (read : t.readInput r c = some (out, t'))
    (res : BitVec 64) : TtyKept k (Syscalls.Effect.returning res (u.modifyTty id fun _ => t')).kernel := by
  have cu := TtyKept.copyToUser copied
  have keep := tty_readInput_output read
  intro x
  have cx := cu x
  show ((u.modifyTty id fun _ => t').tty? x).map Tty.output = (k.tty? x).map Tty.output
  simp only [KernelData.tty?, KernelData.modifyTty, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify] at cx found ⊢
  by_cases he : id = x
  · subst he
    simp only [Nat.compare_eq_eq.mpr rfl, ite_true]
    rw [found] at cx ⊢
    cases hu : u.ttys[id]? with
    | none => rw [hu] at cx; simp at cx
    | some w => simp [keep]
  · have hne : compare id x ≠ .eq := fun hc => he (Nat.compare_eq_eq.mp hc)
    rw [if_neg hne]
    exact cx

theorem SN.copyRet {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (copied : k.copyToUser addr bytes = some u) (r : BitVec 64) :
    SN k (Syscalls.Effect.returning r u).kernel :=
  SN.copyToUser copied

/-- A copy-out, then the new offset of a description the copy's source kernel holds. -/
theorem SN.copyThenOffset {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (copied : k.copyToUser addr bytes = some u) {id : OpenFileId} {file : OpenFile}
    (present : k.openFiles.openFiles.get? id = some file) (r : BitVec 64) (offset : Nat) :
    SN k (Syscalls.Effect.returning r (u.setOpenFileOffset id file offset)).kernel := by
  have o := Kept.Others.of_stores (StoreEdits.copy copied)
  refine (SN.copyToUser copied).trans (SN.of_files rfl rfl rfl fun free => ?_)
  exact noKvm_setOffset free (by rw [o.openFiles]; exact present) offset

theorem SN.copyThenTty {k u : KernelData} {addr : Nat} {bytes : List UInt8}
    (copied : k.copyToUser addr bytes = some u) (res : BitVec 64) (id : TtyId) (f : Tty → Tty) :
    SN k (Syscalls.Effect.returning res (u.modifyTty id f)).kernel :=
  (SN.copyToUser copied).trans (SN.of_fields rfl rfl rfl rfl rfl)

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show SN _ _); first
    | (exact SN.insertOpenFile _ _ _ (by intro _ h; cases h))
    | (exact SN.modifyOpenFile _ _ _ (by intro _ _ h; cases h))
    | (exact SN.copyThenOffset (by assumption) (Files.DescriptorContext.openFilePresent _) _ _)
    | (exact SN.copyThenTty (by assumption) _ _ _)
    | (exact SN.copyRet (by assumption) _)))

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TtyKept _ _); first
    | (exact TtyKept.copyThenOffset (by assumption) _ _ _ _)
    | (exact TtyKept.copyThenTty (by assumption) (by assumption) (by assumption) _)
    | (exact TtyKept.copyRet (by assumption) _)))

/-! ## The descriptor's own state -/

set_option maxHeartbeats 4000000 in
theorem tk_eventfdRead a b c d e : Walk.Act TtyKept (Eventfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Eventfd.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_eventfdRead a b c d e : Walk.Act SN (Eventfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Eventfd.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem tk_timerfdRead a b c d e : Walk.Act TtyKept (Timerfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Timerfd.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_timerfdRead a b c d e : Walk.Act SN (Timerfd.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Timerfd.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem tk_pipeRead a b c d e : Walk.Act TtyKept (Pipe.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Pipe.read; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_pipeRead a b c d e : Walk.Act SN (Pipe.read a b c d e) :=
  Walk.Act.of_from fun _ => by unfold Pipe.read; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (tk_eventfdRead _ _ _ _ _)
    | with_reducible exact Walk.From.of_act (sn_eventfdRead _ _ _ _ _)
    | with_reducible exact Walk.From.of_act (tk_timerfdRead _ _ _ _ _)
    | with_reducible exact Walk.From.of_act (sn_timerfdRead _ _ _ _ _)
    | with_reducible exact Walk.From.of_act (tk_pipeRead _ _ _ _ _)
    | with_reducible exact Walk.From.of_act (sn_pipeRead _ _ _ _ _))

/-! ## File and tty targets, from the snapshot -/

set_option maxHeartbeats 4000000 in
theorem from_readFileTk {k kernel : KernelData} (hk : TtyKept k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c : From TtyKept k (Files.Read.executeFile d s b c) := by
  unfold Files.Read.executeFile; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_readFileSn {k kernel : KernelData} (hk : SN k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) s b c : From SN k (Files.Read.executeFile d s b c) := by
  unfold Files.Read.executeFile; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_readTtyTk {k kernel : KernelData} (hk : TtyKept k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) t h a s b c :
    From TtyKept k (Files.Read.executeTty d t h a s b c) := by
  unfold Files.Read.executeTty; repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem from_readTtySn {k kernel : KernelData} (hk : SN k kernel) {table : FileTable}
    (d : Files.DescriptorContext kernel table) t h a s b c :
    From SN k (Files.Read.executeTty d t h a s b c) := by
  unfold Files.Read.executeTty; repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_readFileTk (by assumption) _ _ _ _
    | with_reducible exact from_readFileSn (by assumption) _ _ _ _
    | with_reducible exact from_readTtyTk (by assumption) _ _ _ _ _ _ _
    | with_reducible exact from_readTtySn (by assumption) _ _ _ _ _ _ _)

/-! ## Socket receives -/

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
