import ProvableZdr.Llama2c.ReadCheckpoint.FileOffset
import ProvableZdr.Llama2c.BuildTokenizer.BuildOpenSite
import ProvableZdr.Llama2c.ReadCheckpoint.HeaderSource
import ProvableZdr.Llama2c.Musl.Stdio.ReadFileKernelFrame

namespace ProvableZdr.Llama2c.BuildTokenizer.File
open X86 X86.Machine X86Proofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM
open Musl.Stdio Mallocng Spec.Llama2c

/-- Kernel offset in the tokenizer open-file description. This includes
    lookahead held by musl, so it can exceed the decoder's logical cursor. -/
def At (m : KernelData) (tok : FileId) (pos : Nat) : Prop := Llama2c.ReadCheckpoint.FileOffset m 4 tok pos

theorem At.kept {m m' tok pos W} (a : At m tok pos) (f : KeptBytes m m' W) : At m' tok pos :=
  Llama2c.ReadCheckpoint.FileOffset.kept a f

theorem At.afterHeap {m m' tok pos c H depth} (a : At m tok pos) (f : HeapFrame c m m' H depth) : At m' tok pos :=
  Llama2c.ReadCheckpoint.FileOffset.afterHeap a f

theorem At.phase {m m' tok pos tid} (a : At m tok pos) (p : PhaseChanged m m' tid)
    (cur : m.current=some tid) : At m' tok pos :=
  Llama2c.ReadCheckpoint.FileOffset.phase a p cur

private theorem installed {k ckpt tok dst old}
    (res : OpenEntry.Returned k true ckpt tok 4 dst) (table : k.currentFileTable?=some old) : At dst tok 0 := by
  rcases res with ⟨err,eq,_⟩ | ⟨_,_,_,task,t,rfl⟩
  · exact (show ¬Musl.ErrorResult (4:Ptr) by decide) (eq ▸ Musl.errorResult_result err) |>.elim
  · refine ⟨_,⟨k.freshOpenFile,false⟩,OpenLookup.installedTable t table 4 tok,?_,?_⟩
    · change (old.descriptors.insert 4 _).get? 4=_; simp
    · change (k.openFiles.openFiles.insert _ _).get? _=_; simp

/-- A successful tokenizer fopen starts fd 4 at byte zero. This follows the
    actual open, fdopen allocation and list insertion to the public return. -/
theorem afterOpen {a tid o rs H} (run : Fopen.HeapAt a tid o rs H) (token : a.token=true)
    (nonnull : word o.values 0≠0) {old : FileTable} (table : a.caller.mem.currentFileTable?=some old) :
    At o.store a.tokenizer 0 := by
  cases run with
  | denied _ _ null => exact (nonnull null).elim
  | failed _ _ _ _ _ _ _ null => exact (nonnull null).elim
  | @opened e m v inner mid replies H r saved child _ result nz _ store =>
    obtain ⟨k,kernel,back⟩ := r.result
    have active := r.before.current.symm.trans r.current
    have current := (Fopen.memory kernel).1.trans r.current
    have fr := StackWords.save_kept a.caller (OpenEntry.requestSpills a.caller) a.caller.mem
    have start : (Fopen.input a.caller).currentFileTable?=some old := by
      obtain ⟨_,eq⟩ := fr.eq; change (StackWords.save _ _ _).currentFileTable?=_; rw [eq]; exact table
    rw [token] at kernel
    have offset := installed kernel ((Close.phase_table r.before active).trans start)
    have state := ((offset.phase back current).kept child.frame).kept (Fdopen.prefixFrame inner)
    obtain ⟨_,_,heap,_,null|done_⟩ := result
    · exact (nz null.1).elim
    · obtain ⟨_,finish_,_⟩ := done_.frame
      rw [store]; exact (state.afterHeap heap.heap.frame).kept finish_

/-- The actual callback activation refers to the tokenizer inode, catalogued
    pages and offset, even though fread itself passes only the FILE pointer. -/
theorem At.source {a : ReadFile.Activation} {tok pos bytes pages} (fd : a.fd=4)
    (here : At a.caller.mem tok pos) (image : Llama2c.ReadCheckpoint.FileImage a.caller.mem tok pages bytes) :
    a.source.file.file.file=tok ∧ a.source.file.file.openFile.offset=pos ∧ a.size=bytes.length ∧ a.pages=pages :=
  Llama2c.ReadCheckpoint.FileOffset.sourceFields here image (fd ▸ rfl)

end ProvableZdr.Llama2c.BuildTokenizer.File
