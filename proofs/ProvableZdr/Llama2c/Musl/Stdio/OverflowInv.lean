import ProvableZdr.Llama2c.Musl.Stdio.OverflowSetupInv
import ProvableZdr.Llama2c.Musl.Stdio.OverflowWrite
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileInv
import ProvableZdr.Llama2c.Musl.Stdio.OutputWindow

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem BufferedPost.stream {c o kind} (post : BufferedPost c o) (h : BufferedRoom c)
    (rep : FileRep (setup c) (fp c) kind) (which : kind=.stdout ∨ kind=.stderr) :
    FileRep o.store (fp c) kind ∧ pending o.store (fp c)=pending (setup c) (fp c)+1 := by
  have distinct : pos c≠field (setup c) (fp c) 32 64 := fun eq => h.buffer (.inl eq)
  have bounds := rep.writeBounds
  rcases bounds with ⟨_,posZero,endZero⟩|⟨_,_,le,_⟩
  · exact (distinct (posZero.trans endZero.symm)).elim
  · have low : (pos c).toNat<(field (setup c) (fp c) 32 64).toNat := by
      change (pos c).toNat≤_ at le
      exact Nat.lt_of_le_of_ne le (fun eq => distinct (BitVec.eq_of_toNat_eq eq))
    have end_ : field (setup c) (fp c) 32 64≠0 := by intro e; rw [e] at low; exact Nat.not_lt_zero _ low
    have fits : (1 : Ptr).toNat≤(field (setup c) (fp c) 32 64-pos c).toNat := by
      change 1≤_; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt low))]; omega
    have frame : KeptBytes (setup c) o.store (putWrites c) := post.memory ▸ putFrame c
    apply rep.advanceOutput which frame.space (1 : Ptr) end_ fits post.position
    intro off bits nz span away
    have acc := WriteRequest.fileAccessOfSpace h.entry.file (setupFrame c).space
    apply frame.load (acc.readAt off _ span nz).1
    intro w hw; simp only [putWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact acc.apartAt off _ 40 8 span (by decide) nz (by decide) away
    · exact (acc.apartFrame h.file off _ span nz).symm

theorem BufferedPost.preserve {c o fs s H phase} (post : BufferedPost c o) (h : BufferedRoom c) (g : SetupRoom c fs)
    (put : OutputRetained c.mem (fp c) fs (putWrites c)) (inv : StdioInv s (FileHeap.owns H) fs phase c.mem)
    (room : OutputRoom s c.mem 1) : StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨state,cap⟩ := g.preserve h.entry inv room
  have fr : KeptBytes (setup c) o.store (putWrites c) := post.memory ▸ putFrame c
  apply preserveOutput (n:=1) state fr (put.ofSpace (setupFrame c).space) g.stream (fun rep k => (post.stream h rep k).1) _ cap
  rcases g.stream with eq|eq
  · exact (post.stream h (eq ▸ state.staticOut) (.inl rfl)).2
  · exact (post.stream h (eq ▸ state.staticErr) (.inr rfl)).2

structure WriterRoom (c : Call) (first : Bool) (s : Session) (files : List OpenFileSlot) extends SetupRoom c files where
  writer : ∀ v a, Live c v → WriterChild c v (setup c) (WriterCase.caller first a) → WriterCase.ready first a →
    WriterCase.Persistent first a s files

theorem WritePost.preserve {c first o rs fs s H phase} (post : WritePost c first o rs) (h : WriteRoom c first)
    (g : WriterRoom c first s fs) (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem 1) :
    StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨_,_,v,a,mid,live,child,ready,body,_,store,_⟩ := post
  obtain ⟨atMode,cap⟩ := g.toSetupRoom.preserve h.entry inv room
  have fr : KeptBytes (setup c) (WriterCase.caller first a).mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ _
  have sep := g.stack.restrict (setupFrame c).space (fun w (mem : w∈[(childSlot c,8)]) => List.mem_append_right _ mem)
  rw [store]
  apply WriterCase.preserve ready body (g.writer _ _ live child ready) (atMode.afterStack fr sep)
  rw [child.count]; exact sep.outputRoom fr atMode cap

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
