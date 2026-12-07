import ProvableZdr.Llama2c.Musl.Stdio.FwritexSetupInv
import ProvableZdr.Llama2c.Musl.Stdio.OutputWindow

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem CopyPost.stream {c m from_ dst len o kind} (post : CopyPost c m from_ dst len o) (file : FileAccess m (fp c))
    (link : Apart m (childSlot c) 8 (fp c) fileBytes) (buf : Apart m dst len.toNat (fp c) fileBytes)
    (rep : FileRep m (fp c) kind) (kind_ : kind=.stdout ∨ kind=.stderr)
    (fits : len.toNat≤(field m (fp c) 32 64-writePos c m).toNat) :
    FileRep o.store (fp c) kind ∧ pending o.store (fp c)=pending m (fp c)+len.toNat := by
  have other (off bits : Nat) (nz : 0<bits/8) (hi : off+bits/8≤fileBytes) (outside : off+bits/8≤40 ∨ 48≤off) :
      field o.store (fp c) off bits=field m (fp c) off bits := by
    apply post.frame.load (file.readAt off _ hi nz).1
    intro w hw
    simp only [copyTailWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact (file.apartFrame link off _ hi nz).symm
    · exact (file.apartFrame buf off _ hi nz).symm
    · exact file.apartAt off _ 40 8 hi (by decide) nz (by decide) outside
  by_cases oriented : field m (fp c) 32 64≠0
  · exact rep.advanceOutput kind_ post.frame.space len oriented fits post.cursor other
  · have end_ := Classical.not_not.mp oriented
    have zero : writePos c m=0 := by
      rcases rep.writeBounds with empty|bounds
      · exact empty.2.1
      · have le := bounds.2.2.1; rw [end_] at le
        exact BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero le)
    rw [end_,zero,BitVec.sub_self] at fits
    have none : len=0 := BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero fits)
    have position := post.cursor; rw [none] at position; simp at position
    constructor
    · apply rep.words (post.frame.readable rep.readable) (post.frame.writable rep.writable)
        (post.frame.readable rep.bufRead) (post.frame.writable rep.bufWrite)
      intro off bits mem
      have range : ∀ x∈repWords, x=(40,64) ∨ x.1+x.2/8≤40 ∨ 48≤x.1 := by decide
      rcases range _ mem with eq|apart
      · cases eq; exact position
      · exact other _ _ (repWordsFit _ mem).1 (repWordsFit _ mem).2 apart
    · change field o.store (fp c) 40 64=field m (fp c) 40 64 at position
      unfold pending; rw [position,other 56 64 (by decide) (by decide) (by decide),none]; rfl

theorem CopyPost.preserve {c m from_ dst len o fs s H phase} (post : CopyPost c m from_ dst len o)
    (file : FileAccess m (fp c)) (link : Apart m (childSlot c) 8 (fp c) fileBytes) (buf : Apart m dst len.toNat (fp c) fileBytes)
    (which : fp c=stdout ∨ fp c=stderr) (fits : len.toNat≤(field m (fp c) 32 64-writePos c m).toNat)
    (away : OutputRetained m (fp c) fs (copyTailWrites c dst len))
    (inv : StdioInv s (FileHeap.owns H) fs phase m) (room : OutputRoom s m len.toNat) :
    StdioInv s (FileHeap.owns H) fs phase o.store := by
  apply preserveOutput inv post.frame away which (fun rep k => (post.stream file link buf rep k fits).1) _ room
  rcases which with eq|eq
  · exact (post.stream file link buf (eq ▸ inv.staticOut) (.inl rfl) fits).2
  · exact (post.stream file link buf (eq ▸ inv.staticErr) (.inr rfl) fits).2

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
