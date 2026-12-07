import ProvableZdr.Llama2c.Musl.Stdio.OutputWindow
import ProvableZdr.Llama2c.Musl.Stdio.FwriteBuffered

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

namespace Fwritex

theorem BufferedPost.stream {c o kind} (p : BufferedPost c o) (h : BufferedRoom c)
    (rep : FileRep c.mem (fp c) kind) (which : kind=.stdout ∨ kind=.stderr) :
    FileRep o.store (fp c) kind ∧ pending o.store (fp c)=pending c.mem (fp c)+(Fwritex.count c).toNat := by
  apply rep.advanceOutput which p.frame.space (Fwritex.count c) h.oriented h.fits p.position
  intro off bits lo hi outside
  apply p.frame.load (h.entry.file.readAt off _ hi lo).1
  intro q hq
  rcases List.mem_append.mp hq with before|pos
  · rcases List.mem_append.mp before with stack|copy
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp stack
      exact (h.entry.file.apartFrame (h.entry.apart pair.1) off _ hi lo).symm
    · rcases List.mem_cons.mp copy with rfl|copy
      · exact (h.entry.file.apartFrame (h.entry.apart 6) off _ hi lo).symm
      · obtain rfl := List.mem_singleton.mp copy; exact (h.entry.file.apartFrame h.destFile off _ hi lo).symm
  · obtain rfl := List.mem_singleton.mp pos; exact h.entry.file.apartAt off _ 40 8 hi (by decide) lo (by decide) outside

end Fwritex

namespace Fwrite

theorem Child.stream {c inner kind} (p : Child c inner) (h : Entry c) (rep : FileRep c.mem (fp c) kind) :
    FileRep inner.mem (Fwritex.fp inner) kind ∧ pending inner.mem (Fwritex.fp inner)=pending c.mem (fp c) := by
  have same (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤fileBytes) : field inner.mem (fp c) off bits=field c.mem (fp c) off bits := by
    apply p.frame.load (h.file.readAt off _ hi lo).1
    intro w hw
    rcases List.mem_append.mp hw with stack|link
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp stack
      exact (h.file.apartFrame (h.apart pair.1) off _ hi lo).symm
    · obtain rfl := List.mem_singleton.mp link; exact (h.file.apartFrame (h.apart 8) off _ hi lo).symm
  rw [show Fwritex.fp inner=fp c from p.file]
  refine ⟨rep.ofFieldsWithFlags p.frame.space (by rw [same 0 32 (by decide) (by decide)]; exact rep.flags) (fun i bits b => same i bits b.2.1 b.2.2),?_⟩
  unfold pending; rw [same 40 64 (by decide) (by decide),same 56 64 (by decide) (by decide)]

theorem BufferedPost.stream {c o kind} (p : BufferedPost c o) (room : BufferedRoom c)
    (rep : FileRep c.mem (fp c) kind) (which : kind=.stdout ∨ kind=.stderr) :
    FileRep o.store (fp c) kind ∧ pending o.store (fp c)=pending c.mem (fp c)+(total c).toNat := by
  obtain ⟨inner,mid,child,core,store⟩ := p.inner
  obtain ⟨initial,prior⟩ := child.stream room.entry rep
  have result := core.stream (room.core _ child).1 initial which
  have ptr : Fwritex.fp inner=fp c := child.file
  have len : Fwritex.count inner=total c := child.count
  rw [ptr,len] at result
  rw [ptr] at prior
  rw [store]
  exact ⟨result.1,result.2.trans (congrArg (·+(total c).toNat) prior)⟩

end Fwrite
end ProvableZdr.Llama2c.Musl.Stdio
