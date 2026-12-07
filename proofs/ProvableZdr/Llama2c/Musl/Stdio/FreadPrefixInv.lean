import ProvableZdr.Llama2c.Musl.Stdio.FreadInv
import ProvableZdr.Llama2c.Musl.Stdio.FreadStart

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem Buffered.anyStream {c k files} (b : Buffered c k) (e : Entry c) (g : Retained c files)
    {p kind} (f : FileRep c.mem p kind) (member : represented files p) : FileRep k p kind := by
  by_cases live : first c ≠ last c
  · exact b.stream e g live f member
  · have empty := Classical.not_not.mp live
    have cnt : takeCount c=0 := by apply BitVec.eq_of_toNat_eq; unfold takeCount; rw [clipped_length,empty,BitVec.sub_self]; rfl
    have same := b.fieldEq e g f member
    by_cases sel : p=fp c
    · subst p
      have pos : field k (fp c) 8 64=first c := by rw [b.pos,cnt]; bv_omega
      apply f.ofOrientedReadWindow b.frame.space
      · rw [same 0 32 (by decide) (by decide) (.inr (by decide))]; exact f.flags
      · rw [pos,b.end_]; exact f.readBounds
      · rw [pos,b.end_]; exact fun _ => empty
      · intro off bits h; exact same _ _ h.2.1 h.2.2.1 (.inr ⟨.inr (by omega),h.2.2.2⟩)
    · apply f.ofFieldsWithFlags b.frame.space
      · rw [same 0 32 (by decide) (by decide) (.inl sel)]; exact f.flags
      · intro off bits bound; exact same off bits bound.2.1 bound.2.2 (.inl sel)

theorem Buffered.preservePrefix {c k s H files phase} (b : Buffered c k) (e : Entry c) (g : Retained c files)
    (regular : stdin≠fp c) (inv : StdioInv s (FileHeap.owns H) files phase c.mem) :
    StdioInv s (FileHeap.owns H) files phase k := by
  obtain ⟨_,eq⟩ := b.frame.eq
  have unchanged := b.fieldEq e g inv.staticIn (.inl rfl)
  apply Refill.preserveStreams inv b.frame.space (by rw [eq]; rfl) (by rw [eq])
  · intro p bits member
    have low : ∀ r ∈ Refill.globalWords, r.1.toNat+r.2/8 ≤ Memory.userLimit := by decide +kernel
    exact b.frame.load (low _ member) (g.cells _ member)
  · intro p kind f mem; exact b.anyStream e g f (.inr mem)
  · intro f mem off ho
    apply b.fieldEq e g (inv.heapFiles f mem).2.2.1 (.inr (.inr (.inr ⟨f,mem,rfl⟩))) _ _ (by decide)
    all_goals
      rcases List.mem_cons.mp ho with rfl|ho
      · first | decide | exact .inr (by decide)
      · obtain rfl := List.mem_singleton.mp ho; first | decide | exact .inr (by decide)
  · intro p hp
    have counts {p kind} (f : FileRep c.mem p kind) (mem : represented files p) : pending k p=pending c.mem p := by
      unfold pending; rw [b.fieldEq e g f mem 40 64 (by decide) (by decide) (.inr (by decide)),
        b.fieldEq e g f mem 56 64 (by decide) (by decide) (.inr (by decide))]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact counts inv.staticOut (.inr (.inl rfl))
    · obtain rfl := List.mem_singleton.mp hp; exact counts inv.staticErr (.inr (.inr (.inl rfl)))
  · exact b.anyStream e g inv.staticIn (.inl rfl)
  · exact inv.phaseValid
  · rw [eq]; exact inv.queue
  · rw [unchanged 0 32 (by decide) (by decide) (.inl regular)]; exact inv.eofFlag
  · rw [unchanged 8 64 (by decide) (by decide) (.inl regular),unchanged 16 64 (by decide) (by decide) (.inl regular)]
    exact inv.eofDrained
  · rw [eq]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fread
