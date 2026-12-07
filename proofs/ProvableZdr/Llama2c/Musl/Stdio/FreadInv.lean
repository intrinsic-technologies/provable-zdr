import ProvableZdr.Llama2c.Musl.Stdio.FreadBuffered
import ProvableZdr.Llama2c.Musl.Stdio.RefillInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

def represented (files : List OpenFileSlot) (p : Ptr) :=
  p = stdin ∨ p = stdout ∨ p = stderr ∨ ∃ f ∈ files, f.ptr = p

/-- The caller's spills and destination are separate from all live FILEs.
The two changed fields belong to the selected FILE. All stdio globals are
separate from the operation's writes. -/
structure Retained (c : Call) (files : List OpenFileSlot) : Prop where
  cells : ∀ r ∈ Refill.globalWords, ∀ w ∈ regions c bufferWrites, Apart c.mem r.1 (r.2/8) w.1 w.2
  streams : ∀ p, represented files p → ∀ a ∈ bufferWrites, (p ≠ fp c ∨ (a ≠ .pos ∧ a ≠ .mode)) →
    Apart c.mem p fileBytes (a.range c).1 (a.range c).2

abbrev clear (off bits : Nat) := (off+bits/8 ≤ 8 ∨ 16 ≤ off) ∧ (off+bits/8 ≤ 136 ∨ 140 ≤ off)

theorem Buffered.fieldEq {c k files} (out : Buffered c k) (e : Entry c) (g : Retained c files)
    {p kind} (file : FileRep c.mem p kind) (member : represented files p) (off bits : Nat)
    (nz : 0 < bits/8) (bound : off+bits/8 ≤ fileBytes) (ok : p ≠ fp c ∨ clear off bits) :
    field k p off bits = field c.mem p off bits := by
  have low := file.readable.1
  have addr := toNat_add_ofNat low (show off < fileBytes by omega)
  apply out.frame.load (by rw [addr]; omega)
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  by_cases changed : p = fp c ∧ (a = .pos ∨ a = .mode)
  · obtain ⟨rfl,ha⟩ := changed
    have sep := ok.resolve_left (fun h => h rfl)
    rcases ha with rfl|rfl
    · exact e.file.apartAt off _ 8 8 bound (by decide) nz (by decide) sep.1
    · exact e.file.apartAt off _ 136 4 bound (by decide) nz (by decide) sep.2
  · have cond : p ≠ fp c ∨ (a ≠ .pos ∧ a ≠ .mode) := by
      by_cases same : p = fp c
      · exact Or.inr ⟨fun eq => changed ⟨same,.inl eq⟩,fun eq => changed ⟨same,.inr eq⟩⟩
      · exact Or.inl same
    exact ((g.streams _ member _ ha cond).symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm

theorem Buffered.stream {c k files} (out : Buffered c k) (e : Entry c) (g : Retained c files)
    (nonempty : first c ≠ last c) {p kind} (file : FileRep c.mem p kind) (member : represented files p) :
    FileRep k p kind := by
  have fieldEq := out.fieldEq e g file member
  by_cases selected : p = fp c
  · subst p
    apply file.ofOrientedReadWindow out.frame.space
    · rw [fieldEq 0 32 (by decide) (by decide) (.inr (by decide))]; exact file.flags
    · rw [out.pos,out.end_]
      rcases file.readBounds with none|ordered
      · exact False.elim (nonempty (none.1.trans none.2.symm))
      · obtain ⟨lo,ord,hi⟩ := ordered
        change (first c).toNat ≤ (last c).toNat at ord
        have bound : (takeCount c).toNat ≤ (last c).toNat-(first c).toNat := by
          rw [takeCount,clipped_length,BitVec.toNat_sub_of_le (BitVec.le_def.mpr ord)]; exact Nat.min_le_left ..
        right
        refine ⟨?_,?_,hi⟩
        · change _ ≤ (first c + takeCount c).toNat
          change _ ≤ (first c).toNat at lo
          have lim := (last c).isLt; bv_omega
        · have lim := (last c).isLt; bv_omega
    · intro kind_; exact False.elim (nonempty (file.noPendingRead kind_))
    · intro off bits h
      exact fieldEq _ _ h.2.1 h.2.2.1 (.inr ⟨.inr (by omega),h.2.2.2⟩)
  · apply file.ofFieldsWithFlags out.frame.space
    · rw [fieldEq 0 32 (by decide) (by decide) (.inl selected)]; exact file.flags
    · intro off bits h; exact fieldEq _ _ h.2.1 h.2.2 (.inl selected)

theorem buffered_preserve {c o s H files phase} (post : bufferedSpec.post c o)
    (pre : bufferedSpec.pre c c.args c.mem) (inv : StdioInv s (FileHeap.owns H) files phase c.mem)
    (g : Retained c files) : StdioInv s (FileHeap.owns H) files phase o.store := by
  obtain ⟨_,_,result,_,_⟩ := post
  obtain ⟨_,entry,_,_,_,fits⟩ := pre
  have nonempty : first c ≠ last c := by
    intro eq
    have enough := fits.bytes
    rw [eq,Nat.sub_self] at enough
    exact entry.positive (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_le_zero enough))
  obtain ⟨back,eq⟩ := result.frame.eq
  have unchanged := result.fieldEq entry g inv.staticIn (by left; rfl)
  apply Refill.preserveStreams inv result.frame.space (by rw [eq]; rfl) (by rw [eq])
  · intro p bits member
    have low : ∀ r ∈ Refill.globalWords, r.1.toNat+r.2/8 ≤ Memory.userLimit := by decide +kernel
    exact result.frame.load (low _ member) (g.cells _ member)
  · intro p kind file member; exact result.stream entry g nonempty file (.inr member)
  · intro f member off ho
    obtain ⟨_,_,file,_⟩ := inv.heapFiles f member
    apply result.fieldEq entry g file (.inr (.inr (.inr ⟨f,member,rfl⟩))) _ _ (by decide)
    all_goals
      rcases List.mem_cons.mp ho with rfl|ho
      · first | decide | exact .inr (by decide)
      · obtain rfl := List.mem_singleton.mp ho; first | decide | exact .inr (by decide)
  · intro p hp
    have same {p kind} (file : FileRep c.mem p kind) (mem : represented files p) : pending o.store p = pending c.mem p := by
      unfold pending; rw [result.fieldEq entry g file mem 40 64 (by decide) (by decide) (.inr (by decide)),
        result.fieldEq entry g file mem 56 64 (by decide) (by decide) (.inr (by decide))]
    rcases List.mem_cons.mp hp with rfl|hp
    · exact same inv.staticOut (.inr (.inl rfl))
    · obtain rfl := List.mem_singleton.mp hp; exact same inv.staticErr (.inr (.inr (.inl rfl)))
  · exact result.stream entry g nonempty inv.staticIn (.inl rfl)
  · exact inv.phaseValid
  · rw [eq]; exact inv.queue
  · rw [unchanged 0 32 (by decide) (by decide) (.inr (by decide))]; exact inv.eofFlag
  · intro eof
    have drained := inv.eofDrained eof
    have ne : stdin ≠ fp c := by
      intro same; apply nonempty; unfold first last; rw [←same]; exact drained
    rw [unchanged 8 64 (by decide) (by decide) (.inl ne),unchanged 16 64 (by decide) (by decide) (.inl ne)]
    exact drained
  · rw [eq]; rfl

end ProvableZdr.Llama2c.Musl.Stdio.Fread
