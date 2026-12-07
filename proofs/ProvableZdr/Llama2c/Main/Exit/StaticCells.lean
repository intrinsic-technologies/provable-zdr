import ProvableZdr.Llama2c.Main.Exit.InputWalk
import ProvableZdr.Llama2c.Musl.Stdio.ExitSpec

namespace ProvableZdr.Llama2c.Main.Exit

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.Musl LinuxUserProofs.VM
open Img Musl.Stdio Exit.History

/-- The two static visits following stdin inspect the original stdout/stderr
    FILEs. Keep their actual fields, including the pending-byte counters. -/
structure OutputMemory (parent : Call) (m : KernelData) : Prop where
  view : Musl.Stdio.Exit.View parent [] m
  fields : ∀ p, p = Musl.Stdio.stdout ∨ p = Musl.Stdio.stderr → ∀ off bits,
    off + bits/8 ≤ Musl.Stdio.fileBytes → 0 < bits/8 → field m p off bits = field parent.mem p off bits

theorem OutputMemory.file {parent : Call} {m p kind} (h : OutputMemory parent m)
    (which : p = Musl.Stdio.stdout ∨ p = Musl.Stdio.stderr) (rep : FileRep parent.mem p kind) :
    FileRep m p kind := by
  apply rep.ofFieldsWithFlags h.view.space
  · rw [h.fields p which 0 32 (by decide) (by decide)]; exact rep.flags
  · intro off bits inside
    exact h.fields p which off bits inside.2.2 inside.2.1

theorem OutputMemory.memory {parent : Call} {m k} (h : OutputMemory parent m)
    (space : k.currentSpace? = m.currentSpace?) (back : k.backing = m.backing) : OutputMemory parent k := by
  refine ⟨⟨(congrArg (·.getD {}) space).trans h.view.space,?_⟩,?_⟩
  · intro ptr member lo
    exact (Musl.memLoad_of_memory space back _ _).trans (h.view.load ptr member lo)
  · intro p which off bits fits width
    exact (Musl.memLoad_of_memory space back _ _).trans (h.fields p which off bits fits width)

private theorem cellsApart {parent : Call} (entry : Musl.Stdio.Exit.Entry parent) (init : Musl.Stdio.Exit.Initial parent [])
    {p} (hp : p ∈ Musl.Stdio.Exit.cells parent []) (i : Musl.Stdio.Exit.Slot) (hi : 2 ≤ i.val) :
    Apart parent.mem p 8 (StackWords.slot parent i) 8 := by
  rcases List.mem_append.mp hp with stack | ext
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stack
    rcases stack with rfl | rfl
    · simpa [StackWords.slot] using entry.room.apart 0 i (by intro h; subst i; contradiction)
    · exact entry.room.apart 1 i (by intro h; subst i; contradiction)
  · exact init.apart _ ext i

/-- A close_file dispatch writes the link and saved RBX at slots two and
    three. The exit return word, saved status, and static FILE references survive. -/
theorem childPushedView {parent : Call} {i v m p inner} (view : Musl.Stdio.Exit.View parent [] m)
    (entry : Musl.Stdio.Exit.Entry parent) (init : Musl.Stdio.Exit.Initial parent [])
    (child : Musl.Stdio.Exit.Child parent i v m p inner) : Musl.Stdio.Exit.View parent [] (ExitFile.pushed inner) := by
  have link : KeptBytes m inner.mem [(Musl.Stdio.Exit.childSlot parent,8)] := by rw [child.store]; exact KeptBytes.store _ _ _
  have pushed := ExitFile.pushFrame inner
  refine ⟨pushed.space.trans (link.space.trans view.space),?_⟩
  intro ptr member lo
  apply (pushed.load lo ?_).trans ((link.load lo ?_).trans (view.load ptr member lo))
  · intro a ha; obtain rfl := List.mem_singleton.mp ha
    rw [Musl.Stdio.Exit.childSave child.sp]
    exact Apart.of_space' (link.space.trans view.space) (cellsApart entry init member 3 (by decide))
  · intro a ha; obtain rfl := List.mem_singleton.mp ha
    exact Apart.of_space' view.space (cellsApart entry init member 2 (by decide))

theorem stdinScratch {c : ExitCall} {parent : Call} {v inner} (start : StaticStart c parent)
    (child : Musl.Stdio.Exit.Child parent .input v (Musl.Stdio.Exit.locked parent) Musl.Stdio.stdin inner) :
    Musl.Stdio.Exit.Scratch parent (ExitFile.pushed inner) := by
  have called : Musl.Stdio.Exit.Scratch parent inner.mem := by
    rw [child.store]; exact Musl.Stdio.Exit.scratchStore start.entry.room
      (Musl.Stdio.Exit.scratchLocked parent start.entry.room) (i:=2) (by decide) _
  rw [ExitFile.pushed,Musl.Stdio.Exit.childSave child.sp]
  exact Musl.Stdio.Exit.scratchStore start.entry.room called (i:=3) (by decide) _

theorem stdinMemory {c : ExitCall} {parent : Call} {v inner} (start : StaticStart c parent)
    (apart : StackApart parent.mem [] (Musl.Stdio.Exit.scratch parent))
    (child : Musl.Stdio.Exit.Child parent .input v (Musl.Stdio.Exit.locked parent) Musl.Stdio.stdin inner) :
    OutputMemory parent (ExitFile.pushed inner) := by
  have frame := stdinScratch start child
  refine ⟨childPushedView (Musl.Stdio.Exit.lockedView parent []) start.entry start.initial child,?_⟩
  intro p which off bits bound width
  have read : Readable parent.mem p Musl.Stdio.fileBytes := by
    rcases which with rfl | rfl
    · exact start.stdout.readable
    · exact start.stderr.readable
  have low := read.1
  have access : (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
    toNat_add_ofNat read.1 (by omega)
  apply frame.load (by rw [access]; omega)
  intro w member
  have belongs : Musl.Stdio.Exit.Represented [] p := by
    rcases which with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  exact ((apart.streams _ belongs w member).symm.sub read.1 (by rw [access]; omega) (by rw [access]; omega)).symm

end ProvableZdr.Llama2c.Main.Exit
