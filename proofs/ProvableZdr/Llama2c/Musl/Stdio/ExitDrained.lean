import ProvableZdr.Llama2c.Musl.Stdio.ExitSpec
import ProvableZdr.Llama2c.Musl.Stdio.StackInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- On a drained exit the only writes are in the four eight-byte stack slots
below the original return word. This includes the list lock's nested call. -/
def scratch (c : Call) : List Range := [1,2,3,4].map (fun i : Slot => (slot c i,8))
abbrev Scratch (c : Call) (m : KernelData) := KeptBytes c.mem m (scratch c)

theorem scratchStore {c m} (room : StackWords.Room 4 c) (h : Scratch c m) {i : Slot}
    (mem : i∈([1,2,3,4] : List Slot)) (value : Ptr) : Scratch c (memStore m (slot c i) value) :=
  h.extend (KeptBytes.store m (slot c i) value)
    (List.mem_map.mpr ⟨i,mem,rfl⟩) (Nat.le_refl _) (Nat.le_refl _) (room.read i).1

theorem scratchLocked (c : Call) (room : StackWords.Room 4 c) : Scratch c (locked c) := by
  have a := scratchStore room (KeptBytes.refl c.mem _) (i:=1) (by decide) (word c.args 3)
  have b := scratchStore room a (i:=2) (by decide) lockPC
  exact scratchStore room b (i:=4) (by decide) 0x408d79

def Represented (files : List OpenFileSlot) (p : Ptr) : Prop :=
  p=Stdio.stdin ∨ p=Stdio.stdout ∨ p=Stdio.stderr ∨ ∃ f∈files, f.ptr=p

theorem representedAgenda {files j} (mem : j∈agenda files) : Represented files j.2 := by
  rcases List.mem_append.mp mem with node|stream
  · obtain ⟨f,member,rfl⟩ := List.mem_map.mp node
    exact .inr (.inr (.inr ⟨f,member,rfl⟩))
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at stream
    rcases stream with rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)

structure Drained (a : Context) : Prop where
  room : StackWords.Room 4 a.caller
  away : StackApart a.caller.mem a.files (scratch a.caller)
  windows : ∀ p, Represented a.files p → FileAccess a.caller.mem p ∧
    ExitFile.drained a.caller.mem p ∧ ExitFile.consumed a.caller.mem p

theorem Drained.fields {a p m} (h : Drained a) (rep : Represented a.files p) (fr : Scratch a.caller m) :
    ExitFile.drained m p ∧ ExitFile.consumed m p := by
  obtain ⟨file,write,read⟩ := h.windows p rep
  have eq (off : Nat) (bound : off+8≤232) : field m p off 64=field a.caller.mem p off 64 := by
    apply fr.load (file.readAt off 8 bound (by decide)).1
    intro w hw; exact (file.apartFrame (h.away.streams p rep w hw).symm off 8 bound (by decide)).symm
  exact ⟨(eq 40 (by decide)).trans (write.trans (eq 56 (by decide)).symm),
    (eq 8 (by decide)).trans (read.trans (eq 16 (by decide)).symm)⟩

theorem Child.scratch {a i v m p inner} (child : Child a.caller i v m p inner) (h : Drained a)
    (fr : Scratch a.caller m) : Scratch a.caller inner.mem := by
  rw [child.store]; exact scratchStore h.room fr (i:=2) (by decide) _

theorem childSave {c inner : Call} (sp : inner.rsp=childSlot c) : inner.rsp-8=slot c (3 : Slot) := by
  rw [sp]; unfold childSlot slot; dsimp; bv_omega

theorem visitsDrained {a done m rs} (h : Drained a) (past : Visits a.caller done m rs)
    (all : ∀ j∈done, Represented a.files j.2) : Scratch a.caller m ∧ rs=[] := by
  induction past with
  | start => exact ⟨scratchLocked _ h.room,rfl⟩
  | @call done m rs v i p inner mode o more previous _ _ child ready _ out ih =>
    obtain ⟨fr,history⟩ := ih (fun j mem => all j (List.mem_append_left _ mem))
    have mid := child.scratch h fr
    have win := h.fields (all (i,p) (List.mem_append_right _ (List.mem_singleton_self _))) mid
    have file : ExitFile.fp inner=p := child.arg
    cases mode with
    | pending first => exact False.elim (ready.dirty (file ▸ win.1))
    | drained =>
      obtain ⟨events,store⟩ := out
      refine ⟨?_,by simp [events,history]⟩
      rw [store,ExitFile.pushed,childSave child.sp]
      exact scratchStore h.room mid (i:=3) (by decide) _

/-- The list walk and the final tail call write only in the four measured
stack slots, and make no syscalls, when all the windows are drained. -/
theorem finalScratch {a o rs} (h : Drained a) (post : spec.post a o rs) :
    rs=[] ∧ Scratch a.caller o.store := by
  obtain ⟨_,m,seen,inner,mode,last,past,child,mem,ready,out,rfl⟩ := post
  obtain ⟨fr,history⟩ := visitsDrained h past (fun j member => representedAgenda member)
  have mid : Scratch a.caller inner.mem := mem ▸ fr
  have win := h.fields (p:=Stdio.stderr) (.inr (.inr (.inl rfl))) mid
  have file : ExitFile.fp inner=Stdio.stderr := child.arg
  cases mode with
  | pending first => exact False.elim (ready.dirty (file ▸ win.1))
  | drained =>
    obtain ⟨events,store⟩ := out
    refine ⟨by simp [events,history],?_⟩
    rw [store,ExitFile.pushed,child.sp]
    exact scratchStore h.room mid (i:=1) (by decide) _

end ProvableZdr.Llama2c.Musl.Stdio.Exit
