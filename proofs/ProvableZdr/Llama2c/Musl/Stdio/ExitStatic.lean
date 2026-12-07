import ProvableZdr.Llama2c.Musl.Stdio.ExitEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Exit
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def headOf : List OpenFileSlot → Ptr | [] => 0 | f::_ => f.ptr

theorem linkedHead {m prev hd xs} (h : Linked m prev hd xs) : hd=headOf xs := by
  cases xs with | nil => exact h | cons f fs => exact h.1

theorem linkedNext {m prev hd xs} (h : Linked m prev hd xs) (pre : List OpenFileSlot) (f : OpenFileSlot) (rest : List OpenFileSlot)
    (eq : xs=pre++f::rest) : field m f.ptr 112 64=headOf rest := by
  subst xs
  induction pre generalizing prev hd with
  | nil => exact linkedHead h.2.2
  | cons g gs ih => exact ih h.2.2

abbrev refs : List (Ptr × Ptr) := [(0x417108,Stdio.stdin),(0x417208,Stdio.stdout),(0x417008,Stdio.stderr)]

/-- The cells read by the exit walker. Only next links are traversed. -/
def externalCells (files : List OpenFileSlot) : List Ptr := [ListAdd.head]++refs.map Prod.fst++files.map (fun f => f.ptr+112)
def cells (c : Call) (files : List OpenFileSlot) := [c.rsp,c.rsp-8]++externalCells files

structure Initial (c : Call) (files : List OpenFileSlot) : Prop where
  head : Readable c.mem ListAdd.head 8 ∧ memLoad c.mem ListAdd.head 64=headOf files
  next : ∀ f∈files, f.ptr≠0 ∧ Readable c.mem (f.ptr+112) 8
  chain : ∀ pre f tail, files=pre++f::tail → field c.mem f.ptr 112 64=headOf tail
  refs : ∀ r∈Exit.refs, Readable c.mem r.1 8 ∧ memLoad c.mem r.1 64=r.2
  apart : ∀ ptr∈externalCells files, ∀ i : Slot, Apart c.mem ptr 8 (slot c i) 8

theorem initialOfInv {c sess owns files phase} (inv : StdioInv sess owns files phase c.mem)
    (apart : ∀ ptr∈externalCells files, ∀ i : Slot, Apart c.mem ptr 8 (slot c i) 8) : Initial c files := by
  refine ⟨⟨inv.listHead.1,linkedHead inv.links⟩,?_,linkedNext inv.links,?_,apart⟩
  · intro f member; have rep := (inv.heapFiles f member).2.2.1
    have rd := rep.readable
    have offset : (f.ptr+112).toNat=f.ptr.toNat+112 := toNat_add_ofNat rd.1 (show 112<fileBytes by decide)
    refine ⟨rep.nonnull,rd.sub ?_ ?_⟩ <;> rw [offset] <;> (try simp only [fileBytes]) <;> omega
  · intro r member; apply inv.references
    simp only [refs,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> decide

structure View (c : Call) (files : List OpenFileSlot) (m : KernelData) : Prop where
  space : Memory.space m=Memory.space c.mem
  load : ∀ ptr∈cells c files, ptr.toNat+8≤Memory.userLimit → memLoad m ptr 64=memLoad (locked c) ptr 64

theorem lockedView (c : Call) (files : List OpenFileSlot) : View c files (locked c) := ⟨(lockFrame c).space,fun _ _ _ => rfl⟩

theorem View.readable {c files m} (view : View c files m) {p n} (rd : Readable c.mem p n) : Readable m p n :=
  ⟨rd.1,Accessible.of_space' view.space rd.2⟩

theorem View.writable {c files m} (view : View c files m) {p n} (wr : Writable code c.mem p n) : Writable code m p n :=
  ⟨wr.1,Accessible.of_space' view.space wr.2.1,fun x hx => Apart.of_space' view.space (wr.2.2 x hx)⟩

theorem View.external {c files m} (view : View c files m) (h : Initial c files) {p} (member : p∈externalCells files)
    (rd : Readable c.mem p 8) : memLoad m p 64=memLoad c.mem p 64 := by
  apply (view.load p (List.mem_append_right _ member) rd.1).trans
  apply (lockFrame c).load rd.1; intro x hx; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx; exact h.apart p member q.1

theorem View.ref {c files m} (view : View c files m) (h : Initial c files) (r : Ptr × Ptr) (mem : r∈refs) :
    Readable m r.1 8 ∧ memLoad m r.1 64=r.2 := by
  obtain ⟨rd,eq⟩ := h.refs r mem
  have member : r.1∈externalCells files := List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨r,mem,rfl⟩))
  exact ⟨view.readable rd,(view.external h member rd).trans eq⟩

end ProvableZdr.Llama2c.Musl.Stdio.Exit
