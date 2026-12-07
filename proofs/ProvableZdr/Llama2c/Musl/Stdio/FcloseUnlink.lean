import ProvableZdr.Llama2c.Musl.Stdio.FcloseHead

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def neighbor (m : KernelData) (p offset val : Ptr) := if p=0 then m else memStore m (p+offset) val
def neighborRange (p off : Ptr) : List Range := if p=0 then [] else [(p+off,8)]

theorem neighborFrame (m : KernelData) (p off val : Ptr) : KeptBytes m (neighbor m p off val) (neighborRange p off) := by
  by_cases eq : p=0
  · simp only [neighbor,neighborRange,eq,ite_true]; exact KeptBytes.refl _ _
  · simp only [neighbor,neighborRange,eq,ite_false]; exact KeptBytes.store _ _ _

structure LinkRoom (c : Call) (m : KernelData) (p n head : Ptr) : Prop where
  access : FileAccess m (fp c)
  previous : field m (fp c) 104 64=p
  next : field m (fp c) 112 64=n
  list : Readable m ListAdd.head 8 ∧ Writable code m ListAdd.head 8 ∧ memLoad m ListAdd.head 64=head
  pWrite : p≠0 → Writable code m (p+112) 8
  nWrite : n≠0 → Writable code m (n+104) 8
  apart : ∀ w∈neighborRange p 112++neighborRange n 104,
    Apart m ListAdd.head 8 w.1 w.2 ∧ Apart m (fp c) fileBytes w.1 w.2

def unlinked (c : Call) (m : KernelData) (p n head : Ptr) :=
  let k := neighbor (neighbor m p 112 n) n 104 p
  if head=fp c then memStore k ListAdd.head n else k

/-- Repair both neighbors and remove FILE from ofl_head if it was first.
The exact resulting memory also describes singleton and empty-neighbor cases. -/
theorem unlink {c m p n head v} (h : LinkRoom c m p n head) (r : Live c v) (ax : word v 0=ListAdd.head)
    (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 15 (block 14 Fn.fclose.b14 v m s) (block 19 Fn.fclose.b19 w (unlinked c m p n head) s) ∧
      Live c w ∧ word w 5=word v 5 := by
  let m' := neighbor m p 112 n
  let k := neighbor m' n 104 p
  have first := neighborFrame m p 112 n
  have both := first.trans (neighborFrame m' n 104 p)
  have rdP := h.access.readAt 104 8 (by decide) (by decide)
  have rdN := h.access.readAt 112 8 (by decide) (by decide)
  have prior := h.previous
  have later := h.next
  have keep (off : Nat) (ho : off+8≤232) (w : Range) (hw : w∈neighborRange p 112++neighborRange n 104) :
      Apart m (fp c+BitVec.ofNat 64 off) 8 w.1 w.2 :=
    (h.access.apartFrame (h.apart w hw).2.symm off 8 ho (by decide)).symm
  have atFirst (off : Nat) (ho : off+8≤232) :
      field m' (fp c) off 64=field m (fp c) off 64 :=
    first.load (h.access.readAt off 8 ho (by decide)).1 (fun w hw => keep off ho w (List.mem_append_left _ hw))
  have atBoth (off : Nat) (ho : off+8≤232) : field k (fp c) off 64=field m (fp c) off 64 :=
    both.load (h.access.readAt off 8 ho (by decide)).1 (keep off ho)
  obtain ⟨u,a,r',ax',bp⟩ := previousLink (s:=s) r rdP prior (fun ne => ⟨rdN,later,h.pWrite ne⟩)
  obtain ⟨w,b,reg,ax'',bp'⟩ := nextLink (m:=m') (s:=s) r' (first.readable rdN) ((atFirst 112 (by decide)).trans later)
    (fun ne => ⟨first.readable rdP,(atFirst 104 (by decide)).trans prior,first.writable (h.nWrite ne)⟩)
  have val : memLoad k ListAdd.head 64=head := (both.load h.list.1.1 (fun w hw => (h.apart w hw).1)).trans h.list.2.2
  obtain ⟨z,d,reg',bp''⟩ := headLink (m:=k) (s:=s) reg (ax''.trans (ax'.trans ax)) (both.readable h.list.1)
    (fun _ => ⟨both.readable rdN,(atBoth 112 (by decide)).trans later,both.writable h.list.2.1⟩)
  rw [val] at d
  exact ⟨z,(a.trans b).trans d,reg',bp''.trans (bp'.trans bp)⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
