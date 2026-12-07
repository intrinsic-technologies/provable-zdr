import ProvableZdr.Llama2c.Musl.Stdio.FcloseGeometry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev victim (a : Context) : OpenFileSlot := ⟨fp a.caller,a.kind⟩

/-- All three list positions for a close with at most two release FILEs.
The pointers are the caller's symbolic arguments to the checked unlink. -/
inductive Cut (a : Context) : List OpenFileSlot → List OpenFileSlot → Type where
  | only : a.previous=0 → a.next=0 → a.head=fp a.caller → Cut a [victim a] []
  | first (f : OpenFileSlot) : a.previous=0 → a.next=f.ptr → a.head=fp a.caller → Cut a [victim a,f] [f]
  | last (f : OpenFileSlot) : a.previous=f.ptr → a.next=0 → a.head=f.ptr → Cut a [f,victim a] [f]

theorem Cut.member {a files left s phase} (cut : Cut a files left) (inv : StdioInv s (FileHeap.owns a.H) files phase a.caller.mem)
    {f} (hf : f∈left) : f∈files ∧ f.ptr≠fp a.caller ∧ f.kind≠a.kind := by
  have ptrs := inv.distinct
  have types := inv.kinds
  cases cut with
  | only => contradiction
  | first f p n hd =>
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨by simp,fun eq => (List.nodup_cons.mp ptrs).1 (List.mem_singleton.mpr eq.symm),by
      intro eq; exact (List.nodup_cons.mp types).1 (List.mem_singleton.mpr eq.symm)⟩
  | last f p n hd =>
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨by simp,fun eq => (List.nodup_cons.mp ptrs).1 (List.mem_singleton.mpr eq),fun eq => (List.nodup_cons.mp types).1 (List.mem_singleton.mpr eq)⟩

def CutEdges {a files left} (cut : Cut a files left) : Prop := match cut with
  | .only .. => True
  | .first f .. => Retained a (f.ptr+112) 8
  | .last f .. => Retained a (f.ptr+104) 8

/-- Closing the sole heap FILE clears the list head in the returned store. -/
theorem Outcome.noFiles {a tid o rs} (out : Outcome a tid o rs)
    (head : a.head = fp a.caller) (next : a.next = 0) :
    memLoad o.store ListAdd.head 64 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, fixed, _⟩ := out.2.2.2
  rw [fixed.head, head, ite_eq_left rfl, next]

theorem Cut.links {a files left s phase o rs tid} (cut : Cut a files left)
    (inv : StdioInv s (FileHeap.owns a.H) files phase a.caller.mem) (out : Outcome a tid o rs) (edges : CutEdges cut) :
    Linked o.store 0 (memLoad o.store ListAdd.head 64) left := by
  have fixed : Repaired a.caller o.store a.previous a.next a.head := by
    obtain ⟨mid,records,calls,w,inner,result,H',_,_,_,_,_,links,_⟩ := out.2.2.2
    exact links
  have original := inv.links
  cases cut with
  | only p n head =>
    change memLoad o.store ListAdd.head 64=0
    exact out.noFiles head n
  | first f p n head =>
    have old := inv.heapFiles f (by simp)
    have different : f.ptr≠fp a.caller := fun eq => (List.nodup_cons.mp inv.distinct).1 (List.mem_singleton.mpr eq.symm)
    have eq := out.field (ptr:=f.ptr) (len:=allocationBytes) (off:=112) (bits:=64) (.inr ⟨old.2.1,different,rfl⟩)
      (by decide) (by have addr := toNat_add_ofNat old.2.2.1.readable.1 (i:=112) (by decide); rw [addr]; have h := old.2.2.1.readable.1; unfold fileBytes at h; omega) edges
    exact ⟨by rw [fixed.head,head,ite_eq_left rfl,n],by rw [←n,fixed.next (n ▸ old.2.2.1.nonnull),p],eq.trans original.2.2.2.2⟩
  | last f p n head =>
    have old := inv.heapFiles f (by simp)
    have different : f.ptr≠fp a.caller := fun eq => (List.nodup_cons.mp inv.distinct).1 (List.mem_singleton.mpr eq)
    have eq := out.field (ptr:=f.ptr) (len:=allocationBytes) (off:=104) (bits:=64) (.inr ⟨old.2.1,different,rfl⟩)
      (by decide) (by have addr := toNat_add_ofNat old.2.2.1.readable.1 (i:=104) (by decide); rw [addr]; have h := old.2.2.1.readable.1; unfold fileBytes at h; omega) edges
    exact ⟨by rw [fixed.head,head,ite_eq_right different],eq.trans original.2.1,by
      change field o.store f.ptr 112 64=0
      rw [←p,fixed.previous (p ▸ old.2.2.1.nonnull),n]⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
