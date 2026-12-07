import ProvableZdr.Llama2c.Musl.Stdio.FdopenPublic
import ProvableZdr.Llama2c.Musl.Stdio.HeapKeptRange

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev prefixRanges (c : Call) := ranges c (OpenEntry.callSpills c true)
abbrev prefixFrame (c : Call) := save_kept c (OpenEntry.callSpills c true) c.mem

def insertRanges (c : Call) (p old : Ptr) : List Range :=
  [(childSlot c,8),(childSlot c-8,8),(childSlot c-16,8),(childSlot c-32,8),(ListAdd.head,8),(p+112,8)]++
    (if old=0 then [] else [(old+104,8)])

theorem Inserted.kept {c p old m k} (done_ : Inserted c p old m k) :
    KeptBytes m k (insertRanges c p old) := by
  obtain ⟨inner,ptr,sp,mem,store⟩ := done_
  have push : KeptBytes m inner.mem [(childSlot c,8)] := by rw [mem]; exact KeptBytes.store _ _ _
  have both := push.trans (ListAdd.frame inner old (ListAdd.finishSpills inner old) inner.mem)
  have sub : ∀ w∈[(childSlot c,8)]++ListAdd.ranges inner old (ListAdd.finishSpills inner old), w∈insertRanges c p old := by
    intro w hw
    by_cases empty : old=0 <;>
      simp only [ListAdd.ranges,ListAdd.finishSpills,ListAdd.locked,ListAdd.enterSpills,ListAdd.links,ListAdd.Cell.addr,
        empty,↓reduceIte,ptr,sp,insertRanges,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.mem_cons,List.not_mem_nil,or_false] at hw ⊢ <;> grind only
  rw [store]
  exact ⟨both.eq,fun x low apart => both.bytes x low (fun w hw => apart w (sub w hw)),both.nextPage,
    fun pg off bound cell => both.cells pg off bound (fun w hw => cell w (sub w hw))⟩

/-- The exact post-malloc stores on a successful run touch only the freshly
initialized header, nested stack words, list head and former head's backlink. -/
structure Finished (a : Context) (m : Out) (H' : Mallocng.HeapState) (o : Out) : Prop where
  owned : FileHeap.owns H' o.store (word o.values 0) allocationBytes
  allocs : H'.allocs=(word o.values 0,allocationBytes)::a.H.allocs
  file : Opened o.store (word o.values 0) a.old a.kind
  memory : ∃ k ws, KeptBytes m.store k ws ∧ (∀ r∈ws, Allowed ⟨m.values,m.store⟩ (word o.values 0) r) ∧
    Inserted a.caller (word o.values 0) a.old k o.store

theorem Finished.frame {a m H o} (h : Finished a m H o) :
    ∃ ws, KeptBytes m.store o.store ws ∧ ∀ w∈ws, Allowed ⟨m.values,m.store⟩ (word o.values 0) w ∨
      w∈insertRanges a.caller (word o.values 0) a.old := by
  obtain ⟨k,ws,frame,where_,insert⟩ := h.memory
  refine ⟨_,frame.trans insert.kept,?_⟩
  intro w hw; rcases List.mem_append.mp hw with l|r; exact .inl (where_ w l); exact .inr r

structure Allocation (a : Context) (v : Regs) (m : Out) (H' : Mallocng.HeapState) : Prop where
  live : OpenEntry.Live a.caller true v
  heap : Mallocng.HeapPost (a.heap v) m H'
  kept : Mallocng.BytesKept (a.heap v).call.mem m.store a.H.allocs

def EndAt (a : Context) (o : Out) (H' : Mallocng.HeapState) : Prop :=
  ∃ v m, Allocation a v m H' ∧ word m.values 0=word o.values 0 ∧ ((word o.values 0=0 ∧ H'.allocs=a.H.allocs ∧ o.store=m.store) ∨ Finished a m H' o)

theorem Outcome.allocation {a o tid rs} (out : Outcome a o tid rs) : ∃ H', EndAt a o H' := by
  obtain ⟨_,_,_,v,m,H',live,heap,kept,result,_,ans⟩ := out
  refine ⟨H',v,m,⟨live,heap,kept⟩,result,?_⟩
  rcases ans with fail|⟨owned,allocs,opened,frame⟩; exact .inl fail; exact .inr ⟨owned,allocs,opened,frame⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
