import ProvableZdr.Llama2c.Musl.Stdio.FopenPath
import ProvableZdr.Llama2c.Musl.Stdio.FdopenPublic

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Physical separation of the five saved fopen words from __fdopen's stack,
the allocated header and the actual open-list stores. The allocator explicitly
keeps the five words in its foreign stack region. -/
structure OuterWords (c : Call) (a : Fdopen.Context) : Prop where
  before : Footer c a.caller.mem
  entryApart : ∀ i : Slot, i.val≤4 → ∀ x∈ranges a.caller (OpenEntry.callSpills a.caller true),
    Apart a.caller.mem (slot c i) 8 x.1 x.2
  foreign : ∀ i : Slot, i.val≤4 → FileHeap.Foreign a.E (slot c i) 8
  kept : ∀ i : Slot, i.val≤4 → (slot c i,8)∈a.keep
  allocated : ∀ v, OpenEntry.Live a.caller true v → ∀ o H', Mallocng.HeapPost (a.heap v) o H' →
    ∀ p, FileHeap.owns H' o.store p allocationBytes → H'.allocs=(p,allocationBytes)::a.H.allocs →
    ∀ i : Slot, i.val≤4 →
      (∀ x, Fdopen.Allowed ⟨o.values,o.store⟩ p x → Apart o.store (slot c i) 8 x.1 x.2) ∧
      (∀ j : ListAdd.Cell, j.Valid a.old → Apart o.store (slot c i) 8 (Fdopen.cellAddr a.caller p a.old j) 8)

theorem OuterWords.afterTimer {c a o tid rs} (h : OuterWords c a) (ready : Fdopen.TimerReady a)
    (out : Fdopen.Outcome a o tid rs) : Footer c o.store ∧ (NoArmedTimer a.caller.mem → NoArmedTimer o.store) ∧ Musl.CallsReady o.store := by
  obtain ⟨_,_,_,v,mid,H',live,heap,_,_,_,cases_⟩ := out
  have held := save_kept a.caller (OpenEntry.callSpills a.caller true) a.caller.mem
  have f : Footer c (a.heap v).call.mem := h.before.kept held h.entryApart
  have saved (i : Slot) (hi : i.val≤4) := FileHeap.savedWord ready.start heap (h.foreign i hi) (f.rd i hi) (h.kept i hi)
  have footer := f.restore (fun i hi => (saved i hi).1) (fun i hi => (saved i hi).2)
  obtain ⟨b,mem⟩ := held.eq
  have init : (a.heap v).call.mem={a.caller.mem with backing:=b} := mem
  have nt (quiet : NoArmedTimer a.caller.mem) := Fdopen.quietAfterHeap heap (by rw [init]; exact quiet)
  rcases cases_ with fail | good
  · rw [fail.2.2]; exact ⟨footer,nt,heap.sys.ready⟩
  · obtain ⟨own,allocs,_,k,xs,fr,writes,child,ptr,sp,linked,store⟩ := good
    let p := word o.values 0
    have apart := h.allocated v live mid H' heap p own allocs
    have f' := footer.kept fr (fun i hi x hx => (apart i hi).1 x (writes x hx))
    have push : KeptBytes k child.mem [(Fdopen.childSlot a.caller,8)] := by
      rw [linked]; exact KeptBytes.store k (Fdopen.childSlot a.caller) Fdopen.insertPC
    have f'' := f'.kept push (by
      intro i hi x hx; obtain rfl := List.mem_singleton.mp hx
      exact Apart.of_space' fr.space ((apart i hi).2 .ret (by simp [ListAdd.Cell.Valid])))
    have all_ := ListAdd.frame child a.old (ListAdd.finishSpills child a.old) child.mem
    have last := f''.kept all_ (by
      intro i hi w hw; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      rw [Fdopen.listAddr (c:=a.caller) ptr sp]
      exact Apart.of_space' (push.space.trans fr.space) ((apart i hi).2 x.1 (ListAdd.valid child a.old x hx).1))
    have fram := (fr.trans push).trans all_
    obtain ⟨b,eq⟩ := fram.eq
    rw [store]
    refine ⟨last,?_,?_⟩
    · rw [ListAdd.result,eq]; exact nt
    · rw [ListAdd.result,eq]; exact ⟨heap.sys.ready.quiet,⟨heap.sys.ready.kvm.files,heap.sys.ready.kvm.vms⟩,heap.sys.ready.noHandler⟩

theorem OuterWords.after {c a o tid rs} (h : OuterWords c a) (ready : Fdopen.Ready a)
    (out : Fdopen.Outcome a o tid rs) : Footer c o.store ∧ NoArmedTimer o.store ∧ Musl.CallsReady o.store := by
  obtain ⟨footer, quiet, sys⟩ := h.afterTimer ready.timer out
  exact ⟨footer, quiet ready.quiet, sys⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
