import ProvableZdr.Llama2c.Musl.Stdio.FcloseRetained

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure Retained (a : Context) (p : Ptr) (bytes : Nat) : Prop where
  flush : ∀ f, Child a.caller f (pushed a.caller) flushPC →
    ∀ w∈flushRanges a.caller f, Apart a.caller.mem p bytes w.1 w.2
  close : ∀ f cb, Child a.caller f (pushed a.caller) flushPC → Child a.caller cb (Fflush.emptyStore f) closePC →
    Apart a.caller.mem p bytes (cb.rsp-16) 8
  release : ∀ w∈releaseRanges a.caller a.previous a.next a.head, Apart a.caller.mem p bytes w.1 w.2

/-- A surviving FILE field, or a static word covered by the allocator keep
list, retains its entry bytes across fflush, SYS_close, unlink and free. -/
theorem Outcome.field {a tid o rs} (out : Outcome a tid o rs) {ptr len off bits}
    (kept : (ptr,len)∈a.keep ∨ ((ptr,len)∈a.H.allocs ∧ ptr≠fp a.caller ∧ len=allocationBytes))
    (fits : off+bits/8≤len) (low : (ptr+BitVec.ofNat 64 off).toNat+bits/8≤Memory.userLimit)
    (g : Retained a (ptr+BitVec.ofNat 64 off) (bits/8)) :
    Stdio.field o.store ptr off bits=Stdio.field a.caller.mem ptr off bits := by
  obtain ⟨_,_,_,mid,records,_,v,inner,result,H',_,closed,hook,heap,store,_,live,owns,_⟩ := out
  obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
  have front := flushFrame flush close
  obtain ⟨view,_,midLoad⟩ := Close.Post.readFrame post
  have release_ := releaseRangesFrame hook
  have finalLoad : Stdio.field result.store ptr off bits=Stdio.field inner.mem ptr off bits := by
    rcases kept with h|⟨h,ne,rfl⟩
    · exact FileHeap.fieldKept heap.keep h fits
    · have member := (owns ptr allocationBytes).mpr ⟨h,ne⟩
      exact FileHeap.fieldKept (store ▸ live) member fits
  rw [store]; apply finalLoad.trans
  apply (release_.load low (fun w hw => Apart.of_space' (view.trans front.space) (g.release w hw))).trans
  apply (midLoad _ _ low (Apart.of_space' front.space (g.close f cb flush close))).trans
  exact front.load low (g.flush f flush)

theorem Outcome.tty {a tid o rs} (out : Outcome a tid o rs) : o.store.ttys=a.caller.mem.ttys := by
  obtain ⟨_,_,_,mid,_,_,v,inner,result,H',_,closed,hook,heap,store,_⟩ := out
  obtain ⟨f,cb,flush,close,_,post⟩ := closed.calls
  obtain ⟨_,entered⟩ := (flushFrame flush close).eq
  obtain ⟨_,released⟩ := (releaseRangesFrame hook).eq
  have eq := (Close.Post.readFrame post).2.1
  rw [entered] at eq
  rw [store,heap.frame.ttys,released]; exact eq

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
