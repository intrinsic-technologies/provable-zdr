import ProvableZdr.Llama2c.BuildTokenizer.BuildMainClosed

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio Llama2c.Calls

private theorem shrinkOutside {r below above p len} (h : Outside r below above p len) (top : 8≤above) :
    Outside r below 8 p len := ⟨h.1,h.2.imp id (Nat.le_trans (Nat.add_le_add_left top _))⟩

/-- Only the return word and bytes below the fclose RSP are scratch.
    The builder object, its six saves, and main's frame are above this. -/
theorem closeStackRetained {e d p n} (room : CloseRoom e d) (high : d.rsp.toNat+8≤p.toNat)
    (low : p.toNat+n≤Memory.userLimit) (file : NumDisjoint (p,n) (Fclose.fp d,Musl.Stdio.fileBytes))
    (head : NumDisjoint (p,n) (ListAdd.head,8)) : Fclose.Retained (e.context d).toContext p n := by
  have g := room.geometry.frame
  have l := room.geometry.list
  have small : FcloseFrame d .tokenizer e.below 8 :=
    ⟨g.window.shrink (Nat.le_refl _) g.top,g.deep,Nat.le_refl _,g.rep,shrinkOutside g.out g.top,g.ret,g.read,g.regular⟩
  have list : FcloseList d e.below 8 := {l with out:=fun x hx => shrinkOutside (l.out x hx) g.top}
  exact retainedOf small list rfl rfl rfl ⟨low,.inr high⟩ file head

/-- All bytes in a surviving caller range are unchanged by the libc flush,
    close syscall, unlink and free. The live allocation can have any size. -/
theorem closePayload {e d p n tid o rs H'} (room : CloseRoom e d)
    (free : Fclose.FreeAt (e.context d).toContext tid o rs H')
    (view : Fclose.FreeView (e.context d).toContext o.store H')
    (own : (p,n)∈H'.allocs) (layout : Llama2c.ReadCheckpoint.StdioLayout e.env e.tp d.rsp e.below e.above) :
    ∀ i<n, memByte o.store (p+BitVec.ofNat 64 i)=memByte d.mem (p+BitVec.ofNat 64 i) := by
  have g := room.geometry
  obtain ⟨old,ne⟩ := (view.owns p n).mp own
  have inv := g.heap.here.inv
  have rd := (FileHeap.allocationAccess inv old).1
  have window : Window d.mem d.rsp e.below e.above := g.frame.window
  have gap := alloc_foreign inv old layout.stackForeign
  have outside : Outside d.rsp e.below e.above p n := by
    refine ⟨rd.1,?_⟩; unfold NumDisjoint at gap; dsimp only at gap; rw [window.base] at gap
    have := window.low; omega
  have file := FileHeap.allocationApart inv old g.heap.owned ne
  have reduced : NumDisjoint (p,n) (Fclose.fp d,Musl.Stdio.fileBytes) := NumDisjoint.within
    ⟨Nat.le_refl _,Nat.le_refl _⟩ (show Within (Fclose.fp d,Musl.Stdio.fileBytes) (Fclose.fp d,allocationBytes) from
      ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : Musl.Stdio.fileBytes≤allocationBytes) _⟩) file
  have head := alloc_foreign inv old (dataForeign layout.data (by decide : dataBase≤ListAdd.head.toNat)
    (by decide : ListAdd.head.toNat+8≤dataBase+dataLen))
  have retained := retainedOf (a:=(e.context d).toContext) g.frame g.list rfl rfl rfl outside reduced head
  obtain ⟨mid,recs,log,w,inner,result,_,closed,hook,_,store,payload,_⟩ := free
  obtain ⟨f,cb,flush,close,_,out⟩ := closed.calls
  have front := Fclose.flushFrame flush close
  obtain ⟨same,_,midLoad⟩ := Fclose.Close.Post.readFrame out
  have last := Fclose.releaseRangesFrame hook
  intro i hi
  let ptr := p+BitVec.ofNat 64 i
  have cap : ptr.toNat+8/8≤Memory.userLimit := by
    change (p+BitVec.ofNat 64 i).toNat+1≤Memory.userLimit; rw [toNat_add_ofNat rd.1 hi]; have := rd.1; omega
  have kept := retained.sub rd.1 i 1 (by decide) (by omega)
  have word : memLoad o.store ptr 8=memLoad d.mem ptr 8 := by
    apply (FileHeap.fieldKept (off:=i) (bits:=8) payload own (by omega)).trans
    apply (last.load cap (fun w hw => Apart.of_space' (same.trans front.space) (kept.release w hw))).trans
    apply (midLoad _ _ cap (Apart.of_space' front.space (kept.close f cb flush close))).trans
    exact front.load cap (kept.flush f flush)
  simpa using memByte_of_memLoad_eq word 0 (by decide)

end ProvableZdr.Llama2c.BuildTokenizer.Build
