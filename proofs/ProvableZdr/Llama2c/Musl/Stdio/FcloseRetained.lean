import ProvableZdr.Llama2c.Musl.Stdio.FcloseTable

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def flushRanges (c f : Call) : List Range :=
  (ranges c (Fflush.spills c)++[(childSlot c,8)])++(ranges f (Fflush.spills f)++Fflush.clearWrites (Fflush.fp f))++[(childSlot c,8)]

theorem flushFrame {c f cb} (flush : Child c f (pushed c) flushPC)
    (close : Child c cb (Fflush.emptyStore f) closePC) : KeptBytes c.mem cb.mem (flushRanges c f) := by
  have front : KeptBytes c.mem f.mem (ranges c (Fflush.spills c)++[(childSlot c,8)]) := by
    rw [flush.mem]; exact (Fflush.pushFrame c).trans (KeptBytes.store _ _ _)
  rw [close.mem]; exact (front.trans ((Fflush.pushFrame f).trans (Fflush.clearFrame _ _))).trans (KeptBytes.store _ _ _)

theorem Close.Post.readFrame {a o rs} (h : Close.Post a o rs) :
    Memory.space o.store=Memory.space a.caller.mem ∧ o.store.ttys=a.caller.mem.ttys ∧
    ∀ p bits, p.toNat+bits/8≤Memory.userLimit → Apart a.caller.mem p (bits/8) (a.caller.rsp-16) 8 →
      memLoad o.store p bits=memLoad a.caller.mem p bits := by
  obtain ⟨_,_,before,answers,tid,args,k,m,_,cur,ph,_,_,_,_,_,_,ttys,_,selected,backing,store,_⟩ := h
  have init := Close.spillFrame a.caller
  have finish_ := KeptBytes.store m (a.caller.rsp-16) (0x40ef27 : Ptr)
  have phase := ph.memory (ph.current.symm.trans cur)
  have sp := selected.trans phase.1
  have bk := backing.trans phase.2
  have view := (congrArg (·.getD {}) sp).trans init.space
  obtain ⟨_,initialMem⟩ := init.eq
  obtain ⟨_,finalMem⟩ := finish_.eq
  have ttys' := congrArg KernelData.ttys ph.eq_tasks
  change before.external.ttys=(Close.saved a.caller).ttys at ttys'
  rw [initialMem] at ttys'
  rw [store]; refine ⟨finish_.space.trans view,?_,?_⟩
  · unfold Close.replyStore; rw [finalMem]; exact ttys.trans ttys'
  · intro p bits low away
    apply (finish_.load low (by simpa using Apart.of_space' view away)).trans
    exact (Musl.memLoad_of_memory sp bk p bits).trans (init.load low (by simpa using away))

abbrev hooks (c : Call) : List Range := [(childSlot c,8),(childSlot c-16,8)]
def releaseRanges (c : Call) (p n hd : Ptr) := hooks c++neighborRange p 112++neighborRange n 104++
  (if hd=fp c then [(ListAdd.head,8)] else [])++[(childSlot c,8)]

private theorem toRanges {k m ws us} (h : KeptBytes k m ws) (sub : ∀ w∈ws, w∈us) : KeptBytes k m us := by
  exact ⟨h.eq,fun p low sep => h.bytes p low (fun w hw => sep w (sub w hw)),h.nextPage,
    fun p off bound sep => h.cells p off bound (fun w hw => sep w (sub w hw))⟩

theorem releaseRangesFrame {c m p n hd v a} (child : HookArgs .file c (dropped c m p n hd) v a) :
    KeptBytes m a.mem (releaseRanges c p n hd) := by
  have front := (KeptBytes.store m (childSlot c) Hook.unlist.pc).trans
    ((KeptBytes.store (unlistStore c m) (childSlot c) Hook.lock.pc).trans (KeptBytes.store _ (childSlot c-16) (0x408d79 : Ptr)))
  have neighbors := (neighborFrame (locked c m) p 112 n).trans (neighborFrame _ n 104 p)
  have linked : KeptBytes (locked c m) (removed c m p n hd)
      ((neighborRange p 112++neighborRange n 104)++(if hd=fp c then [(ListAdd.head,8)] else [])) := by
    unfold removed unlinked; dsimp only; split
    · exact neighbors.trans (KeptBytes.store _ _ _)
    · simpa using neighbors
  have end_ := (KeptBytes.store (removed c m p n hd) (childSlot c) Hook.unlock.pc).trans
    ((KeptBytes.store (unlocked c m p n hd) (childSlot c) Hook.getln.pc).trans (KeptBytes.store _ (childSlot c) Hook.file.pc))
  rw [child.store]
  apply toRanges ((front.trans linked).trans end_)
  intro w hw; simpa [releaseRanges,hooks,List.mem_append,or_assoc,or_left_comm,or_comm] using hw

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
