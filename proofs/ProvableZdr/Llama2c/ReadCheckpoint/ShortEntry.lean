import ProvableZdr.Llama2c.ReadCheckpoint.HeaderLive
import ProvableZdr.Llama2c.ReadCheckpoint.CloseAfterTell
import ProvableZdr.Llama2c.ReadCheckpoint.ShortWindow

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Img Calls Mallocng

/-- A short read at any of the five sites reaches exit with its real FILE
    consumed, its allocation live and the original stdio list intact. -/
structure ShortEntry (q : ReaderFile) (c : Call) : Prop where
  physical : ∃ H fp size, FileLive q H fp c.rsp (word c.args 53) size c.mem ∧ ExitFile.consumed c.mem fp
  status : word c.args 7=1
  quiet : NoArmedTimer c.mem

set_option maxHeartbeats 900000 in
theorem HeaderOutcome.shortEntry {q s v m log w} (seen : HeaderOutcome s q v m log)
    (short : word v 0≠1) (test : RegistersKeptBut [19] v w) :
    Writable code m (slot w) 8 ∧ ∀ x, ExitArgs w x →
    ShortEntry q ⟨x,memStore m (slot w) (0x40210c : Ptr)⟩ := by
  obtain ⟨c,pc,pos,_,_,entry,it,_,post⟩ := seen
  have live := it.liveAtReturn entry post
  obtain ⟨H,h⟩ := live
  have slotEq : slot w=slot v := congrArg (fun z : X86Proofs.Lift.Value => z.get 64-8) (test.get 4 (by decide) (by decide))
  have ptr : word v 3=Fread.fp c := post.1.2.2.1.trans it.rbx
  have old : ExitFile.consumed m (word v 3) := by
    rw [ptr]; exact it.shortConsumed (o:=⟨v,some ⟨64,pc⟩,m⟩) post short
  refine ⟨by rw [slotEq]; exact h.returnWrite,?_⟩
  intro x args
  have fs : word x 53=word v 53 :=
    congrArg (X86Proofs.Lift.Value.get 64) ((args.2.2.get 53 (by decide) (by decide)).trans (test.get 53 (by decide) (by decide)))
  have rsp := args.2.1.trans slotEq
  have stored := KeptBytes.store m (slot v) (0x40210c : Ptr)
  have list := h.stackApart (ws:=[(slot v,8)]) (fun z hz => List.mem_singleton.mp hz ▸
    HeapHere.within h.heap.window ⟨0,by decide,by dsimp; have := h.top; omega,by simp⟩)
  have rep := (h.stdio.heapFiles ⟨word v 3,.checkpoint⟩ (List.mem_singleton_self _)).2.2.1
  have file := fileAccessOf rep h.heap.window.injective
  have keep (off : Nat) (bound : off+8≤232) :
      field (memStore m (slot v) (0x40210c : Ptr)) (word v 3) off 64=field m (word v 3) off 64 := by
    apply stored.load (file.readAt off 8 bound (by decide)).1
    intro r member
    exact (file.apartFrame (list.streams (word v 3) (.inr (.inr (.inr ⟨_,List.mem_singleton_self _,rfl⟩))) r member).symm
      off 8 bound (by decide)).symm
  refine ⟨⟨H,word v 3,word v 13,?_,?_⟩,args.1,?_⟩
  · change FileLive q H _ (word x 4) (word x 53) _ _; rw [rsp,fs,slotEq]; exact h.push _
  · rw [slotEq]; exact (keep 8 (by decide)).trans (old.trans (keep 16 (by decide)).symm)
  · rw [slotEq]; obtain ⟨b,eq⟩ := stored.eq
    have nt := (it.returnedState post).timer
    change NoArmedTimer (memStore m (slot v) (0x40210c : Ptr)); rw [eq]; exact nt

end ProvableZdr.Llama2c.ReadCheckpoint
