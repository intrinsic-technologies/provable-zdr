import ProvableZdr.Mallocng.ScratchDepth.SlotPrefix
import ProvableZdr.Mallocng.ScratchDepth.SlotCuts
import ProvableZdr.Mallocng.Public.Reuse
import ProvableZdr.Mallocng.Public.NullUnlock

namespace ProvableZdr.Mallocng.ScratchDepth

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word KeptBytes)
open ProvableZdr.Llama2c.StackWords (slot ranges save_kept)
open Malloc Malloc.Public

/-- All four reusable-ring returns carry a frame bounded by the actual 128-byte prologues. -/
theorem reuse_at_depth {depth} (lower : 128 ≤ depth) (upper : depth ≤ stackScratch) :
    Edge ReuseSite (Slot19At depth) 0 := by
  intro c s rs t hp h K L tid task α obs base Q b next
  cases h with
  | returned input ret df used =>
    obtain ⟨J,inv,pages,credit,regions,users,baseEq,_,_,⟨V,changes,sites⟩,choice⟩ :=
      taken_of_reused hp.inv.1 input.chosen input.small used
    obtain ⟨W,start,stack⟩ := slot_prefix input
    have mem := slot_memory hp inv regions users baseEq (start.trans changes) (by
      intro w hw
      exact (List.mem_append.mp hw).elim (fun h => .inl (stack w h)) (fun h => .inr (sites w h).1))
    have caller := pure_slot_caller hp input regions changes (fun w hw => .inr (sites w hw).1)
    obtain ⟨v,regs,_,_,_,_,dir,_⟩ := input.source
    obtain ⟨g,i,hg,rest⟩ := choice
    have state := slot19_of_return hp input ret ((congrArg (Value.get 1) (df.trans (dir.trans regs.df))).trans hp.df)
      mem caller (.reused pages credit inv.1 hg) (.inr ⟨g,i,hg,rest⟩)
    obtain ⟨U,prologues,bounded⟩ := slot_prefix_scratch_le hp input
    have narrow := pre_at_depth hp (by decide : 128 ≤ stackScratch)
    have frame := (narrow.localEffects regions (prologues.trans changes) (by
      intro w hw
      exact (List.mem_append.mp hw).elim (fun h => .inl (bounded w h)) (fun h => .inr (sites w h).1))).2.2.1
    exact (Nat.zero_add _ ▸ next [] _ (.mk state (widen_frame frame (Nat.le_trans upper hp.stack.1) lower) (by simp)))

/-- Resuming either sign of the slot index preserves the bounded frame up to entry to malloc's return block. -/
theorem slot_finish_at_depth {depth} (lower : 80 ≤ depth) (upper : depth ≤ stackScratch) :
    Edge (Slot19At depth) (FooterAt depth) 32 := by
  have hand : Edge (Slot19At depth) (EitherCut (Failed53At depth) (FooterAt depth)) 16 := PureEdge.edge (P:=Slot19At depth) (Q:=EitherCut (Failed53At depth) (FooterAt depth))
    slot_handoff_at_depth (by intro c s rs t h hi; cases h; exact hi "__libc_malloc_impl" _ 19 _ func_malloc rfl)
  have unlock : Edge (Failed53At depth) (FooterAt depth) 16 := PureEdge.edge (P:=Failed53At depth) (Q:=FooterAt depth)
    (failed_unlock_at_depth lower upper) (by intro c s rs t h hi; cases h; exact hi "__libc_malloc_impl" _ 53 _ func_malloc rfl)
  have finish : Edge (EitherCut (Failed53At depth) (FooterAt depth)) (FooterAt depth) 16 := by
    intro c s rs t hp h K L tid task α obs acc Q b next
    rcases h with h | h
    · exact unlock hp h task obs acc Q b next
    · exact (next rs t h).mono (by omega)
  intro c s rs t
  exact Edge.trans (c:=c) (s:=s) (rs:=rs) (t:=t) (P:=Slot19At depth) (Q:=EitherCut (Failed53At depth) (FooterAt depth)) (R:=FooterAt depth) hand finish

end ProvableZdr.Mallocng.ScratchDepth
